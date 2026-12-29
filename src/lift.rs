//! Reads machine code from a finished executable and says in LLVM IR what it does. This
//! is trusted. It knows nothing about how the code came about: what it cannot follow, it
//! refuses.
//!
//! A frame has parts that pointers may lead to, which become memory of their own, and
//! slots, which become variables. Memory of its own is out of reach for any other
//! pointer in LLVM, so leaving a part is undefined, and then the comparison fails.
//! Which parts there are is a hint. Wrong hints make the comparison fail, not succeed.

mod step;
#[cfg(test)]
mod tests;

use crate::codegen::Region;
use crate::elf::{Executable, contents};
use crate::layout::MAX_FRAME;
use crate::llvm::{Names, Word, constant, header, signature};
use crate::mir::Program;
use crate::ssa::{Value, Writer};
use crate::x64::{ARGUMENTS, Alu, Inst, RBP, RSP, Reg};
use crate::{code, effect};
use std::collections::{BTreeMap, BTreeSet};

type Lift<T> = Result<T, String>;

/// What a register or slot holds, as far as that is known everywhere it is used.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Number,
    Pointer,
    /// Only the lowest byte is known.
    Byte,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Cell {
    Register(Reg),
    Slot(i32),
}

/// The instruction that set the flags. Its operands are kept in variables.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Flags {
    Add,
    Sub,
    Multiply,
    MultiplyWide,
}

/// What is known at some point. Anything missing may not be read.
#[derive(Clone, Debug, Default, PartialEq)]
struct Known {
    cells: BTreeMap<Cell, Kind>,
    flags: Option<Flags>,
}
impl Known {
    /// Keeps what holds on both ways.
    fn meet(&mut self, other: &Known) {
        self.cells.retain(|c, k| other.cells.get(c) == Some(k));
        if self.flags != other.flags {
            self.flags = None;
        }
    }
}

struct Lifter<'a> {
    p: &'a Program,
    e: &'a Executable,
    id: usize,
    names: Names,
    frame: i32,
    w: Writer,
    now: Known,
    /// The variable for each cell and kind.
    vars: BTreeMap<(Cell, Kind), usize>,
    flags: [usize; 2],
    /// The memory for each region.
    memory: Vec<Value>,
}

/// Instructions by address, with the address after each, and where blocks start.
struct Graph {
    insts: BTreeMap<u64, (Inst, u64)>,
    heads: BTreeSet<u64>,
}

/// The function as LLVM IR, and the constants it may use.
pub fn function(p: &Program, e: &Executable, id: usize, names: Names) -> Lift<(String, String)> {
    let (start, end) = e.functions[id];
    let (frame, body) = prologue(e, start, end)?;
    let graph = follow(e, body, end)?;
    check_regions(&e.regions[id], frame)?;

    // Learns what is known at each block until nothing changes.
    let mut known: BTreeMap<u64, Known> = BTreeMap::new();
    loop {
        let before = known.clone();
        let text = Lifter::new(p, e, id, names, frame).run(&graph, body, &mut known)?;
        if known == before {
            let mut constants = String::new();
            for (k, (at, n)) in e.constants[id].iter().enumerate() {
                let bytes = contents(&e.file, *at, false).and_then(|b| b.get(..*n as usize)).ok_or("a constant is not in the file")?;
                constants += &constant(&format!("bytes.{id}.{k}"), bytes);
            }
            return Ok((text, constants));
        }
    }
}

fn decode(e: &Executable, at: u64, end: u64) -> Lift<(Inst, u64)> {
    let bytes = contents(&e.file, at, true).ok_or_else(|| format!("there is no code at {at:#x}"))?;
    let (i, n) = Inst::decode(bytes).ok_or_else(|| format!("unknown instruction at {at:#x}"))?;
    let next = at + n as u64;
    if next > end { Err(format!("the code at {at:#x} runs into the next function")) } else { Ok((i, next)) }
}

/// Every function starts by making its frame. Gives its size and where the rest starts.
fn prologue(e: &Executable, start: u64, end: u64) -> Lift<(i32, u64)> {
    let (first, at) = decode(e, start, end)?;
    let (second, at) = decode(e, at, end)?;
    let (third, at) = decode(e, at, end)?;
    match (first, second, third) {
        (Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, n)) if n >= 0 && n as u64 <= MAX_FRAME => Ok((n, at)),
        _ => Err(format!("the function at {start:#x} does not start as it should")),
    }
}

/// Finds all code that can be reached.
fn follow(e: &Executable, body: u64, end: u64) -> Lift<Graph> {
    let mut g = Graph { insts: BTreeMap::new(), heads: BTreeSet::from([body]) };
    let mut todo = vec![body];
    while let Some(mut at) = todo.pop() {
        while !g.insts.contains_key(&at) {
            // Jumps back into the start would make another frame.
            if at < body {
                return Err(format!("a jump to {at:#x} leaves the function"));
            }
            let (i, next) = decode(e, at, end)?;
            g.insts.insert(at, (i, next));
            let heads: &[u64] = match i {
                Inst::Jump(n) => &[target(next, n)],
                Inst::Branch(_, n) => &[target(next, n), next],
                _ => &[],
            };
            g.heads.extend(heads);
            todo.extend(heads);
            let ends = !heads.is_empty() || matches!(i, Inst::Return | Inst::Trap) || matches!(i, Inst::Call(n) if target(next, n) == e.panic);
            if ends {
                break;
            }
            at = next;
        }
    }
    Ok(g)
}

fn target(next: u64, by: i32) -> u64 {
    next.wrapping_add_signed(i64::from(by))
}

/// Regions lie inside of the frame and do not touch.
fn check_regions(regions: &[Region], frame: i32) -> Lift<()> {
    let mut sorted: Vec<(i64, i64)> = vec![];
    for r in regions {
        let size = i64::try_from(r.size.max(1)).ok().and_then(|n| n.checked_add(7)).ok_or("a part of the frame is too large")? / 8 * 8;
        let at = i64::from(r.at);
        if at % 8 != 0 || at < -i64::from(frame) || at + size > 0 {
            return Err("a part of the frame lies outside of it".into());
        }
        sorted.push((at, at + size));
    }
    sorted.sort();
    if sorted.windows(2).any(|w| w[0].1 > w[1].0) { Err("two parts of the frame overlap".into()) } else { Ok(()) }
}

impl<'a> Lifter<'a> {
    fn new(p: &'a Program, e: &'a Executable, id: usize, names: Names, frame: i32) -> Lifter<'a> {
        let mut w = Writer::new(header(p, id, names));
        let flags = [w.var("i64"), w.var("i64")];
        let memory = e.regions[id].iter().map(|r| w.alloca(r.size)).collect();
        Lifter { p, e, id, names, frame, w, now: Known::default(), vars: BTreeMap::new(), flags, memory }
    }

    /// Goes once through all blocks, and adds to what is known at their starts.
    fn run(mut self, g: &Graph, body: u64, known: &mut BTreeMap<u64, Known>) -> Lift<String> {
        let blocks: BTreeMap<u64, usize> = g.heads.iter().map(|h| (*h, self.w.block())).collect();
        let takes = signature(&self.p.functions[self.id]).0;
        for (i, (word, r)) in takes.iter().zip(ARGUMENTS).enumerate() {
            self.receive(r, *word, Value::Const(format!("%a{i}")));
        }
        if takes.len() > ARGUMENTS.len() {
            return Err("too many parameters".into());
        }
        self.w.goto(blocks[&body]);
        learn(known, body, &self.now);

        let mut todo = vec![body];
        let mut done = BTreeSet::new();
        while let Some(head) = todo.pop() {
            if !done.insert(head) {
                continue;
            }
            self.now = known[&head].clone();
            self.w.cur = blocks[&head];
            let mut at = head;
            let next: Vec<u64> = loop {
                let (i, next) = g.insts[&at];
                match i {
                    Inst::Jump(n) => {
                        let to = target(next, n);
                        self.w.goto(blocks[&to]);
                        break vec![to];
                    }
                    Inst::Branch(c, n) => {
                        let c = self.condition(c)?;
                        let to = target(next, n);
                        self.w.branch(c, blocks[&to], blocks[&next]);
                        break vec![to, next];
                    }
                    Inst::Trap => {
                        self.w.unreachable();
                        break vec![];
                    }
                    Inst::Call(n) if target(next, n) == self.e.panic => {
                        crate::llvm::panic(&mut self.w);
                        break vec![];
                    }
                    Inst::Move(RSP, RBP) => {
                        let rest = [next, g.insts.get(&next).map_or(0, |i| i.1)].map(|a| g.insts.get(&a).map(|i| i.0));
                        if rest != [Some(Inst::Pop(RBP)), Some(Inst::Return)] {
                            return Err(format!("the frame is left in an unknown way at {at:#x}"));
                        }
                        self.give_back()?;
                        break vec![];
                    }
                    i => self.step(i, next).map_err(|e| format!("{e}, in '{i}' at {at:#x}"))?,
                }
                at = next;
                if g.heads.contains(&at) {
                    self.w.goto(blocks[&at]);
                    break vec![at];
                }
            };
            for n in next {
                learn(known, n, &self.now);
                todo.push(n);
            }
        }
        Ok(self.w.write())
    }
}

fn learn(known: &mut BTreeMap<u64, Known>, at: u64, now: &Known) {
    known.entry(at).and_modify(|k| k.meet(now)).or_insert_with(|| now.clone());
}
