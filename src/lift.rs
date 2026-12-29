//! Reads machine code from a finished executable and says in LLVM IR what it does. This
//! is trusted. It knows nothing about how the code came about: what it cannot follow, it
//! refuses.
//!
//! A frame has parts that pointers may lead to, which become memory of their own, and
//! slots, which become variables. Memory of its own is out of reach for any other
//! pointer in LLVM, so leaving a part is undefined, and then the comparison fails.
//! Which parts there are is a hint. Wrong hints make the comparison fail, not succeed.
//!
//! So are the cuts (see `pieces`): the address of each, and where the machine keeps what
//! the next piece takes. A piece knows about registers and slots only what it is given.

mod step;
#[cfg(test)]
mod tests;

use crate::codegen::Region;
use crate::elf::{Executable, contents};
use crate::layout::MAX_FRAME;
use crate::llvm::{Names, Word, constant, hand_on, piece_header, signature};
use crate::mir::Program;
use crate::pieces::{Pieces, What};
use crate::ssa::{Value, Writer};
use crate::x64::{ARGUMENTS, Alu, Inst, RBP, RSP, Reg, preserved};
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
    /// What this register held when the function was called.
    Before(Reg),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    Register(Reg),
    Slot(i32),
}

/// The instruction that set the flags. Its operands are kept in variables, all 64 bits.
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
    /// Also whether it was about 64 bits.
    flags: Option<(Flags, bool)>,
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

/// Where the machine keeps things when it gets to a cut.
#[derive(Clone, Debug, Default)]
pub struct Cut {
    pub address: u64,
    /// The block of MIR that starts there.
    pub block: usize,
    pub words: Vec<(What, Cell)>,
    /// Where the registers are that belong to the caller.
    pub before: Vec<(Reg, Cell)>,
}

struct Lifter<'a> {
    p: &'a Program,
    e: &'a Executable,
    id: usize,
    pieces: &'a Pieces,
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
    /// The cuts that end this piece, and at which address.
    exits: BTreeMap<u64, usize>,
}
/// Where control goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Goal {
    Block(u64),
    Exit(u64),
}
impl Graph {
    fn goal(&self, at: u64) -> Goal {
        if self.exits.contains_key(&at) { Goal::Exit(at) } else { Goal::Block(at) }
    }
}

/// The piece that starts at a cut as LLVM IR, or the first one.
pub fn piece(p: &Program, e: &Executable, id: usize, pieces: &Pieces, start: Option<usize>) -> Lift<String> {
    let (first, end) = e.functions[id];
    let (frame, body) = prologue(e, first, end)?;
    let cuts = &e.cuts[id];
    let blocks: BTreeSet<usize> = cuts.iter().map(|c| c.block).collect();
    let exits: BTreeMap<u64, usize> = cuts.iter().map(|c| (c.address, c.block)).collect();
    if blocks != pieces.cuts || blocks.len() != cuts.len() || exits.len() != cuts.len() {
        return Err("the cuts are not where they should be".into());
    }
    check_regions(&e.regions[id], frame)?;
    let from = start.map(|b| &cuts[cuts.iter().position(|c| c.block == b).unwrap()]);
    let graph = follow(e, from.map_or(body, |c| c.address), from.is_some(), body, end, exits)?;

    // Learns what is known at each block until nothing changes.
    let mut known: BTreeMap<Goal, Known> = BTreeMap::new();
    loop {
        let before = known.clone();
        let text = Lifter::new(p, e, id, pieces, start, frame)?.run(&graph, from, body, &mut known)?;
        if known == before {
            return Ok(text);
        }
    }
}

/// The constants a function may use.
pub fn constants(e: &Executable, id: usize) -> Lift<String> {
    let mut out = String::new();
    for (k, (at, n)) in e.constants[id].iter().enumerate() {
        let bytes = contents(&e.file, *at, false).and_then(|b| b.get(..*n as usize)).ok_or("a constant is not in the file")?;
        out += &constant(&format!("bytes.{id}.{k}"), bytes);
    }
    Ok(out)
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
        (Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, n, true)) if n >= 0 && n as u64 <= MAX_FRAME => Ok((n, at)),
        _ => Err(format!("the function at {start:#x} does not start as it should")),
    }
}

/// Finds all code that can be reached before the next cut. `at_cut` tells whether the
/// start is one itself, which only ends the piece when control comes back to it.
fn follow(e: &Executable, start: u64, at_cut: bool, body: u64, end: u64, exits: BTreeMap<u64, usize>) -> Lift<Graph> {
    let mut g = Graph { insts: BTreeMap::new(), heads: BTreeSet::new(), exits };
    let mut todo = vec![start];
    let mut free = at_cut;
    while let Some(mut at) = todo.pop() {
        if std::mem::take(&mut free) || g.goal(at) == Goal::Block(at) {
            g.heads.insert(at);
        } else {
            continue;
        }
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
            todo.extend(heads);
            let ends = !heads.is_empty() || matches!(i, Inst::Return | Inst::Trap) || matches!(i, Inst::Call(n) if target(next, n) == e.panic);
            if ends || g.goal(next) == Goal::Exit(next) {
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
    fn new(p: &'a Program, e: &'a Executable, id: usize, pieces: &'a Pieces, start: Option<usize>, frame: i32) -> Lift<Lifter<'a>> {
        let f = &p.functions[id];
        let takes = pieces.takes(f, start);
        let mut w = Writer::new(piece_header(f, &takes));
        w.names_large = true;
        let flags = [w.var("i64"), w.var("i64")];
        // The memory of variables is given, and the rest is only used within a piece.
        let mut memory: Vec<Value> = vec![Value::Const(String::new()); e.regions[id].len()];
        let owners = &e.owners[id];
        for (i, (what, _)) in takes.iter().enumerate() {
            if let What::Memory(l) = what && pieces.is_own(f, *l) {
                let mut mine = owners.iter().filter(|o| o.0 == *l);
                let (Some((_, r)), None) = (mine.next(), mine.next()) else { return Err("a variable has no memory".into()) };
                if memory.get(*r) != Some(&Value::Const(String::new())) {
                    return Err("two variables share their memory".into());
                }
                memory[*r] = Value::Const(format!("%a{i}"));
            }
        }
        for (m, r) in memory.iter_mut().zip(&e.regions[id]) {
            if *m == Value::Const(String::new()) {
                *m = w.alloca(r.size);
            }
        }
        Ok(Lifter { p, e, id, pieces, frame, w, now: Known::default(), vars: BTreeMap::new(), flags, memory })
    }

    /// Goes once through all blocks, and adds to what is known at their starts.
    fn run(mut self, g: &Graph, from: Option<&Cut>, body: u64, known: &mut BTreeMap<Goal, Known>) -> Lift<String> {
        let f = &self.p.functions[self.id];
        let mut blocks: BTreeMap<Goal, usize> = g.heads.iter().map(|h| (Goal::Block(*h), self.w.block())).collect();
        blocks.extend(g.exits.keys().map(|a| (Goal::Exit(*a), self.w.block())));
        let takes = self.pieces.takes(f, from.map(|c| c.block));
        let mut registers = ARGUMENTS.into_iter();
        for (i, (what, word)) in takes.iter().enumerate() {
            if matches!(what, What::Memory(l) if self.pieces.is_own(f, *l)) {
                continue;
            }
            let cell = match from {
                Some(cut) => cut.words.iter().find(|w| w.0 == *what).ok_or("the cut does not say where everything is")?.1,
                None => Cell::Register(registers.next().ok_or("too many parameters")?),
            };
            self.may_hold(cell)?;
            if self.now.cells.contains_key(&cell) {
                return Err("the cut has two things in one place".into());
            }
            self.receive(cell, *word, Value::Const(format!("%a{i}")));
        }
        let own: Vec<(Reg, Cell)> = match from {
            Some(cut) => cut.before.clone(),
            None => preserved(f).map(|r| (r, Cell::Register(r))).collect(),
        };
        for (r, cell) in own {
            self.may_hold(cell)?;
            if self.now.cells.insert(cell, Kind::Before(r)).is_some() {
                return Err("the cut has two things in one place".into());
            }
        }
        let first = match from {
            Some(cut) => Goal::Block(cut.address),
            None => g.goal(body),
        };
        self.w.goto(blocks[&first]);
        learn(known, first, &self.now);

        let mut todo = vec![first];
        let mut done = BTreeSet::new();
        while let Some(goal) = todo.pop() {
            if !done.insert(goal) {
                continue;
            }
            self.now = known[&goal].clone();
            self.w.cur = blocks[&goal];
            let mut at = match goal {
                Goal::Block(at) => at,
                Goal::Exit(at) => {
                    self.leave(g.exits[&at])?;
                    continue;
                }
            };
            let next: Vec<Goal> = loop {
                let (i, next) = g.insts[&at];
                match i {
                    Inst::Jump(n) => {
                        let to = g.goal(target(next, n));
                        self.w.goto(blocks[&to]);
                        break vec![to];
                    }
                    Inst::Branch(c, n) => {
                        let c = self.condition(c)?;
                        let (to, next) = (g.goal(target(next, n)), g.goal(next));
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
                let to = g.goal(at);
                if matches!(to, Goal::Exit(_)) || g.heads.contains(&at) {
                    self.w.goto(blocks[&to]);
                    break vec![to];
                }
            };
            for n in next {
                learn(known, n, &self.now);
                todo.push(n);
            }
        }
        if self.w.reads_unset() { Err("something may be read before it is set".into()) } else { Ok(self.w.write()) }
    }

    /// Slots that things may be in lie in the frame, and apart from memory.
    fn may_hold(&mut self, cell: Cell) -> Lift<()> {
        match cell {
            Cell::Register(RSP | RBP) => Err("the frame moves".into()),
            Cell::Register(_) => Ok(()),
            Cell::Slot(at) => match self.place(crate::x64::Mem::at(RBP, at))? {
                Err(_) => Ok(()),
                Ok(_) => Err("a slot in the memory of a variable".into()),
            },
        }
    }

    /// Goes on with the piece at a cut.
    fn leave(&mut self, block: usize) -> Lift<()> {
        let f = &self.p.functions[self.id];
        let cut = self.e.cuts[self.id].iter().find(|c| c.block == block).unwrap();
        for (r, cell) in &cut.before {
            if self.now.cells.get(cell) != Some(&Kind::Before(*r)) {
                return Err(format!("{r} of the caller is not where the cut says"));
            }
        }
        let takes = self.pieces.takes(f, Some(block));
        let mut values = vec![];
        for (what, word) in &takes {
            values.push(match what {
                What::Memory(l) if self.pieces.is_own(f, *l) => {
                    let (_, r) = self.e.owners[self.id].iter().find(|o| o.0 == *l).unwrap();
                    self.memory[*r].clone()
                }
                _ => {
                    let cell = cut.words.iter().find(|w| w.0 == *what).ok_or("the cut does not say where everything is")?.1;
                    self.hand_over(cell, *word)?
                }
            });
        }
        hand_on(&mut self.w, block, &takes, values, &signature(f).1);
        Ok(())
    }
}

fn learn(known: &mut BTreeMap<Goal, Known>, at: Goal, now: &Known) {
    known.entry(at).and_modify(|k| k.meet(now)).or_insert_with(|| now.clone());
}
