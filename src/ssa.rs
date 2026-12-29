//! Writes LLVM IR for code that assigns to variables. LLVM only knows values that never
//! change, so where paths meet this adds a `phi` for each variable that is used later.
//! It also leaves out instructions whose result has a name already.

mod simplify;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// Written as it is.
    Const(String),
    /// The result of an instruction.
    Temp(usize),
    /// What a variable holds at this point.
    Var(usize),
}
impl From<i128> for Value {
    fn from(n: i128) -> Value {
        Value::Const(n.to_string())
    }
}

#[derive(Clone, Debug)]
enum Piece {
    Text(String),
    Value(Value),
}
#[derive(Clone, Debug)]
enum Op {
    Code(Option<usize>, Vec<Piece>),
    Set(usize, Value),
}

#[derive(Clone, Debug, Default)]
struct Block {
    ops: Vec<Op>,
    /// The last instruction, where `Label` pieces are blocks.
    end: Vec<Piece>,
    next: Vec<usize>,
}

/// One function while it is being written.
pub struct Writer {
    /// The first line, without `define` and the brace.
    header: String,
    /// The LLVM type of each variable.
    vars: Vec<String>,
    blocks: Vec<Block>,
    pub cur: usize,
    temps: usize,
    allocas: String,
    /// Whether this is for comparing pieces. Then large copies and fills, and operations on
    /// floats, call something with a name, as solvers cannot or should not look into them.
    pub is_piece: bool,
}

/// `code!(w, "add i64 ", a, ", ", b)` writes an instruction made of text and values.
#[macro_export]
macro_rules! code {
    ($w:expr, $($p:expr),+ $(,)?) => { $w.code(vec![$($crate::ssa::Part::from($p)),+]) };
}
#[macro_export]
macro_rules! effect {
    ($w:expr, $($p:expr),+ $(,)?) => { $w.effect(vec![$($crate::ssa::Part::from($p)),+]) };
}

/// Part of an instruction.
pub struct Part(Piece);
impl From<&str> for Part {
    fn from(s: &str) -> Part {
        Part(Piece::Text(s.into()))
    }
}
impl From<String> for Part {
    fn from(s: String) -> Part {
        Part(Piece::Text(s))
    }
}
impl From<Value> for Part {
    fn from(v: Value) -> Part {
        Part(Piece::Value(v))
    }
}
impl From<&Value> for Part {
    fn from(v: &Value) -> Part {
        Part(Piece::Value(v.clone()))
    }
}

impl Writer {
    pub fn new(header: String) -> Writer {
        Writer { header, vars: vec![], blocks: vec![Block::default()], cur: 0, temps: 0, allocas: String::new(), is_piece: false }
    }
    pub fn var(&mut self, ty: &str) -> usize {
        self.vars.push(ty.into());
        self.vars.len() - 1
    }
    pub fn block(&mut self) -> usize {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }
    pub fn set(&mut self, var: usize, v: Value) {
        self.blocks[self.cur].ops.push(Op::Set(var, v));
    }
    pub fn code(&mut self, parts: Vec<Part>) -> Value {
        self.temps += 1;
        self.blocks[self.cur].ops.push(Op::Code(Some(self.temps), parts.into_iter().map(|p| p.0).collect()));
        Value::Temp(self.temps)
    }
    pub fn effect(&mut self, parts: Vec<Part>) {
        self.blocks[self.cur].ops.push(Op::Code(None, parts.into_iter().map(|p| p.0).collect()));
    }
    /// Memory of the function's own.
    pub fn alloca(&mut self, size: u64) -> Value {
        let name = format!("%m{}", self.allocas.lines().count());
        // At least one byte, so that each has an address of its own.
        let _ = writeln!(self.allocas, "  {name} = alloca [{} x i8], align 16", size.max(1));
        Value::Const(name)
    }

    fn finish(&mut self, end: Vec<Part>, next: Vec<usize>) {
        let b = &mut self.blocks[self.cur];
        b.end = end.into_iter().map(|p| p.0).collect();
        b.next = next;
    }
    pub fn goto(&mut self, to: usize) {
        self.finish(vec![format!("br label %b{to}").into()], vec![to]);
    }
    pub fn branch(&mut self, c: Value, yes: usize, no: usize) {
        // Two edges to the same block would need two entries in each `phi`.
        if yes == no {
            return self.goto(yes);
        }
        self.finish(vec!["br i1 ".into(), c.into(), format!(", label %b{yes}, label %b{no}").into()], vec![yes, no]);
    }
    pub fn ret(&mut self, ty: &str, v: Option<Value>) {
        match v {
            Some(v) => self.finish(vec![format!("ret {ty} ").into(), v.into()], vec![]),
            None => self.finish(vec!["ret void".into()], vec![]),
        }
    }
    pub fn unreachable(&mut self) {
        self.finish(vec!["unreachable".into()], vec![]);
    }

    /// The variables a block reads before it sets them, and those it sets.
    fn uses(&self, b: &Block) -> (BTreeSet<usize>, BTreeSet<usize>) {
        let (mut read, mut set) = (BTreeSet::new(), BTreeSet::new());
        let mut look = |v: &Value, set: &BTreeSet<usize>| {
            if let Value::Var(x) = v && !set.contains(x) {
                read.insert(*x);
            }
        };
        let values = |ps: &[Piece]| ps.iter().filter_map(|p| if let Piece::Value(v) = p { Some(v.clone()) } else { None }).collect::<Vec<_>>();
        for op in &b.ops {
            match op {
                Op::Code(_, ps) => values(ps).iter().for_each(|v| look(v, &set)),
                Op::Set(x, v) => {
                    look(v, &set);
                    set.insert(*x);
                }
            }
        }
        values(&b.end).iter().for_each(|v| look(v, &set));
        (read, set)
    }

    /// Whether some variable may be read before it is set.
    pub fn reads_unset(&self) -> bool {
        // Those that are set on each way to a block. All, as long as there is no way.
        let mut set: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::from([(0, BTreeSet::new())]);
        let mut todo = vec![0];
        while let Some(b) = todo.pop() {
            let (read, own) = self.uses(&self.blocks[b]);
            if !read.is_subset(&set[&b]) {
                return true;
            }
            let after = &set[&b] | &own;
            for n in &self.blocks[b].next {
                let new = set.get(n).map_or(after.clone(), |old| old & &after);
                if set.get(n) != Some(&new) {
                    set.insert(*n, new);
                    todo.push(*n);
                }
            }
        }
        false
    }

    /// The finished function.
    pub fn write(&self) -> String {
        // Blocks in an order where a single predecessor comes first.
        let mut order = vec![];
        let mut seen = BTreeSet::new();
        let mut stack = vec![(0, false)];
        while let Some((b, done)) = stack.pop() {
            if done {
                order.push(b);
            } else if seen.insert(b) {
                stack.push((b, true));
                stack.extend(self.blocks[b].next.iter().map(|n| (*n, false)));
            }
        }
        order.reverse();
        let mut before: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for b in &order {
            self.blocks[*b].next.iter().for_each(|n| {
                before.entry(*n).or_default().insert(*b);
            });
        }
        let uses: BTreeMap<usize, _> = order.iter().map(|b| (*b, self.uses(&self.blocks[*b]))).collect();
        let mut live: BTreeMap<usize, BTreeSet<usize>> = order.iter().map(|b| (*b, uses[b].0.clone())).collect();
        loop {
            let mut changed = false;
            for b in order.iter().rev() {
                let after: BTreeSet<usize> = self.blocks[*b].next.iter().flat_map(|n| live[n].iter().copied()).collect();
                let more: Vec<usize> = after.difference(&uses[b].1).filter(|x| !live[b].contains(x)).copied().collect();
                changed |= !more.is_empty();
                live.get_mut(b).unwrap().extend(more);
            }
            if !changed {
                break;
            }
        }

        // The value of each variable at the end of each block.
        let mut ends: BTreeMap<usize, BTreeMap<usize, String>> = BTreeMap::new();
        let mut bodies: BTreeMap<usize, String> = BTreeMap::new();
        let mut entry = String::new();
        let mut names = simplify::Names::default();
        for b in &order {
            let preds: Vec<usize> = before.get(b).into_iter().flatten().copied().collect();
            let mut now: BTreeMap<usize, String> = match preds.as_slice() {
                [p] if ends.contains_key(p) && *b != 0 => ends[p].clone(),
                _ if *b == 0 => BTreeMap::new(),
                _ => live[b].iter().map(|x| (*x, format!("%v{x}.{b}"))).collect(),
            };
            let text = |ps: &[Piece], now: &BTreeMap<usize, String>, names: &simplify::Names| {
                let one = |p: &Piece| match p {
                    Piece::Text(s) => s.clone(),
                    Piece::Value(v) => names.of(show(v, now)),
                };
                ps.iter().map(one).collect::<String>()
            };
            let mut body = String::new();
            names.enter_block();
            for op in &self.blocks[*b].ops {
                match op {
                    Op::Set(x, v) => {
                        let v = names.of(show(v, &now));
                        now.insert(*x, v);
                    }
                    Op::Code(None, ps) => {
                        let text = text(ps, &now, &names);
                        let _ = writeln!(body, "  {}", if self.is_piece { crate::llvm::name_large(text) } else { text });
                    }
                    Op::Code(Some(t), ps) => {
                        let (name, text) = (format!("%t{t}"), text(ps, &now, &names));
                        if let Some(text) = names.define(&name, text) {
                            let _ = writeln!(body, "  {name} = {text}");
                        }
                    }
                }
            }
            let _ = writeln!(body, "  {}", text(&self.blocks[*b].end, &now, &names));
            ends.insert(*b, now);
            bodies.insert(*b, body);
        }
        let _ = writeln!(entry, "define {} {{", self.header);
        for b in &order {
            let _ = writeln!(entry, "b{b}:");
            if *b == 0 {
                entry += &self.allocas;
            }
            let preds: Vec<usize> = before.get(b).into_iter().flatten().copied().collect();
            if preds.len() > 1 {
                for x in &live[b] {
                    let from: Vec<String> = preds.iter().map(|p| format!("[ {}, %b{p} ]", ends[p].get(x).map_or("poison", |s| s))).collect();
                    let _ = writeln!(entry, "  %v{x}.{b} = phi {} {}", self.vars[*x], from.join(", "));
                }
            }
            entry += &bodies[b];
        }
        entry + "}\n"
    }
}

fn show(v: &Value, now: &BTreeMap<usize, String>) -> String {
    match v {
        Value::Const(s) => s.clone(),
        Value::Temp(t) => format!("%t{t}"),
        // Never set on the way here, which a checked program does not do.
        Value::Var(x) => now.get(x).cloned().unwrap_or_else(|| "poison".into()),
    }
}
