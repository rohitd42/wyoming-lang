//! Cuts functions into pieces, so that each can be compared by itself.
//!
//! A cut is the start of a block. The piece that begins there is a function of its own,
//! and what is needed later are its parameters. Where control gets to a cut, a piece
//! ends by calling the one that begins there, and gives back what that does. So a loop
//! becomes a function that calls itself, and nothing ever has to look at two rounds.
//!
//! The memory of variables is a parameter in every piece, also in the first. There it
//! holds anything, but the same on both sides. MIR never reads a variable before it is
//! set, so what a program does is the same for all of that.

use crate::layout::{Home, homes, is_bulky};
use crate::llvm::{Word, words};
use crate::mir::{MAX_WEIGHT, End, Function, Local, Operand, Place, Program, Proj, RESULT, Rvalue, Stmt};
use std::collections::BTreeSet;

/// One word that a piece takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum What {
    /// The address for a bulky result.
    Result,
    /// The number `k` of the words of this local.
    Word(Local, usize),
    /// The address of a local in memory.
    Memory(Local),
}

pub struct Pieces {
    pub homes: Vec<Home>,
    pub cuts: BTreeSet<usize>,
    /// What each block, or a later one, uses before it is set.
    live: Vec<BTreeSet<Local>>,
}

impl Pieces {
    /// Any cuts are right. Loops without one are compared as loops, which rarely works.
    pub fn new(p: &Program, f: &Function, cuts: BTreeSet<usize>) -> Pieces {
        let homes = homes(p, f);
        let live = live(f, &homes);
        Pieces { homes, cuts, live }
    }

    /// The locals that a block needs from before.
    pub fn needed(&self, block: usize) -> &BTreeSet<Local> {
        &self.live[block]
    }

    /// Whether memory for this local belongs to the frame of the function.
    pub fn is_own(&self, f: &Function, l: Local) -> bool {
        let given = f.param_locals().contains(&l) && is_bulky(&f.locals[l].ty);
        matches!(self.homes[l], Home::Memory(_)) && !given
    }

    /// What the function takes in registers.
    pub fn given(f: &Function) -> Vec<(What, Word)> {
        let mut out = vec![];
        if is_bulky(&f.locals[RESULT].ty) {
            out.push((What::Result, Word::Address));
        }
        for l in f.param_locals() {
            let ty = &f.locals[l].ty;
            let what = |k| if is_bulky(ty) { What::Memory(l) } else { What::Word(l, k) };
            out.extend(words(ty).into_iter().enumerate().map(|(k, w)| (what(k), w)));
        }
        out
    }

    /// What a piece takes: that at a cut, or the first one.
    pub fn takes(&self, f: &Function, at: Option<usize>) -> Vec<(What, Word)> {
        let own = (0..f.locals.len()).filter(|l| self.is_own(f, *l)).map(|l| (What::Memory(l), Word::Address));
        let Some(b) = at else { return Pieces::given(f).into_iter().chain(own).collect() };
        let mut out = vec![];
        if is_bulky(&f.locals[RESULT].ty) {
            out.push((What::Result, Word::Address));
        }
        for l in self.live[b].iter().copied() {
            match self.homes[l] {
                Home::Nothing => {}
                Home::Word | Home::Pair => out.extend(words(&f.locals[l].ty).into_iter().enumerate().map(|(k, w)| (What::Word(l, k), w))),
                Home::Memory(_) if self.is_own(f, l) => {}
                Home::Memory(_) => out.push((What::Memory(l), Word::Address)),
            }
        }
        out.extend(own);
        out
    }
}

/// The name of the function for a piece.
pub fn name(cut: usize) -> String {
    format!("piece.{cut}")
}

/// Where to cut so that the pieces are small: where paths meet, which includes the start
/// of every loop, after calls, and in between where there are many statements.
pub fn usual_cuts(f: &Function) -> BTreeSet<usize> {
    let mut before = vec![0; f.blocks.len()];
    let (mut seen, mut todo) = (BTreeSet::from([0]), vec![0]);
    let mut cuts = BTreeSet::new();
    let mut length = vec![0; f.blocks.len()];
    while let Some(b) = todo.pop() {
        length[b] += f.blocks[b].stmts.iter().map(|(_, s)| f.weight(s)).sum::<usize>();
        let end = &f.blocks[b].end.1;
        for n in end.successors() {
            before[n] += 1;
            if before[n] > 1 || length[b] > MAX_WEIGHT / 2 || matches!(end, End::Call { .. } | End::Act { .. } | End::Print(..)) {
                cuts.insert(n);
            }
            if seen.insert(n) {
                length[n] = if cuts.contains(&n) { 0 } else { length[b] };
                todo.push(n);
            }
        }
    }
    cuts
}

/// Which locals each block needs from before. A local in memory is needed wherever it is
/// mentioned, as this is about its address.
fn live(f: &Function, homes: &[Home]) -> Vec<BTreeSet<Local>> {
    let mut live: Vec<BTreeSet<Local>> = vec![BTreeSet::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (b, block) in f.blocks.iter().enumerate().rev() {
            let mut now: BTreeSet<Local> = block.end.1.successors().iter().flat_map(|n| live[*n].iter().copied()).collect();
            backwards_end(&block.end.1, homes, &mut now);
            block.stmts.iter().rev().for_each(|(_, s)| backwards(s, homes, &mut now));
            changed |= now != live[b];
            live[b] = now;
        }
        if !changed {
            return live;
        }
    }
}

fn read(p: &Place, now: &mut BTreeSet<Local>) {
    now.insert(p.local);
    now.extend(p.proj.iter().filter_map(|s| if let Proj::Index(i) = s { Some(*i) } else { None }));
}
fn operand(o: &Operand, now: &mut BTreeSet<Local>) {
    match o {
        Operand::Copy(p) => read(p, now),
        Operand::Move(l) => read(&(*l).into(), now),
        _ => {}
    }
}
/// The local gets a new value.
fn set(l: Local, homes: &[Home], now: &mut BTreeSet<Local>) {
    if matches!(homes[l], Home::Memory(_)) {
        now.insert(l);
    } else {
        now.remove(&l);
    }
}

/// Goes from what is live after a statement to what is live before it.
pub fn backwards(s: &Stmt, homes: &[Home], now: &mut BTreeSet<Local>) {
    match s {
        Stmt::Assign(place, r) => {
            if place.proj.is_empty() {
                set(place.local, homes, now);
            } else {
                read(place, now);
            }
            match r {
                Rvalue::Use(o) | Rvalue::Un(_, o) | Rvalue::Cast(o, _) | Rvalue::Repeat(o, _) => operand(o, now),
                Rvalue::Bin(_, a, b) | Rvalue::Wrapping(_, a, b) | Rvalue::Fits(_, a, b) => [a, b].iter().for_each(|o| operand(o, now)),
                Rvalue::Ref(_, p) | Rvalue::Len(p) | Rvalue::Discr(p) => read(p, now),
                Rvalue::Slice(_, p, a, b) => {
                    read(p, now);
                    [a, b].iter().for_each(|o| operand(o, now));
                }
                Rvalue::Aggregate(_, _, os) | Rvalue::Array(_, os) | Rvalue::Float(_, _, os) => os.iter().for_each(|o| operand(o, now)),
                Rvalue::Bytes(_) | Rvalue::Empty(_) => {}
            }
        }
        Stmt::Unpack(from, _, to) => {
            to.iter().for_each(|(_, l)| set(*l, homes, now));
            now.insert(*from);
        }
        Stmt::Dead(_) | Stmt::Proof(..) => {}
    }
}
pub fn backwards_end(end: &End, homes: &[Home], now: &mut BTreeSet<Local>) {
    match end {
        End::If(o, ..) | End::Switch(o, ..) | End::Print(o, _) => operand(o, now),
        End::Call { args, to, .. } | End::Act { args, to, .. } => {
            set(*to, homes, now);
            args.iter().for_each(|o| operand(o, now));
        }
        End::Return => {
            now.insert(RESULT);
        }
        End::Goto(_) | End::Panic | End::Unreachable => {}
    }
}
