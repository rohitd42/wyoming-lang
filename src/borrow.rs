//! Ownership and borrowing: no value is used after it was given away, forgotten if its
//! type forbids it, or changed behind the back of a reference.
//!
//! `solve` works out what holds at the start of each block. It is not trusted: `check`
//! goes through every statement once and confirms that those claims follow from each
//! other. Only the rules in this file have to be right.

mod solve;
#[cfg(test)]
mod tests;

use crate::mir::{Block, End, Function, Local, Operand, Place, Program, Proj, RESULT, Rvalue, Stmt, Ty};
use crate::syntax::{Res, err};
use std::collections::{BTreeMap, BTreeSet};

pub use solve::solve;

/// Some memory and how it was borrowed. Elements of a slice are not told apart.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Loan {
    mutable: bool,
    local: Local,
    path: Vec<Step>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Deref,
    Open,
    Field(u32, u32),
    Element,
}

/// What is claimed about a point of the program.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct State {
    /// Locals that hold a value.
    pub sure: BTreeSet<Local>,
    /// All locals that may hold one.
    pub maybe: BTreeSet<Local>,
    /// What each reference may point into, or the references in a value.
    pub loans: BTreeMap<Local, BTreeSet<Loan>>,
}

/// One entry for each block.
#[derive(Clone, Debug)]
pub struct Certificate {
    pub states: Vec<State>,
    /// References, and values with some inside, that may be used again.
    pub live: Vec<BTreeSet<Local>>,
}

/// Confirms a certificate. After this its claims are facts.
pub fn check(p: &Program, f: &Function, c: &Certificate) -> Res<()> {
    let entry = State { sure: f.param_locals().collect(), maybe: f.param_locals().collect(), loans: BTreeMap::new() };
    if !follows(&c.states[0], &entry) {
        return err(f.line, "internal error: the ownership certificate is wrong at the start");
    }
    for (b, block) in f.blocks.iter().enumerate() {
        let live = live_in(p, f, block, &c.live);
        let out = block_step(p, f, block, &c.states[b], &live)?;
        let live = &live[0];
        if !live.is_subset(&c.live[b]) || block.end.1.successors().iter().any(|s| !follows(&c.states[*s], &out)) {
            return err(block.end.0, "internal error: the ownership certificate is wrong here");
        }
    }
    Ok(())
}

/// Whether `claim` says nothing more than `known`.
fn follows(claim: &State, known: &State) -> bool {
    let none = BTreeSet::new();
    claim.sure.is_subset(&known.sure)
        && known.maybe.is_subset(&claim.maybe)
        && known.loans.iter().all(|(r, l)| l.is_subset(claim.loans.get(r).unwrap_or(&none)))
}

/// The references that are live before each statement of a block, and before its end.
pub fn live_in(p: &Program, f: &Function, b: &Block, starts: &[BTreeSet<Local>]) -> Vec<BTreeSet<Local>> {
    let mut live: BTreeSet<Local> = b.end.1.successors().iter().flat_map(|s| starts[*s].iter().copied()).collect();
    let is_ref = |l: &Local| p.has_refs(&f.locals[*l].ty);
    match &b.end.1 {
        End::If(o, ..) | End::Switch(o, ..) | End::Print(o, _) => live.extend(operand_local(o).filter(is_ref)),
        End::Call { args, to, .. } | End::Act { args, to, .. } => {
            live.remove(to);
            live.extend(args.iter().filter_map(operand_local).filter(is_ref));
        }
        End::Return => live.extend(Some(RESULT).filter(is_ref)),
        End::Goto(_) | End::Panic | End::Unreachable => {}
    }
    let mut out = vec![live.clone()];
    for (_, s) in b.stmts.iter().rev() {
        match s {
            Stmt::Assign(to, r) => {
                if to.proj.is_empty() {
                    live.remove(&to.local);
                } else if is_ref(&to.local) {
                    live.insert(to.local);
                }
                live.extend(reads(r).into_iter().filter(is_ref));
            }
            Stmt::Unpack(from, _, to) => {
                live.retain(|l| to.iter().all(|t| t.1 != *l));
                live.extend(Some(*from).filter(is_ref));
            }
            Stmt::Dead(l) => {
                live.remove(l);
            }
            // Proofs only talk about values.
            Stmt::Proof(..) => {}
        }
        out.push(live.clone());
    }
    out.reverse();
    out
}

fn operand_local(o: &Operand) -> Option<Local> {
    match o {
        Operand::Copy(p) => Some(p.local),
        Operand::Move(l) => Some(*l),
        _ => None,
    }
}

fn operands(r: &Rvalue) -> Vec<&Operand> {
    match r {
        Rvalue::Use(a) | Rvalue::Un(_, a) | Rvalue::Cast(a, _) | Rvalue::Repeat(a, _) => vec![a],
        Rvalue::Bin(_, a, b) | Rvalue::Wrapping(_, a, b) | Rvalue::Fits(_, a, b) | Rvalue::Slice(_, _, a, b) => vec![a, b],
        Rvalue::Float(_, _, xs) => xs.iter().collect(),
        Rvalue::Aggregate(_, _, all) | Rvalue::Array(_, all) => all.iter().collect(),
        Rvalue::Ref(..) | Rvalue::Len(_) | Rvalue::Discr(_) | Rvalue::Bytes(_) | Rvalue::Empty(_) => vec![],
    }
}
fn reads(r: &Rvalue) -> Vec<Local> {
    let place = match r {
        Rvalue::Ref(_, p) | Rvalue::Slice(_, p, ..) | Rvalue::Len(p) | Rvalue::Discr(p) => Some(p.local),
        _ => None,
    };
    operands(r).into_iter().filter_map(operand_local).chain(place).collect()
}

/// What holds at the end of a block, if everything in it is allowed.
fn block_step(p: &Program, f: &Function, b: &Block, start: &State, live: &[BTreeSet<Local>]) -> Res<State> {
    let mut at = Point { p, f, line: 0, s: start.clone(), live: &live[0] };
    for ((line, s), live) in b.stmts.iter().zip(live) {
        (at.line, at.live) = (*line, live);
        at.stmt(s)?;
    }
    (at.line, at.live) = (b.end.0, &live[b.stmts.len()]);
    match &b.end.1 {
        End::If(o, ..) | End::Switch(o, ..) | End::Print(o, _) => at.operand(o)?,
        End::Call { args, to, .. } | End::Act { args, to, .. } => {
            if let (End::Act { .. }, Some(Ty::Ref(true, t))) = (&b.end.1, args.first().map(|a| p.operand_ty(f, a)))
                && p.has_refs(&t)
            {
                return at.fail("references cannot be changed through another reference");
            }
            // Its memory is cleared before the call, so nothing may still need it.
            if at.s.maybe.contains(to) {
                return at.fail("internal error: the result of a call goes to a local that is in use");
            }
            let loans = args.iter().filter_map(operand_local).flat_map(|l| at.loans_of(l)).collect();
            args.iter().try_for_each(|a| at.operand(a))?;
            at.store(*to, loans)?;
        }
        End::Return => {
            at.need(RESULT)?;
            if at.loans_of(RESULT).iter().any(|l| l.path.first() != Some(&Step::Deref)) {
                return at.fail("the result points to something that is gone by then");
            }
            let left = at.s.maybe.iter().find(|l| **l != RESULT && !p.is_droppable(&f.locals[**l].ty));
            if let Some(l) = left {
                return at.fail(format!("'{}' is never used up", f.locals[*l].name));
            }
        }
        End::Goto(_) | End::Panic | End::Unreachable => {}
    }
    Ok(at.s)
}

#[derive(Clone, Copy, PartialEq)]
enum Access {
    Read,
    Write,
}

struct Point<'a> {
    p: &'a Program,
    f: &'a Function,
    line: u32,
    s: State,
    /// Before the statement, which is early enough for all that it does.
    live: &'a BTreeSet<Local>,
}

impl Point<'_> {
    fn fail<T>(&self, text: impl Into<String>) -> Res<T> {
        err(self.line, text)
    }
    fn name(&self, l: Local) -> String {
        let n = &self.f.locals[l].name;
        if n.is_empty() { "this value".into() } else { format!("'{n}'") }
    }
    fn loans_of(&self, l: Local) -> BTreeSet<Loan> {
        self.s.loans.get(&l).cloned().unwrap_or_default()
    }

    fn need(&self, l: Local) -> Res<()> {
        if self.s.sure.contains(&l) {
            return Ok(());
        }
        self.fail(format!("{} may have no value here: it was given away or never set", self.name(l)))
    }

    /// Checks that no live reference minds.
    fn access(&self, place: &Place, how: Access) -> Res<()> {
        let path = path(place);
        for r in self.live {
            for loan in self.s.loans.get(r).into_iter().flatten() {
                let overlap = loan.local == place.local && loan.path.iter().zip(&path).all(|(a, b)| a == b);
                if overlap && (loan.mutable || how == Access::Write) {
                    let how = if how == Access::Write { "changed or given away" } else { "used" };
                    return self.fail(format!("{} is {how} while {} borrows it", self.name(place.local), self.name(*r)));
                }
            }
        }
        Ok(())
    }

    /// The indices in a place have to be there as well.
    fn place(&self, place: &Place, how: Access) -> Res<()> {
        self.need(place.local)?;
        for p in &place.proj {
            if let Proj::Index(i) = p {
                self.need(*i)?;
                self.access(&(*i).into(), Access::Read)?;
            }
        }
        let shared = matches!(self.f.locals[place.local].ty, Ty::Ref(false, _)) && !place.proj.is_empty();
        if how == Access::Write && shared {
            return self.fail(format!("{} is a shared reference, so what it points to cannot change", self.name(place.local)));
        }
        self.access(place, how)
    }

    fn operand(&mut self, o: &Operand) -> Res<()> {
        match o {
            Operand::Copy(p) => {
                self.place(p, Access::Read)?;
                if !self.p.is_copy(&self.p.place_ty(self.f, p)) {
                    return self.fail("internal error: a copy of something that is not Copy");
                }
            }
            Operand::Move(l) => {
                self.place(&(*l).into(), Access::Write)?;
                self.gone(*l);
            }
            Operand::Int(..) | Operand::Bool(_) | Operand::Float(..) | Operand::Unit => {}
        }
        Ok(())
    }

    fn gone(&mut self, l: Local) {
        self.s.sure.remove(&l);
        self.s.maybe.remove(&l);
        self.s.loans.remove(&l);
    }

    /// Puts a new value into a local.
    fn store(&mut self, to: Local, loans: BTreeSet<Loan>) -> Res<()> {
        let ty = &self.f.locals[to].ty;
        if self.s.maybe.contains(&to) && !self.p.is_droppable(ty) {
            return self.fail(format!("the old value of {} would be lost", self.name(to)));
        }
        if !ty.is_ref() {
            self.access(&to.into(), Access::Write)?;
        }
        self.s.sure.insert(to);
        self.s.maybe.insert(to);
        if self.p.has_refs(ty) {
            self.s.loans.insert(to, loans);
        }
        self.forget_loans_through(to);
        Ok(())
    }
    /// What a reference pointed to cannot be reached through it once it is overwritten.
    fn forget_loans_through(&mut self, r: Local) {
        for loans in self.s.loans.values_mut() {
            loans.retain(|l| l.local != r || l.path.first() != Some(&Step::Deref));
        }
    }

    fn borrow(&self, mutable: bool, place: &Place) -> Res<BTreeSet<Loan>> {
        self.place(place, if mutable { Access::Write } else { Access::Read })?;
        // Through a reference, the new one also depends on what that one does. The same goes
        // for references inside of what is borrowed.
        let mut loans = self.loans_of(place.local);
        loans.insert(Loan { mutable, local: place.local, path: path(place) });
        Ok(loans)
    }

    fn stmt(&mut self, s: &Stmt) -> Res<()> {
        match s {
            Stmt::Assign(to, r) => {
                let mut loans = BTreeSet::new();
                match r {
                    Rvalue::Ref(m, p) | Rvalue::Slice(m, p, ..) => loans = self.borrow(*m, p)?,
                    Rvalue::Len(p) | Rvalue::Discr(p) => self.place(p, Access::Read)?,
                    _ => loans = operands(r).into_iter().filter_map(operand_local).flat_map(|l| self.loans_of(l)).collect(),
                }
                operands(r).into_iter().try_for_each(|o| self.operand(o))?;
                if to.proj.is_empty() {
                    return self.store(to.local, loans);
                }
                self.place(to, Access::Write)?;
                let ty = self.p.place_ty(self.f, to);
                if !self.p.is_droppable(&ty) {
                    return self.fail("the old value would be lost");
                }
                if self.p.has_refs(&ty) {
                    // Whoever owns the value would not know what is borrowed from then on.
                    if to.proj.first() == Some(&Proj::Deref) {
                        return self.fail("references cannot be changed through another reference");
                    }
                    self.s.loans.entry(to.local).or_default().extend(loans);
                }
            }
            Stmt::Unpack(from, variant, to) => {
                self.place(&(*from).into(), Access::Write)?;
                let Ty::Adt(id) = self.f.locals[*from].ty else { return self.fail("internal error: this cannot be unpacked") };
                for (i, (name, ty)) in self.p.adts[id as usize].variants[*variant as usize].1.iter().enumerate() {
                    if to.iter().all(|(j, _)| *j != i as u32) && !self.p.is_droppable(ty) {
                        return self.fail(format!("the field '{name}' has to be used, as its type is not Drop"));
                    }
                }
                let loans = self.loans_of(*from);
                self.gone(*from);
                for (k, (i, l)) in to.iter().enumerate() {
                    if to[..k].iter().any(|(j, _)| i == j) {
                        return self.fail("internal error: a field is taken twice");
                    }
                    self.store(*l, loans.clone())?;
                }
            }
            Stmt::Dead(l) => {
                if self.s.maybe.contains(l) && !self.p.is_droppable(&self.f.locals[*l].ty) {
                    return self.fail(format!("{} has to be used up, as its type is not Drop", self.name(*l)));
                }
                if !self.f.locals[*l].ty.is_ref() {
                    self.access(&(*l).into(), Access::Write)?;
                }
                self.gone(*l);
                self.forget_loans_through(*l);
            }
            Stmt::Proof(..) => {}
        }
        Ok(())
    }
}

fn path(p: &Place) -> Vec<Step> {
    let step = |p: &Proj| match p {
        Proj::Deref => Step::Deref,
        Proj::Open => Step::Open,
        Proj::Field(v, i) => Step::Field(*v, *i),
        Proj::Index(_) => Step::Element,
    };
    p.proj.iter().map(step).collect()
}
