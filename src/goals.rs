//! What has to be proven about a function, so that it never faults, keeps its contract
//! and keeps its promises.
//!
//! This follows every path through the MIR with terms in place of values. A loop is
//! entered once, with fresh values for all that it changes and only its invariants known
//! about them. A call uses only the contract of the other function. A mutable borrow
//! gives its lender the final value at once, as a value not known yet; when the borrow
//! is last used, that value turns out to be the current one.

pub mod arithmetic;
mod calls;
mod loops;
mod promises;
mod state;
#[cfg(test)]
mod tests;

pub use promises::promises;

use crate::borrow::{Certificate, live_in};
use crate::logic::*;
use crate::float::FloatOp;
use crate::mir::{Act, End, Function, Local, MAX_ELEMENTS, Named as Name, Operand, Place, Program, Proj, RESULT, Rvalue, Scope, Stmt, Ty};
use crate::spec::{Env, Named, Obligation, Specs, bytes};
use crate::syntax::{Res, UnOp, err};
use state::{Io, State, Val};
use std::collections::BTreeSet;

const MAX_PATHS: usize = 4000;
/// Up to this length a repeated value is written out.
const SHORT: u64 = 16;

pub struct Exec<'a> {
    specs: &'a Specs<'a>,
    p: &'a Program,
    id: usize,
    f: &'a Function,
    c: &'a Certificate,
    /// The parameters at the start, and what went in and out before.
    entry: Vec<Val>,
    io: Io,
    measure: Option<Term>,
    line: u32,
    out: Vec<Obligation>,
}

/// All obligations of one function. The certificate must have been checked.
pub fn goals(specs: &Specs, id: usize, c: &Certificate) -> Res<Vec<Obligation>> {
    let p = &specs.module.program;
    let f = &p.functions[id];
    let io = Io::unknown();
    let mut x = Exec { specs, p, id, f, c, entry: vec![], io, measure: None, line: f.line, out: vec![] };
    let mut start = State { locals: vec![None; f.locals.len()], ..State::default_with(io) };
    for l in f.param_locals() {
        let v = x.unknown(&mut start, &f.locals[l].name, &f.locals[l].ty);
        start.locals[l] = Some(v);
        x.entry.push(v);
    }
    let env = x.contract_env(f, &x.entry, None, (io, None));
    for r in &f.contract.requires {
        start.learn(specs.formula(r, &env)?);
    }
    x.measure = f.contract.decreases.as_ref().map(|m| specs.number(m, &env)).transpose()?;
    let mut todo = vec![(0, start)];
    let mut paths = 0;
    while let Some((block, state)) = todo.pop() {
        paths += 1;
        if paths > MAX_PATHS {
            return err(f.line, format!("'{}' has too many paths to check; split it into smaller functions", f.name));
        }
        x.block(block, state, &mut todo)?;
    }
    Ok(x.out)
}

impl Exec<'_> {
    /// Some value of a type. A mutable reference also gets a final value.
    fn unknown(&self, s: &mut State, name: &str, ty: &Ty) -> Val {
        let name = if name.is_empty() { "t" } else { name };
        let mut one = |name: &str| {
            let t = if ty.target() == &Ty::Unit { self.specs.unit() } else { fresh(name, self.specs.sort(ty)) };
            self.specs.typed(t, ty).into_iter().for_each(|f| s.learn(f));
            t
        };
        let now = one(name);
        let end = ty.is_mut_ref().then(|| one(&format!("{name}.new")));
        if let (Some(end), Ty::Slice(_)) = (end, ty.target()) {
            s.learn(eq(len(now), len(end)));
        }
        Val { now, end }
    }

    /// Something that has to be proven from what is known.
    fn show(&mut self, s: &mut State, what: impl Into<String>, claim: Term) {
        let mut k = crate::spec::Known { function: &self.f.name, facts: std::mem::take(&mut s.facts), out: &mut self.out };
        k.show(self.line, what, claim);
        s.facts = k.facts;
    }

    /// The meaning of names inside the function.
    fn env(&self, s: &State, scope: &Scope) -> Env {
        let mut env: Env = scope
            .iter()
            .map(|(name, n)| {
                let v = match *n {
                    Name::Ghost(g) => Named { now: s.ghosts.get(&g).copied(), ..Named::default() },
                    Name::Local(l) => Named {
                        old: self.f.param_locals().contains(&l).then(|| self.entry[l - 1].now),
                        now: s.locals[l].map(|v| v.now),
                        new: s.locals[l].and_then(|v| v.end),
                    },
                };
                (name.clone(), v)
            })
            .collect();
        if self.f.promises.io {
            env.insert("output".into(), Named { old: Some(self.io.output), now: Some(s.io.output), new: None });
            env.insert("input".into(), Named { old: Some(self.io.input), now: Some(s.io.input), new: None });
        }
        env
    }

    fn block(&mut self, b: usize, mut s: State, todo: &mut Vec<(usize, State)>) -> Res<()> {
        let f = self.f;
        let block = &f.blocks[b];
        let live = live_in(self.p, f, block, &self.c.live);
        self.finish_borrows(&mut s, &live[0]);
        if let Some(head) = &block.head
            && !self.at_loop(b, head, &mut s)?
        {
            return Ok(());
        }
        for ((line, stmt), live) in block.stmts.iter().zip(&live[1..]) {
            self.line = *line;
            self.stmt(&mut s, stmt)?;
            self.finish_borrows(&mut s, live);
        }
        self.line = block.end.0;
        let mut go = |s: &State, fact: Term, to: usize| {
            if fact != boolean(false) {
                let mut s = s.clone();
                s.learn(fact);
                todo.push((to, s));
            }
        };
        match &block.end.1 {
            End::Goto(to) => todo.push((*to, s)),
            End::If(c, yes, no) => {
                let c = self.operand(&mut s, c).now;
                go(&s, not(c), *no);
                go(&s, c, *yes);
            }
            End::Switch(on, cases, other) => {
                let origin = if let Operand::Copy(p) = on { s.discriminants.get(&p.local).copied().filter(|_| p.proj.is_empty()) } else { None };
                let on = self.operand(&mut s, on).now;
                let test = |n: i128| match (origin, on.sort()) {
                    (Some(x), _) => is(x, n as u32),
                    (None, Sort::Bool) => if n == 0 { not(on) } else { on },
                    _ => eq(on, int(n)),
                };
                go(&s, all(cases.iter().map(|c| not(test(c.0)))), *other);
                cases.iter().rev().for_each(|(n, to)| go(&s, test(*n), *to));
            }
            End::Call { function, args, to, next } => {
                self.call(&mut s, *function, args, *to)?;
                todo.push((*next, s));
            }
            End::Print(what, next) => {
                let what = self.operand(&mut s, what).now;
                s.io.output = append(s.io.output, what);
                todo.push((*next, s));
            }
            End::Act { act, args, to, next } => {
                self.act(&mut s, *act, args, *to)?;
                todo.push((*next, s));
            }
            End::Return => {
                let none = BTreeSet::from([RESULT]);
                self.finish_borrows(&mut s, &none);
                let env = self.contract_env(f, &self.entry, s.locals[RESULT], (self.io, Some(s.io)));
                for e in &f.contract.ensures {
                    let claim = self.specs.formula(e, &env)?;
                    self.line = e.line;
                    self.show(&mut s, "what the function ensures", claim);
                }
            }
            End::Panic if f.promises.never_panics => self.show(&mut s, "that this never panics", boolean(false)),
            End::Panic => {}
            End::Unreachable => self.show(&mut s, "that control does not get here", boolean(false)),
        }
        Ok(())
    }

    /// A reference that is not used again leaves its current value behind.
    fn finish_borrows(&self, s: &mut State, live: &BTreeSet<Local>) {
        for l in 0..s.locals.len() {
            if let Some(Val { now, end: Some(end) }) = s.locals[l]
                && !live.contains(&l)
                && s.finished.insert(l)
            {
                s.learn(eq(now, end));
            }
        }
    }

    fn stmt(&mut self, s: &mut State, stmt: &Stmt) -> Res<()> {
        match stmt {
            Stmt::Assign(to, r) => {
                let v = self.rvalue(s, r)?;
                self.store(s, to, v);
                if let (Rvalue::Discr(of), []) = (r, to.proj.as_slice()) {
                    let of = self.read(s, of);
                    s.discriminants.insert(to.local, of);
                }
            }
            Stmt::Unpack(from, variant, to) => {
                let whole = s.locals[*from].take().expect("checked by the certificate").now;
                self.show(s, "that this is the right variant", is(whole, *variant));
                for (i, l) in to {
                    self.store(s, &(*l).into(), Val::plain(field(whole, *variant, *i)));
                }
            }
            Stmt::Dead(l) => s.locals[*l] = None,
            Stmt::Proof(stmts, scope, first) => {
                let mut env = self.env(s, scope);
                let mut k = crate::spec::Known { function: &self.f.name, facts: std::mem::take(&mut s.facts), out: &mut self.out };
                self.specs.proof(stmts, &mut env, &mut k, None)?;
                s.facts = k.facts;
                let names = stmts.iter().filter_map(|s| if let crate::syntax::ProofStmt::Let(_, n, _) = s { Some(n) } else { None });
                for (i, n) in names.enumerate() {
                    s.ghosts.insert(first + i as u32, env[n].now.unwrap());
                }
            }
        }
        Ok(())
    }

    fn operand(&mut self, s: &mut State, o: &Operand) -> Val {
        match o {
            Operand::Copy(p) => Val::plain(self.read(s, p)),
            Operand::Move(l) => {
                s.finished.remove(l);
                s.locals[*l].take().expect("checked by the certificate")
            }
            Operand::Int(n, _) => Val::plain(int(*n)),
            Operand::Bool(b) => Val::plain(boolean(*b)),
            Operand::Float(b, wide) => Val::plain(self.specs.float(FloatOp::FromBits, *wide, &[int(i128::from(*b))])),
            Operand::Unit => Val::plain(self.specs.unit()),
        }
    }

    /// The value of each step on the way to a place, which has to exist.
    fn walk(&mut self, s: &mut State, place: &Place) -> Vec<Term> {
        let mut at = s.locals[place.local].expect("checked by the certificate").now;
        let mut out = vec![at];
        for p in &place.proj {
            at = match p {
                Proj::Deref | Proj::Open => at,
                Proj::Field(v, i) => {
                    self.show(s, "that this is the right variant", is(at, *v));
                    field(at, *v, *i)
                }
                Proj::Index(i) => {
                    let i = s.locals[*i].expect("checked by the certificate").now;
                    self.show(s, "that this index is in bounds", and(le(int(0), i), lt(i, len(at))));
                    get(at, i)
                }
            };
            out.push(at);
        }
        out
    }
    fn read(&mut self, s: &mut State, place: &Place) -> Term {
        *self.walk(s, place).last().unwrap()
    }

    fn store(&mut self, s: &mut State, place: &Place, v: Val) {
        s.discriminants.remove(&place.local);
        if place.proj.is_empty() {
            s.finished.remove(&place.local);
            s.locals[place.local] = Some(v);
            return;
        }
        let steps = self.walk(s, place);
        let mut new = v.now;
        for (p, whole) in place.proj.iter().zip(&steps).rev() {
            new = match p {
                Proj::Deref | Proj::Open => new,
                Proj::Index(i) => update(*whole, s.locals[*i].unwrap().now, new),
                Proj::Field(v, i) => {
                    let sort = whole.sort();
                    let count = data(&sort).variants[*v as usize].1.len() as u32;
                    ctor(&sort, *v, (0..count).map(|j| if j == *i { new } else { field(*whole, *v, j) }).collect())
                }
            };
        }
        s.locals[place.local].as_mut().unwrap().now = new;
    }

    /// Lends a place. The lender has the final value from now on.
    fn lend(&mut self, s: &mut State, place: &Place, ty: &Ty) -> Val {
        let now = self.read(s, place);
        let v = self.unknown(s, "borrowed", &Ty::Ref(true, ty.clone().into()));
        // Only the final value of the new reference is unknown.
        s.learn(eq(v.now, now));
        self.store(s, place, Val::plain(v.end.unwrap()));
        Val { now, end: v.end }
    }

    fn rvalue(&mut self, s: &mut State, r: &Rvalue) -> Res<Val> {
        Ok(Val::plain(match r {
            Rvalue::Use(o) => return Ok(self.operand(s, o)),
            Rvalue::Bin(op, a, b) => {
                let ty = self.p.operand_ty(self.f, a);
                let (a, b) = (self.operand(s, a).now, self.operand(s, b).now);
                if let Ty::Int(t) = ty {
                    self.show(s, arithmetic::what(*op), arithmetic::fits(*op, a, b, t));
                    self.exact(s, *op, a, b, t)
                } else {
                    arithmetic::truth(*op, a, b)
                }
            }
            Rvalue::Wrapping(op, a, b) => {
                let Ty::Int(t) = self.p.operand_ty(self.f, a) else { unreachable!() };
                let (a, b) = (self.operand(s, a).now, self.operand(s, b).now);
                let exact = self.exact(s, *op, a, b, t);
                arithmetic::wrap(exact, t)
            }
            Rvalue::Fits(op, a, b) => {
                let Ty::Int(t) = self.p.operand_ty(self.f, a) else { unreachable!() };
                let (a, b) = (self.operand(s, a).now, self.operand(s, b).now);
                arithmetic::fits(*op, a, b, t)
            }
            Rvalue::Un(op, a) => {
                let ty = self.p.operand_ty(self.f, a);
                let a = self.operand(s, a).now;
                match (op, ty) {
                    (UnOp::Not, Ty::Bool) => not(a),
                    (UnOp::Not, Ty::Int(t)) => sub(int(if t.signed { -1 } else { t.max() }), a),
                    _ => return err(self.line, "internal error: an operator that does not exist here"),
                }
            }
            Rvalue::Ref(false, p) => self.read(s, p),
            Rvalue::Ref(true, p) => {
                let ty = self.p.place_ty(self.f, p);
                return Ok(self.lend(s, p, &ty));
            }
            Rvalue::Slice(m, p, from, to) => {
                let (from, to) = (self.operand(s, from).now, self.operand(s, to).now);
                let whole = self.read(s, p);
                self.show(s, "that this range is in bounds", all([le(int(0), from), le(from, to), le(to, len(whole))]));
                let now = take(drop(whole, from), sub(to, from));
                if !m {
                    return Ok(Val::plain(now));
                }
                let (Ty::Array(of, _) | Ty::Slice(of)) = self.p.place_ty(self.f, p) else { unreachable!() };
                let end = self.unknown(s, "part.new", &Ty::Ref(false, Ty::Slice(of).into())).now;
                s.learn(eq(len(end), sub(to, from)));
                let rest = append(take(whole, from), append(end, drop(whole, to)));
                self.store(s, p, Val::plain(rest));
                return Ok(Val { now, end: Some(end) });
            }
            Rvalue::Len(p) => len(self.read(s, p)),
            Rvalue::Cast(a, to) => {
                let ty = self.p.operand_ty(self.f, a);
                let a = self.operand(s, a).now;
                match ty {
                    Ty::Int(from) if to.holds(from.min()) && to.holds(from.max()) => a,
                    Ty::Int(_) => arithmetic::wrap(a, *to),
                    _ => ite(a, int(1), int(0)),
                }
            }
            Rvalue::Float(op, wide, xs) => {
                let xs: Vec<Term> = xs.iter().map(|x| self.operand(s, x).now).collect();
                let v = self.specs.float(*op, *wide, &xs);
                self.specs.typed(v, &op.result(*wide)).into_iter().for_each(|f| s.learn(f));
                v
            }
            Rvalue::Aggregate(id, variant, fields) => {
                let sort = self.specs.sort(&Ty::Adt(*id));
                let fields = fields.iter().map(|o| self.operand(s, o).now).collect();
                let t = ctor(&sort, *variant, fields);
                for i in self.specs.invariants(t, *id)? {
                    self.show(s, "the invariant of this value", i);
                }
                t
            }
            Rvalue::Array(ty, items) => {
                let start = empty(self.specs.sort(ty));
                items.iter().fold(start, |a, o| append(a, unit(self.operand(s, o).now)))
            }
            Rvalue::Repeat(x, n) => {
                let ty = self.p.operand_ty(self.f, x);
                let x = self.operand(s, x).now;
                if *n <= SHORT {
                    (0..*n).fold(empty(x.sort()), |a, _| append(a, unit(x)))
                } else {
                    let t = self.unknown(s, "repeated", &Ty::Array(ty.into(), *n)).now;
                    let i = var("i'0", Sort::Int);
                    s.learn(forall(i, implies(and(le(int(0), i), lt(i, len(t))), eq(get(t, i), x))));
                    t
                }
            }
            Rvalue::Discr(p) => {
                let x = self.read(s, p);
                let count = data(&x.sort()).variants.len() as u32;
                (0..count - 1).rev().fold(int(i128::from(count - 1)), |rest, v| ite(is(x, v), int(i128::from(v)), rest))
            }
            Rvalue::Bytes(b) => bytes(b),
            Rvalue::Empty(ty) => empty(self.specs.sort(ty)),
        }))
    }
}

