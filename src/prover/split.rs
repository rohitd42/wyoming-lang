//! Which cases to distinguish next.

use super::state::{State, closed_parts};
use crate::kernel::{Axiom, End, Proof, Step};
use crate::logic::*;
use std::collections::HashSet;

pub enum Next {
    /// This case is impossible already, as the proof shows.
    Refuted(Term, Proof),
    Try(Term),
    /// More facts were added instead.
    Changed,
    Stuck,
}

impl State {
    pub fn next_case(&mut self) -> Next {
        // Close to the goal first, then those with few alternatives.
        let mut best: Option<((u32, usize), Term)> = None;
        for i in self.live.clone() {
            let n = self.facts[i].node();
            if n.op != Op::Or {
                continue;
            }
            let level = self.depth_of(self.facts[i]);
            let (mut open, mut refuted) = (vec![], None);
            let mut settled = false;
            for &d in &n.args {
                if self.is_late() {
                    return Next::Changed;
                }
                match self.refute_now(d) {
                    Some(proof) => refuted = Some((d, proof)),
                    None if self.is_implied(d) => settled = true,
                    None => open.push(d),
                }
                if settled || open.len() > 1 && best.is_some_and(|(n, _)| n <= (level, open.len())) {
                    break;
                }
            }
            if settled {
                continue;
            }
            if let (Some((d, proof)), true) = (refuted, open.len() <= 1) {
                return Next::Refuted(d, proof);
            }
            if best.is_none_or(|(n, _)| (level, open.len()) < n) {
                best = Some(((level, open.len()), open[0]));
            }
        }
        match best {
            Some((_, d)) => Next::Try(d),
            None => self.look_closer(),
        }
    }

    /// Whether a fact contradicts what is known, without any search.
    fn refute_now(&self, d: Term) -> Option<Proof> {
        let n = d.node();
        let place = self.facts.len();
        let (mut steps, literals, first) = if n.op == Op::And { (vec![Step::Split(place)], n.args.clone(), place + 1) } else { (vec![], vec![d], place) };
        let closure = self.closure.as_ref()?;
        let falsehood = boolean(false);
        for &l in &literals {
            if !matches!(l.node().op, Op::Or | Op::Forall(..)) && rebuild(l, &mut |x| closure.find(x)) == falsehood {
                steps.push(Step::Equal(self.live.clone(), vec![(l, falsehood)]));
                return Some(Proof { steps, end: End::Contradiction });
            }
        }
        let next = first + literals.len();
        // Places of extra facts as they will be, with an assumption after all others.
        let moved = |factors: Vec<(usize, i128)>, assumed: usize| {
            let position = |p: usize| if p < place { p } else if p < place + literals.len() { p - place + first } else { assumed };
            Step::Linear(factors.into_iter().map(|(p, f)| (position(p), f)).collect())
        };
        for &l in &literals {
            let (n, inner) = (l.node(), not(l).node());
            if n.op != Op::Not || inner.op != Op::Zero {
                continue;
            }
            let (below, above) = (lt(inner.args[0], int(0)), lt(int(0), inner.args[0]));
            let with = |c: Term| self.conflict(&[literals.as_slice(), &[c]].concat());
            if let (Some(x), Some(y)) = (with(below), with(above)) {
                steps.push(Step::Axiom(Axiom::Order(inner.args[0], int(0))));
                let done = |step: Step| Box::new(Proof { steps: vec![step], end: End::Contradiction });
                let rest = End::Cases(above, done(moved(y, next + 2)), done(Step::Reduce(next)));
                let end = End::Cases(below, done(moved(x, next + 1)), Box::new(Proof { steps: vec![], end: rest }));
                return Some(Proof { steps, end });
            }
        }
        let factors = self.conflict(&literals).filter(|f| f.iter().any(|(p, _)| *p >= place))?;
        steps.push(moved(factors, next));
        Some(Proof { steps, end: End::Contradiction })
    }

    fn is_implied(&self, d: Term) -> bool {
        let one = |l: Term| match l.node().op {
            Op::Nonneg => self.refute_now(not(l)).is_some(),
            Op::Or | Op::And | Op::Forall(..) => false,
            _ => self.closure.as_ref().is_some_and(|c| rebuild(l, &mut |x| c.find(x)) == boolean(true)),
        };
        if d.node().op == Op::And { d.node().args.iter().all(|l| one(*l)) } else { one(d) }
    }

    /// Without open alternatives, looks at values that fit all inequalities, and for
    /// something about them that cannot be.
    fn look_closer(&mut self) -> Next {
        let value = |s: &State, t: Term| {
            let (ms, k) = parts(t);
            let whole = |m: &Monomial| s.model.get(m).filter(|v| v.is_whole()).map(|v| v.0);
            ms.iter().try_fold(k, |sum, (m, c)| sum.checked_add(whole(m)?.checked_mul(*c)?))
        };
        for (m, v) in &self.model {
            if let ([x], false) = (m.as_slice(), v.is_whole()) {
                return Next::Try(le(*x, int(v.floor())));
            }
        }
        for i in self.live.clone() {
            let f = self.facts[i];
            let inner = not(f).node();
            if f.node().op == Op::Not && inner.op == Op::Zero && value(self, inner.args[0]).is_none_or(|v| v == 0) {
                let order = Axiom::Order(inner.args[0], int(0));
                if self.take(Step::Axiom(order), 0) {
                    return Next::Changed;
                }
            }
        }
        let (mut seen, mut terms) = (HashSet::new(), vec![]);
        self.live.iter().for_each(|i| closed_parts(self.facts[*i], &mut seen, &mut terms));
        let Some(closure) = self.closure.clone() else { return Next::Stuck };
        let calls: Vec<Term> = terms.into_iter().filter(|t| matches!(t.node().op, Op::Get | Op::Fn(_) | Op::Take | Op::Drop | Op::Update)).collect();
        // Two uses of an operator that would be equal if one more pair of parts were.
        for (i, x) in calls.iter().enumerate() {
            for y in &calls[..i] {
                let (m, n) = (x.node(), y.node());
                if m.op != n.op || m.sort != n.sort || closure.find(*x) == closure.find(*y) {
                    continue;
                }
                let unequal: Vec<(Term, Term)> = m.args.iter().copied().zip(n.args.iter().copied()).filter(|(a, b)| closure.find(*a) != closure.find(*b)).collect();
                let possible = unequal.iter().all(|(a, b)| match a.sort() {
                    Sort::Int => value(self, *a).zip(value(self, *b)).is_none_or(|(v, w)| v == w),
                    Sort::Seq(_) => matches!(m.op, Op::Fn(_)) && value(self, len(*a)).zip(value(self, len(*b))).is_none_or(|(v, w)| v == w),
                    _ => false,
                });
                let open = unequal.into_iter().map(|(a, b)| eq(a, b)).find(|e| !self.known.contains(e) && !self.known.contains(&not(*e)));
                if let (true, Some(e)) = (possible, open) {
                    return Next::Try(e);
                }
            }
        }
        Next::Stuck
    }
}
