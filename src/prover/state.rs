//! The facts of one branch of the search, and everything that follows without cases.

use super::clock;
use super::arith::{Answer, Fraction, Row, solve};
use crate::kernel::closure::Closure;
use crate::kernel::{Axiom, Step, apply_step, reduce};
use crate::logic::*;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::Duration;

const MAX_COMPUTED: usize = 200;

#[derive(Clone)]
pub struct State {
    /// Exactly the kernel's list.
    pub facts: Vec<Term>,
    /// Places of the facts that have not been replaced by better ones.
    pub live: Vec<usize>,
    pub known: HashSet<Term>,
    pub steps: Vec<Step>,
    used: HashSet<Axiom>,
    unfolded: HashSet<Term>,
    pub instances: HashSet<(Term, Term)>,
    /// How many unfoldings and instances led to a term.
    pub level: HashMap<Term, u32>,
    pub closure: Option<Rc<Closure>>,
    /// A step did not work, so there is no use in going on.
    pub broken: bool,
    /// Values for sums that fit all inequalities.
    pub model: HashMap<Monomial, Fraction>,
    /// By `clock`.
    deadline: Duration,
}

/// All parts of a term that contain no bound variable.
pub fn closed_parts(t: Term, seen: &mut HashSet<Term>, out: &mut Vec<Term>) {
    if !seen.insert(t) {
        return;
    }
    t.children().into_iter().for_each(|c| closed_parts(c, seen, out));
    if !has_bound(t) {
        out.push(t);
    }
}

fn is_recursive(id: u32) -> bool {
    fn calls(id: u32, t: Term) -> bool {
        t.node().op == Op::Fn(id) || t.children().into_iter().any(|c| calls(id, c))
    }
    function(id).body.is_some_and(|b| calls(id, b))
}

impl State {
    #[cfg(test)]
    pub fn new(facts: Vec<Term>) -> State {
        let live = (0..facts.len()).collect();
        State::with_live(facts, live, Duration::MAX)
    }
    /// Only looks at some of the facts.
    pub fn with_live(facts: Vec<Term>, live: Vec<usize>, deadline: Duration) -> State {
        let known = live.iter().map(|i| facts[*i]).collect();
        let mut s = State {
            facts,
            live,
            known,
            steps: vec![],
            used: HashSet::new(),
            unfolded: HashSet::new(),
            instances: HashSet::new(),
            level: HashMap::new(),
            closure: None,
            broken: false,
            model: HashMap::new(),
            deadline,
        };
        for f in s.facts.clone() {
            s.set_level(f, 0);
        }
        s
    }

    /// The same with one more fact, to be refuted on its own.
    pub fn with(&self, c: Term) -> State {
        let mut s = State { steps: vec![], ..self.clone() };
        s.assume(c);
        s
    }
    pub fn assume(&mut self, c: Term) {
        self.push(c, 0);
    }

    fn set_level(&mut self, t: Term, level: u32) {
        if let Entry::Vacant(e) = self.level.entry(t) {
            e.insert(level);
            t.children().into_iter().for_each(|c| self.set_level(c, level));
        }
    }

    /// New parts of `to` count as deep as the deepest part of the term they replace.
    fn inherit_level(&mut self, from: Term, to: Term) {
        let level = self.depth_of(from);
        self.set_level(to, level);
    }
    pub fn depth_of(&self, t: Term) -> u32 {
        let own = if matches!(t.node().op, Op::Fn(_) | Op::Get) { self.level.get(&t).copied().unwrap_or(0) } else { 0 };
        t.children().into_iter().map(|c| self.depth_of(c)).fold(own, u32::max)
    }

    fn push(&mut self, fact: Term, level: u32) {
        self.set_level(fact, level);
        if self.known.insert(fact) && fact != boolean(true) {
            self.live.push(self.facts.len());
        }
        self.facts.push(fact);
    }

    /// Whether the time is up, which ends the search. A single round can take long, so its
    /// parts ask as well.
    pub fn is_late(&mut self) -> bool {
        self.broken |= clock() >= self.deadline;
        self.broken
    }

    /// Takes a step and says whether it added anything.
    pub fn take(&mut self, step: Step, level: u32) -> bool {
        if self.is_late() {
            return false;
        }
        // Such as an equality reasoning that got too big for the kernel.
        let Ok(new) = apply_step(&self.facts, &step) else {
            self.broken = true;
            return false;
        };
        self.accept(step, new, level)
    }
    fn accept(&mut self, step: Step, new: Vec<Term>, level: u32) -> bool {
        self.steps.push(step);
        let before = self.known.len();
        new.into_iter().for_each(|f| self.push(f, level));
        self.known.len() > before
    }

    pub fn literals(&self) -> Vec<Term> {
        self.live.iter().map(|i| self.facts[*i]).filter(|f| !matches!(f.node().op, Op::Or | Op::And | Op::Forall(..))).collect()
    }

    fn is_closed(&self) -> bool {
        self.known.contains(&boolean(false))
    }

    /// Adds what follows without cases. True if that is a contradiction.
    pub fn settle(&mut self, depth: u32) -> bool {
        loop {
            while self.simplify() && !self.broken {}
            if self.is_late() {
                return false;
            }
            if self.is_closed() {
                return true;
            }
            if self.solve_equations() || self.add_axioms() || self.unfold(depth) || self.instantiate(depth) {
                continue;
            }
            if self.use_closure() {
                continue;
            }
            let (rows, places, sums) = self.rows(&[]);
            match solve(&rows, sums.len()) {
                Answer::Contradiction(factors) => {
                    self.take(Step::Linear(factors.into_iter().map(|(r, f)| (places[r], f)).collect()), 0);
                    return true;
                }
                Answer::Possible(values) => self.model = sums.into_iter().zip(values).collect(),
                Answer::GaveUp => self.model.clear(),
            }
            return false;
        }
    }

    fn simplify(&mut self) -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < self.live.len() && !self.is_closed() {
            let place = self.live[i];
            let f = self.facts[place];
            let step = match &f.node().op {
                Op::And => Some(Step::Split(place)),
                Op::Not if matches!(not(f).node().op, Op::Forall(..)) => {
                    let Op::Forall(name, sort) = not(f).node().op.clone() else { unreachable!() };
                    Some(Step::Witness(place, fresh(&name, sort)))
                }
                _ => {
                    self.known.remove(&f);
                    let r = reduce(f, &self.known);
                    self.known.insert(f);
                    (r != f).then_some(Step::Reduce(place))
                }
            };
            match step {
                Some(step) => {
                    self.live.remove(i);
                    self.take(step, 0);
                    changed = true;
                }
                None => i += 1,
            }
        }
        changed
    }

    /// Replaces a name by what it is known to equal, everywhere.
    fn solve_equations(&mut self) -> bool {
        for k in 0..self.live.len() {
            let f = self.facts[self.live[k]];
            let Some((from, to)) = solved(f) else { continue };
            let map = HashMap::from([(from, to)]);
            let by = self.live[k];
            let mut changed = false;
            for place in self.live.clone() {
                let g = self.facts[place];
                let h = replace(g, &mut |x, _| map.get(&x).copied());
                if place != by && g != h {
                    self.inherit_level(g, h);
                    self.live.retain(|p| *p != place);
                    self.take(Step::Replace { fact: place, by, what: from }, 0);
                    changed = true;
                }
            }
            if !changed {
                continue;
            }
            return true;
        }
        false
    }

    /// The axioms that say something about the terms at hand.
    fn add_axioms(&mut self) -> bool {
        let (mut seen, mut terms) = (HashSet::new(), vec![]);
        self.live.iter().for_each(|i| closed_parts(self.facts[*i], &mut seen, &mut terms));
        let mut axioms = vec![];
        let by_height = terms.iter().any(|t| t.node().op == Op::Height);
        for &t in &terms {
            let n = t.node();
            // Equations may replace what is inside of a value later.
            if by_height && matches!(n.op, Op::Field(..) | Op::Get) && matches!(n.sort, Sort::Data(_) | Sort::Seq(_)) {
                axioms.push(Axiom::Height(t));
            }
            match &n.op {
                Op::Ite => axioms.push(Axiom::Ite(t)),
                Op::Div | Op::Mod => axioms.push(Axiom::Division(n.args[0], n.args[1])),
                Op::BitAnd | Op::BitOr | Op::BitXor => axioms.push(Axiom::Bits(t)),
                Op::Len => axioms.push(Axiom::Length(n.args[0])),
                Op::Get => axioms.push(Axiom::Element(t)),
                Op::Height => axioms.push(Axiom::Height(n.args[0])),
                Op::Is(_) | Op::Field(..) => axioms.push(Axiom::Variants(n.args[0])),
                Op::Take | Op::Drop => {
                    axioms.extend([Axiom::Part(t), Axiom::Length(t)]);
                    let (s, k) = (n.args[0], n.args[1]);
                    let next = add(k, int(1));
                    if n.op == Op::Take && seen.contains(&take(s, next)) {
                        axioms.push(Axiom::TakeMore(s, k));
                    }
                    if n.op == Op::Drop && seen.contains(&drop(s, next)) {
                        axioms.push(Axiom::DropLess(s, k));
                    }
                }
                Op::Poly(ms, _) => {
                    for (m, _) in ms.iter().filter(|(m, _)| m.len() == 2) {
                        axioms.push(Axiom::Product(m[0], m[1]));
                        for (x, y) in [(m[0], m[1]), (m[1], m[0])] {
                            axioms.extend(self.limits(x).into_iter().map(|above| Axiom::Product(above, y)));
                        }
                    }
                }
                _ => {}
            }
            // A whole sequence that ends where a part would.
            if let (Op::Fn(_), args) = (&n.op, &n.args) {
                for s in args {
                    let m = s.node();
                    if m.op == Op::Take && m.args[1].node().op != Op::Len && seen.contains(&take(m.args[0], sub(m.args[1], int(1)))) {
                        axioms.push(Axiom::TakeMore(m.args[0], sub(m.args[1], int(1))));
                    }
                }
            }
        }
        for i in &self.live {
            let f = self.facts[*i];
            let (n, inner) = (f.node(), if f.node().op == Op::Not { f.node().args[0].node() } else { f.node() });
            if inner.op != Op::Eq {
                continue;
            }
            for &x in &inner.args {
                if let Sort::Data(_) = x.sort() {
                    axioms.push(Axiom::Variants(x));
                    axioms.extend((0..data(&x.sort()).variants.len() as u32).map(|v| Axiom::Fields(x, v)));
                }
            }
            if n.op == Op::Not && matches!(inner.args[0].sort(), Sort::Seq(_)) {
                axioms.push(Axiom::Different(inner.args[0], inner.args[1]));
            }
        }
        let mut changed = false;
        for a in axioms {
            if self.used.insert(a.clone()) && a.statement().is_ok() {
                let level = a.subjects().into_iter().map(|t| self.depth_of(t)).max().unwrap_or(0);
                changed |= self.take(Step::Axiom(a), level);
            }
        }
        changed
    }

    /// Terms that are not negative because a fact limits `x`.
    fn limits(&self, x: Term) -> Vec<Term> {
        let limit = |f: Term| {
            let n = f.node();
            if n.op != Op::Nonneg {
                return None;
            }
            let (ms, k) = parts(n.args[0]);
            let (above, below) = (ms.contains(&(vec![x], -1)), ms.contains(&(vec![x], 1)) && k != 0);
            (ms.len() <= 2 && (above || below)).then_some(n.args[0])
        };
        self.live.iter().filter_map(|i| limit(self.facts[*i])).take(3).collect()
    }

    fn unfold(&mut self, depth: u32) -> bool {
        let (mut seen, mut terms) = (HashSet::new(), vec![]);
        self.live.iter().for_each(|i| closed_parts(self.facts[*i], &mut seen, &mut terms));
        let mut changed = false;
        for t in terms {
            let Op::Fn(id) = t.node().op else { continue };
            let level = self.level.get(&t).copied().unwrap_or(0);
            let recursive = is_recursive(id);
            // With known arguments this is just a computation.
            let known = !t.children().is_empty() && t.children().iter().all(|a| a.as_int().is_some()) && self.unfolded.len() < MAX_COMPUTED;
            if recursive && level >= depth && !known || function(id).body.is_none() || !self.unfolded.insert(t) {
                continue;
            }
            changed |= self.take(Step::Unfold(t), level + u32::from(recursive && !known));
        }
        changed
    }

    /// Uses equations between parts of terms.
    fn use_closure(&mut self) -> bool {
        let facts: Vec<Term> = self.live.iter().map(|i| self.facts[*i]).collect();
        let used = self.live.clone();
        let closure = Closure::new(&facts, []);
        if let Some(pair) = closure.absurd {
            self.take(Step::Equal(used, vec![pair]), 0);
            return true;
        }
        // What takes the place of a fact.
        let mut better = vec![];
        for (&i, &f) in self.live.clone().iter().zip(&facts) {
            if self.is_late() {
                return false;
            }
            let n = f.node();
            // An alternative that holds, maybe because all others do not, says it all.
            let certain = n.args.iter().find(|d| n.op == Op::Or && closure.find(**d) == boolean(true));
            if let Some(&d) = certain {
                better.push((i, f, (d, boolean(true))));
                continue;
            }
            // The simplest form of the parts, as the fact itself equals `true`.
            let g = if matches!(n.op, Op::Forall(..)) { f } else { rebuild(f, &mut |x| closure.find(x)) };
            if g == boolean(false) {
                self.inherit_level(f, g);
                if self.equal(&used, vec![(f, g)]) {
                    return true;
                }
            } else if n.op == Op::Or && g != f && (g.node().op != Op::Or || g.node().args.len() < n.args.len()) {
                better.push((i, f, (f, g)));
            }
        }
        if self.replace(&used, &better) {
            return true;
        }
        let mut pairs = vec![];
        for f in &facts {
            let n = f.node();
            if !matches!(n.op, Op::Nonneg | Op::Zero) {
                continue;
            }
            for x in parts(n.args[0]).0.into_iter().flat_map(|(m, _)| m) {
                let r = closure.find(x);
                let e = eq(x, r);
                if !self.known.contains(&e) && e != boolean(true) && !pairs.contains(&(x, r)) {
                    pairs.push((x, r));
                }
            }
        }
        self.closure = Some(Rc::new(closure));
        for (x, r) in &pairs {
            self.inherit_level(*x, *r);
        }
        !pairs.is_empty() && self.equal(&used, pairs)
    }

    /// Puts simpler facts in the place of others. One step for all of them is much faster,
    /// but might be too big for the kernel.
    fn replace(&mut self, used: &[usize], better: &[(usize, Term, (Term, Term))]) -> bool {
        if better.is_empty() {
            return false;
        }
        for (_, f, (a, b)) in better {
            self.inherit_level(*f, if *b == boolean(true) { *a } else { *b });
        }
        if self.equal(used, better.iter().map(|b| b.2).collect()) {
            self.live.retain(|p| better.iter().all(|b| b.0 != *p));
            return true;
        }
        better.len() > 1 && !self.broken && better.iter().filter(|b| self.replace(used, std::slice::from_ref(b))).count() > 0
    }

    /// Whether the kernel could follow. If not, the reasoning was too big for it, and the
    /// search goes on without.
    fn equal(&mut self, used: &[usize], pairs: Vec<(Term, Term)>) -> bool {
        if self.is_late() {
            return false;
        }
        let step = Step::Equal(used.to_vec(), pairs);
        let Ok(new) = apply_step(&self.facts, &step) else { return false };
        self.accept(step, new, 0);
        true
    }

    /// The linear facts as rows, with their places and what the columns stand for.
    /// Extra facts count as if they came next.
    fn rows(&self, extra: &[Term]) -> (Vec<Row>, Vec<usize>, Vec<Monomial>) {
        let mut columns: HashMap<Monomial, usize> = HashMap::new();
        let mut names = vec![];
        let facts = self.live.iter().map(|i| (*i, self.facts[*i]));
        let extra = extra.iter().enumerate().map(|(i, f)| (self.facts.len() + i, *f));
        let (mut rows, mut places) = (vec![], vec![]);
        for (place, f) in facts.chain(extra) {
            let n = f.node();
            if !matches!(n.op, Op::Nonneg | Op::Zero) {
                continue;
            }
            let (ms, constant) = parts(n.args[0]);
            let mut column = |m: Monomial| {
                *columns.entry(m).or_insert_with_key(|m| {
                    names.push(m.clone());
                    names.len() - 1
                })
            };
            let sum = ms.into_iter().map(|(m, c)| (column(m), c)).collect();
            rows.push(Row { sum, constant, equation: n.op == Op::Zero });
            places.push(place);
        }
        (rows, places, names)
    }

    /// Factors by which the linear facts and some extra ones contradict each other.
    pub fn conflict(&self, extra: &[Term]) -> Option<Vec<(usize, i128)>> {
        let (rows, places, names) = self.rows(extra);
        match solve(&rows, names.len()) {
            Answer::Contradiction(factors) => Some(factors.into_iter().map(|(r, f)| (places[r], f)).collect()),
            _ => None,
        }
    }
}

/// Reads a fact as the definition of something simple.
fn solved(fact: Term) -> Option<(Term, Term)> {
    let n = fact.node();
    match n.op {
        Op::Eq => {
            let is_name = |t: Term| matches!(t.node().op, Op::Var(_));
            let is_atom = |t: Term| matches!(t.node().op, Op::Var(_) | Op::Field(..) | Op::Get | Op::Fn(_));
            let (a, b) = (n.args[0], n.args[1]);
            let one_way = |a: Term, b: Term| (is_name(a) || is_atom(a) && !is_atom(b)) && !contains(b, a);
            // Of two names, the newer one goes.
            if one_way(b, a) { Some((b, a)) } else { one_way(a, b).then_some((a, b)) }
        }
        Op::Zero => {
            let p = n.args[0];
            let (ms, _) = parts(p);
            let mut names = ms.iter().filter(|(m, c)| m.len() == 1 && c.abs() == 1 && matches!(m[0].node().op, Op::Var(_)));
            names.rfind(|(m, _)| ms.iter().all(|(o, _)| *o == *m || o.iter().all(|t| !contains(*t, m[0])))).map(|(m, c)| {
                let rest = sub(p, mul(int(*c), m[0]));
                (m[0], mul(int(-c), rest))
            })
        }
        _ => None,
    }
}

fn contains(t: Term, x: Term) -> bool {
    t == x || t.children().into_iter().any(|c| contains(c, x))
}
