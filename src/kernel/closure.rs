//! Which terms are equal because of known equations. Trusted.

use crate::logic::*;
use std::collections::{HashMap, HashSet};

/// Giving up early only loses proofs, so the limits need no care.
const MAX_ROUNDS: usize = 40;
const MAX_TERMS: usize = 6000;

pub struct Closure {
    /// Leads to a simpler equal term, until one that stands for all of them.
    simpler: HashMap<Term, Term>,
    terms: Vec<Term>,
    seen: HashSet<Term>,
    /// Two terms that are equal here, though they cannot be.
    pub absurd: Option<(Term, Term)>,
}

impl Closure {
    pub fn new(facts: &[Term], others: impl IntoIterator<Item = Term>) -> Closure {
        let mut c = Closure { simpler: HashMap::new(), terms: vec![], seen: HashSet::new(), absurd: None };
        for f in facts {
            for (a, b) in equations(*f) {
                c.add(a);
                c.add(b);
                c.join(a, b);
            }
        }
        others.into_iter().for_each(|t| c.add(t));
        for _ in 0..MAX_ROUNDS {
            let mut changed = false;
            let mut i = 0;
            while i < c.terms.len() && c.terms.len() < MAX_TERMS {
                let t = c.terms[i];
                let r = c.with_simpler_parts(t);
                c.add(r);
                changed |= c.join(t, r);
                i += 1;
            }
            if !changed {
                break;
            }
        }
        c
    }

    fn add(&mut self, t: Term) {
        // Bound variables have no value to compare.
        if self.seen.contains(&t) || !is_closed(t) {
            return;
        }
        self.seen.insert(t);
        if !matches!(t.node().op, Op::Forall(..)) {
            t.children().into_iter().for_each(|c| self.add(c));
        }
        self.terms.push(t);
    }

    pub fn find(&self, t: Term) -> Term {
        let mut t = t;
        while let Some(&s) = self.simpler.get(&t) {
            t = s;
        }
        t
    }

    fn join(&mut self, a: Term, b: Term) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return false;
        }
        let (from, to) = if rank(a) < rank(b) { (b, a) } else { (a, b) };
        self.simpler.insert(from, to);
        if eq(a, b) == boolean(false) {
            self.absurd = Some((a, b));
        }
        // Equal values of the same variant have equal fields.
        let (m, n) = (a.node(), b.node());
        if m.op == n.op && matches!(m.op, Op::Ctor(_) | Op::Unit) {
            for (x, y) in m.args.iter().zip(&n.args) {
                self.join(*x, *y);
            }
        }
        true
    }

    fn with_simpler_parts(&self, t: Term) -> Term {
        if matches!(t.node().op, Op::Forall(..)) { t } else { rebuild(t, &mut |x| self.find(x)) }
    }

    pub fn equal(&mut self, a: Term, b: Term) -> bool {
        self.find(a) == self.find(b)
    }

    /// All terms looked at, including simplified ones.
    pub fn terms(&self) -> &[Term] {
        &self.terms
    }
}

/// Which of two equal terms to keep: known values first, then small terms.
fn rank(t: Term) -> (u8, usize, Term) {
    let n = t.node();
    let kind = match n.op {
        Op::True | Op::False | Op::Empty => 0,
        _ if t.as_int().is_some() => 0,
        Op::Ctor(_) | Op::Unit => 1,
        _ => 2,
    };
    (kind, size(t, 200), t)
}

fn size(t: Term, most: usize) -> usize {
    let mut n = 1;
    for c in t.children() {
        if n >= most {
            break;
        }
        n += size(c, most - n);
    }
    n
}

/// A fact as equations, from left to right. One between integers can be solved for several of its atoms.
pub fn equations(fact: Term) -> Vec<(Term, Term)> {
    let n = fact.node();
    match n.op {
        Op::Eq => vec![(n.args[0], n.args[1]), (n.args[1], n.args[0])],
        Op::Zero => {
            let (ms, _) = parts(n.args[0]);
            let alone = ms.iter().filter(|(m, c)| m.len() == 1 && c.abs() == 1);
            // From c*x + rest = 0 follows x = -c * rest, as c is 1 or -1.
            alone.map(|(m, c)| (m[0], add_scaled(int(0), sub(n.args[0], mul(int(*c), m[0])), -c))).collect()
        }
        Op::Not => vec![(n.args[0], boolean(false))],
        _ => vec![(fact, boolean(true))],
    }
}
