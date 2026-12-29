//! Which values to try for the variable of a `forall`.

use super::state::{State, closed_parts};
use crate::kernel::Step;
use crate::logic::*;
use std::collections::HashSet;

const MAX_INSTANCES: usize = 80;

impl State {
    /// Looks for places where a part of the body, such as `s[i]`, would become a term
    /// that is already there.
    pub fn instantiate(&mut self, depth: u32) -> bool {
        let (mut seen, mut terms) = (HashSet::new(), vec![]);
        self.live.iter().for_each(|i| closed_parts(self.facts[*i], &mut seen, &mut terms));
        let mut changed = false;
        for place in self.live.clone() {
            let f = self.facts[place];
            let n = f.node();
            let Op::Forall(_, sort) = &n.op else { continue };
            let mut patterns = vec![];
            patterns_in(n.args[0], 0, &mut patterns);
            let mut values: Vec<(Term, u32)> = vec![];
            for p in &patterns {
                for &t in &terms {
                    let level = self.level.get(&t).copied().unwrap_or(0);
                    if level <= depth && let Some(v) = matching(*p, t).filter(|v| v.sort() == *sort) {
                        values.push((v, level + 1));
                    }
                }
            }
            if patterns.is_empty() {
                let names = terms.iter().filter(|t| matches!(t.node().op, Op::Var(_)) && t.sort() == *sort);
                values.extend(names.map(|t| (*t, 1)));
            }
            for (v, level) in values {
                if self.instances.len() < MAX_INSTANCES && self.instances.insert((f, v)) {
                    changed |= self.take(Step::Instance(place, v), level);
                }
            }
        }
        changed
    }
}

/// Reads from sequences and calls that mention the variable, with its number there.
fn patterns_in(t: Term, depth: u32, out: &mut Vec<(Term, u32)>) {
    let n = t.node();
    let is_it = |x: &Term| x.node().op == Op::Bound(depth);
    let direct = match n.op {
        Op::Get => n.args[1].children().iter().chain([&n.args[1]]).any(is_it),
        Op::Fn(_) => n.args.iter().any(|a| a.children().iter().chain([a]).any(is_it)),
        _ => false,
    };
    if direct {
        out.push((t, depth));
    }
    let inner = depth + u32::from(matches!(n.op, Op::Forall(..)));
    t.children().into_iter().for_each(|c| patterns_in(c, inner, out));
}

/// The value that makes one argument of the pattern equal to that of the term.
fn matching((pattern, depth): (Term, u32), t: Term) -> Option<Term> {
    let (p, n) = (pattern.node(), t.node());
    if p.op != n.op || p.sort != n.sort {
        return None;
    }
    // A sequence that is known has to be the same one, or one made from it.
    if p.op == Op::Get && !has_bound(p.args[0]) && !related(p.args[0], n.args[0]) {
        return None;
    }
    p.args.iter().zip(&n.args).find_map(|(a, b)| {
        if a.node().op == Op::Bound(depth) {
            return Some(*b);
        }
        if a.sort() != Sort::Int {
            return None;
        }
        let (ms, _) = parts(*a);
        let (m, c) = ms.iter().find(|(m, c)| c.abs() == 1 && m.len() == 1 && m[0].node().op == Op::Bound(depth))?;
        let rest = sub(*a, mul(int(*c), m[0]));
        (!has_bound(rest)).then(|| mul(int(*c), sub(*b, rest)))
    })
}

fn related(s: Term, t: Term) -> bool {
    let parts = |t: Term| match t.node().op {
        Op::Update | Op::Take | Op::Drop => vec![t.node().args[0]],
        Op::Append => t.node().args.clone(),
        _ => vec![],
    };
    s == t || parts(s).into_iter().any(|p| related(p, t)) || parts(t).into_iter().any(|p| related(s, p))
}
