//! Looks for proofs. Not trusted: the kernel checks whatever comes out.
//!
//! The search keeps the same list of facts as the kernel, by asking the kernel what
//! each step adds. It simplifies, adds what the operators mean, looks for
//! contradictions between equations and inequalities, and only then tries cases.

pub mod arith;
mod instances;
mod split;
mod state;
#[cfg(test)]
mod tests;

use crate::kernel::{End, Goal, Proof, Step, Theorem, check, check_from};
use crate::logic::*;
use split::Next;
use state::State;
use std::collections::HashSet;
use std::time::Duration;

/// How often recursive definitions are unfolded, one attempt after the other. Often
/// the lemmas are enough, and unfolding would only get in the way.
const DEPTHS: [u32; 5] = [0, 1, 2, 3, 5];
const MAX_NESTING: u32 = 40;
/// How far from the claim to look for facts, before all of them are used.
const NEAR: [usize; 2] = [1, 2];

pub struct Failure {
    /// What was known where the search got stuck.
    pub facts: Vec<Term>,
    pub out_of_time: bool,
}

/// About how long one bit of work takes, in nanoseconds.
const PACE: u64 = 64;

/// The time that the work of this thread takes on a usual computer. Going by this, it does
/// not depend on the computer, or on what else it does, whether a proof is found in time.
fn clock() -> Duration {
    Duration::from_nanos(work() * PACE)
}

pub struct Search {
    /// How deep to unfold recursive functions.
    depth: u32,
    /// By `clock`.
    deadline: Duration,
    stuck: Option<Vec<Term>>,
}

/// Finds a proof and has it checked.
pub fn prove(goal: &Goal, limit: Duration) -> Result<Theorem, Failure> {
    let before = mark();
    // A proof the kernel rejects is a mistake in this module, and no proof.
    let result = find(goal, limit).map(|p| check(goal, &p).unwrap_or_else(|e| panic!("the kernel rejected a proof of {}: {e}", goal.claim)));
    forget_since(before);
    result
}

pub fn find(goal: &Goal, limit: Duration) -> Result<Proof, Failure> {
    let start = clock();
    let all: Vec<Term> = goal.facts.iter().copied().chain([not(goal.claim)]).collect();
    // Long functions know a lot that has nothing to do with most of what they have to show.
    let near = NEAR.into_iter().map(|rounds| relevant(&all, rounds)).filter(|near| near.len() * 4 <= all.len() * 3);
    let whole = DEPTHS.into_iter().map(|depth| (depth, (0..all.len()).collect()));
    let mut ways: Vec<(u32, Vec<usize>)> = near.map(|near| (1, near)).chain(whole).collect();
    let mut stuck = None;
    let before = mark();
    // Each way gets short tries first, as one of them is often quick where others get lost.
    // The rest of the time is for those that were not at their end.
    for part in [10, 1] {
        let mut later = vec![];
        for (tried, (depth, live)) in ways.iter().enumerate() {
            let left = (start + limit).saturating_sub(clock());
            let time = if part > 1 { left.min(limit / part) } else { left / (ways.len() - tried) as u32 };
            let mut search = Search { depth: *depth, deadline: clock() + time, stuck: None };
            let is_whole = live.len() == all.len();
            if let Some(proof) = search.refute(State::with_live(all.clone(), live.clone(), search.deadline), 0) {
                return Ok(proof);
            }
            forget_since(before);
            if clock() >= search.deadline {
                later.push((*depth, live.clone()));
            }
            if is_whole {
                stuck = search.stuck.or(stuck);
            }
        }
        ways = later;
    }
    Err(Failure { facts: stuck.unwrap_or_default(), out_of_time: clock() >= start + limit })
}

/// The places of the last fact and of those connected to it: they have a name in common
/// with it, or with one that is connected in fewer rounds.
fn relevant(facts: &[Term], rounds: usize) -> Vec<usize> {
    fn names(t: Term, seen: &mut HashSet<Term>, out: &mut HashSet<Term>) {
        if seen.insert(t) {
            if let Op::Var(_) = t.node().op {
                out.insert(t);
            }
            t.children().into_iter().for_each(|c| names(c, seen, out));
        }
    }
    let of: Vec<HashSet<Term>> = facts
        .iter()
        .map(|f| {
            let mut out = HashSet::new();
            names(*f, &mut HashSet::new(), &mut out);
            out
        })
        .collect();
    let mut near = of.last().cloned().unwrap_or_default();
    for _ in 1..rounds {
        let more: Vec<&HashSet<Term>> = of.iter().filter(|n| !n.is_disjoint(&near)).collect();
        near = more.into_iter().flatten().copied().collect();
    }
    (0..facts.len()).filter(|i| *i + 1 == facts.len() || !of[*i].is_disjoint(&near)).collect()
}

impl Search {
    fn refute(&mut self, mut s: State, nesting: u32) -> Option<Proof> {
        // First halves of case distinctions, whose second half is the rest of the search.
        let mut cases: Vec<(Vec<Step>, Term, Proof)> = vec![];
        loop {
            if clock() >= self.deadline || nesting > MAX_NESTING {
                return None;
            }
            let done = s.settle(self.depth);
            if s.broken {
                return None;
            }
            if done {
                return Some(join(cases, Proof { steps: s.steps, end: End::Contradiction }));
            }
            let (c, yes) = match s.next_case() {
                Next::Refuted(c, proof) => (c, proof),
                Next::Try(c) => {
                    let proof = self.refute(s.with(c), nesting + 1)?;
                    if let Some(proof) = without_assumption(&s.facts, &proof) {
                        let steps = [std::mem::take(&mut s.steps), proof.steps].concat();
                        return Some(join(cases, Proof { steps, end: proof.end }));
                    }
                    (c, proof)
                }
                Next::Changed => continue,
                Next::Stuck => {
                    self.stuck.get_or_insert_with(|| s.literals());
                    return None;
                }
            };
            cases.push((std::mem::take(&mut s.steps), c, yes));
            s.assume(not(c));
        }
    }
}

/// Puts case distinctions around the proof of the last case.
fn join(cases: Vec<(Vec<Step>, Term, Proof)>, last: Proof) -> Proof {
    cases.into_iter().rev().fold(last, |no, (steps, c, yes)| Proof { steps, end: End::Cases(c, Box::new(yes), Box::new(no)) })
}

/// The proof of one case, if it works as well without what was assumed for it. Then
/// there is no need for the other case.
fn without_assumption(facts: &[Term], proof: &Proof) -> Option<Proof> {
    // Something trivial takes the place of the assumption.
    let trivial = Step::Equal(vec![], vec![(int(0), int(0))]);
    let steps = [vec![trivial], proof.steps.clone()].concat();
    let proof = Proof { steps, end: proof.end.clone() };
    check_from(facts, &proof).is_ok().then_some(proof)
}
