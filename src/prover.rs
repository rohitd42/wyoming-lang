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
use std::time::Duration;

/// How often recursive definitions are unfolded, one attempt after the other. Often
/// the lemmas are enough, and unfolding would only get in the way.
const DEPTHS: [u32; 5] = [0, 1, 2, 3, 5];
const MAX_NESTING: u32 = 40;

pub struct Failure {
    /// What was known where the search got stuck.
    pub facts: Vec<Term>,
    pub out_of_time: bool,
}

/// The time this thread has been running. Unlike the time of day, this does not depend on
/// what else the computer does, and so neither does whether a proof is found in time.
fn clock() -> Duration {
    let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: `t` is valid for writing, and this clock exists on every Linux.
    let failed = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut t) };
    assert_eq!(failed, 0, "there is no clock");
    Duration::new(t.tv_sec as u64, t.tv_nsec as u32)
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
    // A proof the kernel rejects is a mistake in this module, and no proof.
    find(goal, limit).map(|p| check(goal, &p).unwrap_or_else(|e| panic!("the kernel rejected a proof of {}: {e}", goal.claim)))
}

pub fn find(goal: &Goal, limit: Duration) -> Result<Proof, Failure> {
    let start = clock();
    let mut stuck = None;
    for (i, depth) in DEPTHS.into_iter().enumerate() {
        // Earlier attempts leave time for later ones.
        let deadline = start + limit * (i as u32 + 1) / DEPTHS.len() as u32;
        let mut search = Search { depth, deadline, stuck: None };
        let facts = goal.facts.iter().copied().chain([not(goal.claim)]).collect();
        if let Some(proof) = search.refute(State::new(facts), 0) {
            return Ok(proof);
        }
        stuck = search.stuck.or(stuck);
    }
    Err(Failure { facts: stuck.unwrap_or_default(), out_of_time: clock() >= start + limit })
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
