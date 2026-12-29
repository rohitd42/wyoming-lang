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

use crate::kernel::{End, Goal, Proof, Step, Theorem, check};
use crate::logic::*;
use split::Next;
use state::State;
use std::time::{Duration, Instant};

/// How often definitions are unfolded, one attempt after the other.
const DEPTHS: [u32; 4] = [0, 1, 2, 4];
const MAX_NESTING: u32 = 40;

pub struct Failure {
    /// What was known where the search got stuck.
    pub facts: Vec<Term>,
    pub out_of_time: bool,
}

pub struct Search {
    /// How deep to unfold recursive functions.
    depth: u32,
    deadline: Instant,
    stuck: Option<Vec<Term>>,
}

/// Finds a proof and has it checked.
pub fn prove(goal: &Goal, limit: Duration) -> Result<Theorem, Failure> {
    let start = Instant::now();
    let mut stuck = None;
    for (i, depth) in DEPTHS.into_iter().enumerate() {
        // Earlier attempts leave time for later ones.
        let deadline = start + limit * (i as u32 + 1) / DEPTHS.len() as u32;
        let mut search = Search { depth, deadline, stuck: None };
        let facts = goal.facts.iter().copied().chain([not(goal.claim)]).collect();
        if let Some(proof) = search.refute(State::new(facts), 0) {
            // A proof the kernel rejects is a mistake in this module, and no proof.
            return check(goal, &proof).map_err(|e| panic!("the kernel rejected a proof of {}: {e}", goal.claim));
        }
        stuck = search.stuck.or(stuck);
    }
    Err(Failure { facts: stuck.unwrap_or_default(), out_of_time: Instant::now() >= start + limit })
}

impl Search {
    fn refute(&mut self, mut s: State, nesting: u32) -> Option<Proof> {
        // First halves of case distinctions, whose second half is the rest of the search.
        let mut cases: Vec<(Vec<Step>, Term, Proof)> = vec![];
        loop {
            if Instant::now() >= self.deadline || nesting > MAX_NESTING {
                return None;
            }
            if s.settle(self.depth) {
                let mut proof = Proof { steps: s.steps, end: End::Contradiction };
                for (steps, c, yes) in cases.into_iter().rev() {
                    proof = Proof { steps, end: End::Cases(c, Box::new(yes), Box::new(proof)) };
                }
                return Some(proof);
            }
            let (c, yes) = match s.next_case() {
                Next::Refuted(c, proof) => (c, proof),
                Next::Try(c) => {
                    let proof = self.refute(s.with(c), nesting + 1)?;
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
