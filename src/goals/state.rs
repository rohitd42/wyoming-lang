//! What is known at one point of a path.

use crate::logic::*;
use crate::mir::Local;
use std::collections::{BTreeSet, HashMap};

/// The value of a local. For references, the value they lead to.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Val {
    pub now: Term,
    /// For mutable references: the value when the borrow ends.
    pub end: Option<Term>,
}
impl Val {
    pub fn plain(now: Term) -> Val {
        Val { now, end: None }
    }
}

/// One round of a loop, with what there was at its start.
#[derive(Clone)]
pub struct Round {
    pub head: usize,
    pub measure: Option<Term>,
    pub locals: Vec<Option<Val>>,
    pub io: Io,
}

/// All bytes that went in and out since the program started.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Io {
    pub input: Term,
    pub output: Term,
}
impl Io {
    pub fn unknown() -> Io {
        let [input, output] = ["input", "output"].map(|n| fresh(n, Sort::seq(Sort::Int)));
        Io { input, output }
    }
}

#[derive(Clone)]
pub struct State {
    pub locals: Vec<Option<Val>>,
    pub facts: Vec<Term>,
    pub ghosts: HashMap<u32, Term>,
    pub io: Io,
    /// References whose final value has been settled.
    pub finished: BTreeSet<Local>,
    /// The loops around.
    pub loops: Vec<Round>,
    /// Which enum the number of a variant came from.
    pub discriminants: HashMap<Local, Term>,
}

impl State {
    pub fn default_with(io: Io) -> State {
        State { locals: vec![], facts: vec![], ghosts: HashMap::new(), io, finished: BTreeSet::new(), loops: vec![], discriminants: HashMap::new() }
    }
    pub fn learn(&mut self, fact: Term) {
        if fact != boolean(true) && !self.facts.contains(&fact) {
            self.facts.push(fact);
        }
    }
}
