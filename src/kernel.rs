//! The proof checker. Trusted, together with `logic`.
//!
//! A proof shows that a list of facts is contradictory. It is a list of steps, each
//! adding facts that follow from earlier ones, which ends in `false` or in a case
//! distinction. Finding proofs is up to `prover`, which nobody has to trust.

pub mod axiom;
pub mod closure;
#[cfg(test)]
mod tests;

use crate::logic::*;
pub use axiom::Axiom;
use closure::Closure;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub enum Step {
    /// The parts of a conjunction.
    Split(usize),
    /// A fact in which other facts are replaced by true, and their opposites by false.
    Reduce(usize),
    /// A sum of inequalities with positive factors and equations with any.
    Linear(Vec<(usize, i128)>),
    /// A fact with one term replaced by another. The second fact says they are equal.
    Replace { fact: usize, by: usize, what: Term },
    /// Equations that follow from the facts at these places by replacing equals. Where
    /// the left side is a fact, the right side is one too, and is added instead.
    Equal(Vec<usize>, Vec<(Term, Term)>),
    /// A `forall` for one value.
    Instance(usize, Term),
    /// A new variable for which a `forall` that does not hold fails.
    Witness(usize, Term),
    /// The definition of a function for some arguments.
    Unfold(Term),
    Axiom(Axiom),
}

#[derive(Clone, Debug)]
pub struct Proof {
    pub steps: Vec<Step>,
    pub end: End,
}

#[derive(Clone, Debug)]
pub enum End {
    /// `false` is among the facts.
    Contradiction,
    /// The first proof may use the formula and the second one its opposite.
    Cases(Term, Box<Proof>, Box<Proof>),
}

/// Something to be proven: that the facts imply the claim.
#[derive(Clone, Debug)]
pub struct Goal {
    pub facts: Vec<Term>,
    pub claim: Term,
}

/// A goal with an accepted proof. Only this module can make one.
#[derive(Debug)]
pub struct Theorem(Goal);

impl Theorem {
    pub fn goal(&self) -> &Goal {
        &self.0
    }
}

type Res<T> = Result<T, String>;

pub fn check(goal: &Goal, proof: &Proof) -> Res<Theorem> {
    let mut facts = goal.facts.clone();
    facts.push(not(goal.claim));
    if !facts.iter().all(|f| f.sort() == Sort::Bool && is_closed(*f)) {
        return Err("a fact is not a closed formula".into());
    }
    refute(&mut facts, proof)?;
    Ok(Theorem(goal.clone()))
}

/// Whether a proof shows that these facts contradict each other. For the search, which
/// has no need of a theorem.
pub fn check_from(facts: &[Term], proof: &Proof) -> Res<()> {
    refute(&mut facts.to_vec(), proof)
}

fn refute(facts: &mut Vec<Term>, proof: &Proof) -> Res<()> {
    let before = facts.len();
    for step in &proof.steps {
        let new = apply_step(facts, step)?;
        facts.extend(new);
    }
    match &proof.end {
        End::Contradiction if facts.contains(&boolean(false)) => {}
        End::Contradiction => return Err("the proof ends without a contradiction".into()),
        End::Cases(c, yes, no) => {
            if c.sort() != Sort::Bool || !is_closed(*c) {
                return Err("cases of something that is not a closed formula".into());
            }
            for (fact, proof) in [(*c, yes), (not(*c), no)] {
                facts.push(fact);
                refute(facts, proof)?;
                facts.pop();
            }
        }
    }
    facts.truncate(before);
    Ok(())
}

pub fn apply_step(facts: &[Term], step: &Step) -> Res<Vec<Term>> {
    let fact = |i: usize| facts.get(i).copied().ok_or("no such fact");
    let closed = |t: Term| if is_closed(t) { Ok(t) } else { Err(format!("{t} is not closed")) };
    Ok(match step {
        Step::Split(i) => {
            let n = fact(*i)?.node();
            if n.op != Op::And {
                return Err("splitting something that is not a conjunction".into());
            }
            n.args.clone()
        }
        Step::Reduce(i) => vec![reduce(fact(*i)?, &facts.iter().copied().filter(|f| *f != facts[*i]).collect())],
        Step::Linear(used) => {
            let mut sum = int(0);
            for (i, factor) in used {
                let n = fact(*i)?.node();
                match n.op {
                    Op::Nonneg if *factor > 0 => {}
                    Op::Zero => {}
                    _ => return Err(format!("{} used with factor {factor}", fact(*i)?)),
                }
                sum = add_scaled(sum, n.args[0], *factor);
            }
            vec![nonneg(sum)]
        }
        Step::Replace { fact: i, by, what } => {
            let (_, with) = closure::equations(fact(*by)?).into_iter().find(|(a, _)| a == what).ok_or("not an equation for this term")?;
            vec![replace(fact(*i)?, &mut |t, _| (t == *what).then_some(with))]
        }
        Step::Equal(used, pairs) => {
            let used = used.iter().map(|i| fact(*i)).collect::<std::result::Result<Vec<_>, _>>()?;
            let mut c = Closure::new(&used, pairs.iter().flat_map(|(a, b)| [*a, *b]));
            for (a, b) in pairs {
                if a.sort() != b.sort() || !is_closed(*a) || !is_closed(*b) || !c.equal(*a, *b) {
                    return Err(format!("{a} and {b} are not known to be equal"));
                }
            }
            pairs.iter().map(|(a, b)| if facts.contains(a) { *b } else { eq(*a, *b) }).collect()
        }
        Step::Instance(i, value) => {
            let f = fact(*i)?;
            match &f.node().op {
                Op::Forall(_, sort) if *sort == value.sort() && !has_bound(*value) => vec![instantiate(f, *value)],
                _ => return Err(format!("{value} for {f}")),
            }
        }
        Step::Witness(i, x) => {
            let f = not(fact(*i)?);
            let n = x.node();
            match (&f.node().op, &n.op) {
                (Op::Forall(_, sort), Op::Var(_)) if *sort == n.sort => {}
                _ => return Err(format!("witness {x} for {f}")),
            }
            if facts.iter().any(|f| occurs(*x, *f)) {
                return Err(format!("the witness {x} is not new"));
            }
            vec![not(instantiate(f, *x))]
        }
        Step::Unfold(t) => {
            let n = closed(*t)?.node();
            let Op::Fn(id) = n.op else { return Err(format!("{t} is not a function call")) };
            let f = function(id);
            let body = f.body.ok_or_else(|| format!("{} has no definition yet", f.name))?;
            vec![eq(*t, substitute(body, &f.params.into_iter().zip(n.args.iter().copied()).collect()))]
        }
        Step::Axiom(a) => vec![closed(a.statement()?)?],
    })
}

/// Replaces what is known to be true or false. Never looks inside quantifiers, where
/// a bound variable could be mistaken for another.
pub fn reduce(t: Term, known: &HashSet<Term>) -> Term {
    replace(t, &mut |x, depth| {
        if depth > 0 {
            return Some(x);
        }
        if x.sort() != Sort::Bool {
            return None;
        }
        if known.contains(&x) {
            return Some(boolean(true));
        }
        known.contains(&not(x)).then(|| boolean(false))
    })
}

fn occurs(x: Term, t: Term) -> bool {
    let mut found = false;
    replace(t, &mut |t, _| {
        found |= t == x;
        None
    });
    found
}

fn calls(id: u32, t: Term) -> bool {
    t.node().op == Op::Fn(id) || t.children().into_iter().any(|c| calls(id, c))
}

/// What must hold for a recursive definition to make sense: at each call of the
/// function itself the measure is smaller, and it is never below zero there. Calls only
/// count under the conditions of the `if`, `&&` and `||` around them.
pub fn termination_goals(id: u32, body: Term, measure: Term) -> Vec<Goal> {
    fn visit(id: u32, t: Term, facts: &mut Vec<Term>, measure: Term, params: &[Term], out: &mut Vec<Goal>) {
        let n = t.node();
        if let Op::Forall(_, sort) = &n.op {
            // For any value, by a name that is not used yet. The same one each time, as
            // the proofs mention it.
            let mut names = (0..).map(|k| var(&format!("any'{k}"), sort.clone()));
            let any = names.find(|x| !facts.iter().chain([&t, &measure]).any(|f| occurs(*x, *f))).unwrap();
            return visit(id, instantiate(t, any), facts, measure, params, out);
        }
        if let Op::Fn(f) = n.op
            && f == id
        {
            let map: HashMap<Term, Term> = params.iter().copied().zip(n.args.iter().copied()).collect();
            let smaller = and(le(int(0), measure), lt(substitute(measure, &map), measure));
            out.push(Goal { facts: facts.clone(), claim: smaller });
        }
        if n.op == Op::Ite {
            visit(id, n.args[0], facts, measure, params, out);
            for (c, branch) in [(n.args[0], n.args[1]), (not(n.args[0]), n.args[2])] {
                facts.push(c);
                visit(id, branch, facts, measure, params, out);
                facts.pop();
            }
            return;
        }
        for c in t.children() {
            // A part of `a && b` only matters if the others hold, and one of `a || b`
            // if they do not. Others with calls of their own could rely on each other
            // in a circle, so they do not count.
            let before = facts.len();
            if matches!(n.op, Op::And | Op::Or) {
                let others = n.args.iter().filter(|x| **x != c && !calls(id, **x));
                facts.extend(others.map(|x| if n.op == Op::And { *x } else { not(*x) }));
            }
            visit(id, c, facts, measure, params, out);
            facts.truncate(before);
        }
    }
    let mut out = vec![];
    visit(id, body, &mut vec![], measure, &function(id).params, &mut out);
    out
}

/// Gives a function its definition, if the proofs show that it makes sense.
pub fn define(id: u32, body: Term, measure: Term, proofs: &[Proof]) -> Res<()> {
    let f = function(id);
    if f.body.is_some() {
        return Err(format!("{} is already defined", f.name));
    }
    if body.sort() != f.sort || measure.sort() != Sort::Int || !is_closed(body) {
        return Err(format!("the definition of {} has the wrong type", f.name));
    }
    for t in [body, measure] {
        let mut wrong = None;
        replace(t, &mut |x, _| {
            match x.node().op {
                Op::Var(_) if !f.params.contains(&x) => wrong = Some(format!("{x} is not a parameter")),
                Op::Fn(g) if g != id && function(g).body.is_none() => wrong = Some(format!("{} is not defined yet", function(g).name)),
                _ => {}
            }
            None
        });
        if let Some(w) = wrong {
            return Err(format!("in the definition of {}: {w}", f.name));
        }
    }
    let goals = termination_goals(id, body, measure);
    if goals.len() != proofs.len() {
        return Err(format!("{} needs {} proofs that it ends", f.name, goals.len()));
    }
    for (g, p) in goals.iter().zip(proofs) {
        check(g, p)?;
    }
    set_body(id, body);
    Ok(())
}
