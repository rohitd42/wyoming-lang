//! Definitions, lemmas and proof blocks.

use super::*;
use crate::kernel::{Goal, Proof, define, termination_goals};
use crate::syntax::{self, Kind, ProofStmt};
use std::collections::BTreeSet;

/// Something that has to be proven.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub function: String,
    pub line: u32,
    pub what: String,
    pub goal: Goal,
}

pub struct Lemma {
    pub name: String,
    params: Vec<(Term, Option<Ty>)>,
    requires: Vec<Term>,
    ensures: Vec<Term>,
    measure: Option<Term>,
}

/// A place in a proof: what is known, and where new obligations go.
pub struct Known<'a> {
    pub function: &'a str,
    pub facts: Vec<Term>,
    pub out: &'a mut Vec<Obligation>,
}

impl Known<'_> {
    /// Has to be proven here, and may be used from then on.
    pub fn show(&mut self, line: u32, what: impl Into<String>, claim: Term) {
        if claim == boolean(true) {
            return;
        }
        let goal = Goal { facts: self.facts.clone(), claim };
        self.out.push(Obligation { function: self.function.into(), line, what: what.into(), goal });
        self.learn(claim);
    }
    pub fn learn(&mut self, fact: Term) {
        if fact != boolean(true) && !self.facts.contains(&fact) {
            self.facts.push(fact);
        }
    }
}

impl Specs<'_> {
    /// Defines all spec functions, in the order of the file. `prove` finds the proofs that
    /// recursive ones end.
    pub fn define_all(&mut self, prove: &mut dyn FnMut(&Goal) -> Option<Proof>) -> Res<()> {
        for f in &self.module.specs {
            let line = f.line;
            let mut env = Env::new();
            let mut params = vec![];
            for p in &f.params {
                let x = var(&p.name, self.named_sort(line, &p.ty)?.0);
                if env.insert(p.name.clone(), Named::plain(x)).is_some() {
                    return err(line, format!("there are two parameters '{}'", p.name));
                }
                params.push(x);
            }
            let sort = self.named_sort(line, &f.ret)?.0;
            let id = declare_function(&f.name, params, sort.clone());
            self.functions.insert(f.name.clone(), id);
            let body = self.term(&f.body, &env, Some(&sort))?;
            if body.sort() != sort {
                return err(line, format!("'{}' should give {}, not {}", f.name, expr::show(&sort), expr::show(&body.sort())));
            }
            let measure = f.decreases.as_ref().map_or(Ok(int(0)), |m| self.number(m, &env))?;
            let proofs: Option<Vec<Proof>> = termination_goals(id, body, measure).iter().map(&mut *prove).collect();
            let Some(proofs) = proofs else {
                return err(line, format!("cannot show that '{}' ends: when it calls itself, what it 'decreases' has to get smaller, starting from 0 or more", f.name));
            };
            define(id, body, measure, &proofs).map_err(|text| syntax::Error { line, text })?;
        }
        self.define_valid(prove)
    }

    /// Defines what is true of all values of a type that contains itself, at any depth.
    /// Where types contain each other, one function stands for all of them. That takes one
    /// that is on every way around; without it, less is known.
    fn define_valid(&mut self, prove: &mut dyn FnMut(&Goal) -> Option<Proof>) -> Res<()> {
        let p = &self.module.program;
        let mut done = BTreeSet::new();
        for id in 0..p.adts.len() as u32 {
            let circle: Vec<u32> = p.parts(id).into_iter().filter(|j| p.parts(*j).contains(&id)).collect();
            if circle.is_empty() || !done.insert(circle.clone()) {
                continue;
            }
            let Some(&head) = circle.iter().find(|h| circle.iter().all(|j| j == *h || !p.parts_without(*j, **h).contains(j))) else { continue };
            let x = var("self", self.sort(&Ty::Adt(head)));
            let f = declare_function("valid", vec![x], Sort::Bool);
            self.valid.insert(head, f);
            let (body, measure) = (all(self.fields(x, head, 0)), height(x));
            let proofs: Option<Vec<Proof>> = termination_goals(f, body, measure).iter().map(&mut *prove).collect();
            let known = proofs.ok_or("cannot show that it has a finite height".into()).and_then(|ps| define(f, body, measure, &ps));
            known.map_err(|text| syntax::Error { line: 0, text: format!("internal error about '{}': {text}", p.adts[head as usize].name) })?;
        }
        Ok(())
    }

    /// Declares the lemmas and collects what has to be shown for them.
    pub fn lemmas(&mut self, out: &mut Vec<Obligation>) -> Res<()> {
        for l in &self.module.lemmas {
            let mut env = Env::new();
            let mut params = vec![];
            for p in &l.params {
                let (sort, range) = self.named_sort(l.line, &p.ty)?;
                let x = fresh(&p.name, sort);
                env.insert(p.name.clone(), Named::plain(x));
                params.push((x, range));
            }
            let formulas = |all: &[Expr]| all.iter().map(|e| self.formula(e, &env)).collect::<Res<Vec<_>>>();
            let lemma = Rc::new(Lemma {
                name: l.name.clone(),
                requires: formulas(&l.contract.requires)?,
                ensures: formulas(&l.contract.ensures)?,
                measure: l.contract.decreases.as_ref().map(|m| self.number(m, &env)).transpose()?,
                params,
            });
            let ranges = lemma.params.iter().flat_map(|(x, ty)| ty.iter().flat_map(|ty| self.typed(*x, ty)));
            let facts = ranges.chain(lemma.requires.iter().copied()).collect();
            let mut known = Known { function: &l.name, facts, out };
            self.proof(&l.body, &mut env, &mut known, Some(&lemma))?;
            for (e, t) in l.contract.ensures.iter().zip(&lemma.ensures) {
                known.show(e.line, "what the lemma ensures", *t);
            }
            self.lemmas.insert(l.name.clone(), lemma);
        }
        Ok(())
    }

    /// Goes through a proof block. `own` is the lemma it belongs to, if any.
    pub fn proof(&self, stmts: &[ProofStmt], env: &mut Env, known: &mut Known, own: Option<&Rc<Lemma>>) -> Res<()> {
        for s in stmts {
            match s {
                ProofStmt::Assert(e) => {
                    let claim = self.formula(e, env)?;
                    known.show(e.line, "this assertion", claim);
                }
                ProofStmt::AssertBy(e, by) => {
                    let claim = self.formula(e, env)?;
                    let before = known.facts.len();
                    let mut env = env.clone();
                    let mut body = e;
                    while let Kind::Forall(name, ty, inner) = &body.kind {
                        let (sort, range) = self.named_sort(e.line, ty)?;
                        let x = fresh(name, sort);
                        env.insert(name.clone(), Named::plain(x));
                        in_range_of(x, &range).into_iter().for_each(|f| known.learn(f));
                        body = inner;
                    }
                    self.proof(by, &mut env, known, own)?;
                    let instance = self.formula(body, &env)?;
                    known.show(e.line, "this assertion", instance);
                    known.facts.truncate(before);
                    known.learn(claim);
                }
                ProofStmt::Let(_, name, e) => {
                    let t = self.term(e, env, None)?;
                    env.insert(name.clone(), Named::plain(t));
                }
                ProofStmt::Lemma(line, name, args) => self.use_lemma(*line, name, args, env, known, own)?,
                ProofStmt::If(c, yes, no) => {
                    let c = self.formula(c, env)?;
                    let before = known.facts.len();
                    let mut learned = vec![];
                    for (c, branch) in [(c, yes), (not(c), no)] {
                        known.facts.push(c);
                        self.proof(branch, &mut env.clone(), known, own)?;
                        learned.extend(known.facts.drain(before..).skip(1).map(|f| implies(c, f)));
                    }
                    learned.into_iter().for_each(|f| known.learn(f));
                }
            }
        }
        Ok(())
    }

    fn use_lemma(&self, line: u32, name: &str, args: &[Expr], env: &Env, known: &mut Known, own: Option<&Rc<Lemma>>) -> Res<()> {
        let itself = own.filter(|l| l.name == name);
        let Some(l) = itself.or(self.lemmas.get(name)) else { return err(line, format!("unknown lemma '{name}' (it has to come first)")) };
        if l.params.len() != args.len() {
            return err(line, format!("'{name}' takes {} arguments", l.params.len()));
        }
        let mut map = HashMap::new();
        for ((x, ty), a) in l.params.iter().zip(args) {
            let t = self.term(a, env, Some(&x.sort()))?;
            if t.sort() != x.sort() {
                return err(line, format!("expected {}, found {}", expr::show(&x.sort()), expr::show(&t.sort())));
            }
            for f in ty.iter().flat_map(|ty| self.typed(t, ty)) {
                known.show(line, format!("that the argument of '{name}' is in range"), f);
            }
            map.insert(*x, t);
        }
        for r in &l.requires {
            known.show(line, format!("what '{name}' requires"), substitute(*r, &map));
        }
        if itself.is_some() {
            let Some(m) = l.measure else { return err(line, format!("'{name}' calls itself, so it needs a 'decreases'")) };
            known.show(line, format!("that the recursion of '{name}' ends"), and(le(int(0), m), lt(substitute(m, &map), m)));
        }
        l.ensures.iter().for_each(|e| known.learn(substitute(*e, &map)));
        Ok(())
    }
}
