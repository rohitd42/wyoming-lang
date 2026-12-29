//! What contracts and proofs mean, as terms of the logic.
//!
//! Integers of every type are plain numbers here, slices and arrays are sequences, and
//! structs and enums are datatypes. A mutable reference has two values: the one it leads
//! to now, and the one that will be there when the borrow ends.

pub mod expr;
mod items;
#[cfg(test)]
mod tests;

pub use expr::bytes;
pub use items::{Known, Lemma, Obligation};

use crate::logic::*;
use crate::lower::Module;
use crate::mir::{IntTy, Ty};
use crate::syntax::{Expr, Res, TyExpr, err};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// What a name stands for. Not every form makes sense everywhere.
#[derive(Clone, Copy, Debug, Default)]
pub struct Named {
    /// The value at the start of the function.
    pub old: Option<Term>,
    pub now: Option<Term>,
    /// The value at the end of the borrow.
    pub new: Option<Term>,
}
impl Named {
    pub fn plain(t: Term) -> Named {
        Named { now: Some(t), ..Named::default() }
    }
}
pub type Env = HashMap<String, Named>;

/// The sorts and definitions of one program.
pub struct Specs<'a> {
    pub module: &'a Module,
    adts: RefCell<HashMap<u32, Sort>>,
    unit: Sort,
    functions: HashMap<String, u32>,
    pub lemmas: HashMap<String, Rc<Lemma>>,
}

impl<'a> Specs<'a> {
    pub fn new(module: &'a Module) -> Specs<'a> {
        let unit = declare_data(Data { name: "()".into(), variants: vec![("()".into(), vec![])] });
        Specs { module, adts: RefCell::default(), unit, functions: HashMap::new(), lemmas: HashMap::new() }
    }

    pub fn sort(&self, ty: &Ty) -> Sort {
        match ty {
            Ty::Int(_) => Sort::Int,
            Ty::Bool => Sort::Bool,
            Ty::Unit => self.unit.clone(),
            Ty::Array(t, _) | Ty::Slice(t) => Sort::seq(self.sort(t)),
            Ty::Ref(_, t) => self.sort(t),
            Ty::Adt(id) => {
                if let Some(s) = self.adts.borrow().get(id) {
                    return s.clone();
                }
                let adt = &self.module.program.adts[*id as usize];
                let fields = |fs: &[(String, Ty)]| fs.iter().map(|(n, t)| (n.clone(), self.sort(t))).collect();
                let variants = adt.variants.iter().map(|(n, fs)| (n.clone(), fields(fs))).collect();
                let sort = declare_data(Data { name: adt.name.clone(), variants });
                self.adts.borrow_mut().insert(*id, sort.clone());
                sort
            }
        }
    }
    pub fn unit(&self) -> Term {
        ctor(&self.unit, 0, vec![])
    }

    /// The sort of a type in a specification, and its integer type if it is one.
    fn named_sort(&self, line: u32, t: &TyExpr) -> Res<(Sort, Option<IntTy>)> {
        Ok(match t {
            TyExpr::Name(n, args) => match (n.as_str(), args.as_slice()) {
                ("int", []) => (Sort::Int, None),
                ("bool", []) => (Sort::Bool, None),
                ("Seq", [of]) => (Sort::seq(self.named_sort(line, of)?.0), None),
                (n, []) if IntTy::named(n).is_some() => (Sort::Int, IntTy::named(n)),
                _ => {
                    let name = show_ty(t);
                    let Some(id) = self.module.program.adts.iter().position(|a| a.name == name) else {
                        return err(line, format!("unknown type '{name}'"));
                    };
                    (self.sort(&Ty::Adt(id as u32)), None)
                }
            },
            TyExpr::Ref(_, t) => self.named_sort(line, t)?,
            TyExpr::Slice(t) | TyExpr::Array(t, _) => (Sort::seq(self.named_sort(line, t)?.0), None),
            TyExpr::Unit => (self.unit.clone(), None),
            TyExpr::Never => return err(line, "this type has no values"),
        })
    }

    /// What is true of every value of a type.
    pub fn typed(&self, t: Term, ty: &Ty) -> Vec<Term> {
        self.typed_at(t, ty, 0)
    }
    fn typed_at(&self, t: Term, ty: &Ty, depth: usize) -> Vec<Term> {
        match ty {
            Ty::Int(i) => in_range(t, *i),
            Ty::Bool => vec![],
            Ty::Unit => vec![eq(t, self.unit())],
            Ty::Ref(_, of) => self.typed_at(t, of, depth),
            Ty::Array(of, n) => {
                let mut out = vec![eq(len(t), int(i128::from(*n)))];
                out.extend(self.elements(t, of, depth));
                out
            }
            Ty::Slice(of) => {
                let mut out = vec![le(len(t), int(i128::from(i64::MAX)))];
                out.extend(self.elements(t, of, depth));
                out
            }
            Ty::Adt(id) => {
                self.sort(ty);
                let adt = &self.module.program.adts[*id as usize];
                let mut out = vec![];
                for (v, (_, fields)) in adt.variants.iter().enumerate() {
                    let v = v as u32;
                    let facts = fields.iter().enumerate().flat_map(|(i, (_, ty))| self.typed_at(field(t, v, i as u32), ty, depth));
                    out.extend(facts.map(|f| implies(is(t, v), f)).collect::<Vec<_>>());
                }
                // They were looked at when the type was declared.
                out.extend(self.invariants(t, *id).unwrap_or_default());
                out
            }
        }
    }
    fn elements(&self, t: Term, of: &Ty, depth: usize) -> Option<Term> {
        let i = var(&format!("i'{depth}"), Sort::Int);
        let facts = self.typed_at(get(t, i), of, depth + 1);
        let inside = and(le(int(0), i), lt(i, len(t)));
        (!facts.is_empty()).then(|| forall(i, implies(inside, all(facts))))
    }

    /// The invariants of a type for one value.
    pub fn invariants(&self, t: Term, adt: u32) -> Res<Vec<Term>> {
        let env = Env::from([("self".to_string(), Named::plain(t))]);
        self.module.program.adts[adt as usize].invariants.iter().map(|e| self.formula(e, &env)).collect()
    }

    pub fn formula(&self, e: &Expr, env: &Env) -> Res<Term> {
        let t = self.term(e, env, Some(&Sort::Bool))?;
        if t.sort() == Sort::Bool { Ok(t) } else { err(e.line, "a formula was expected here") }
    }
    pub fn number(&self, e: &Expr, env: &Env) -> Res<Term> {
        let t = self.term(e, env, Some(&Sort::Int))?;
        if t.sort() == Sort::Int { Ok(t) } else { err(e.line, "a number was expected here") }
    }
}

pub fn in_range(t: Term, ty: IntTy) -> Vec<Term> {
    vec![le(int(ty.min()), t), le(t, int(ty.max()))]
}

fn show_ty(t: &TyExpr) -> String {
    let list = |ts: &[TyExpr]| ts.iter().map(show_ty).collect::<Vec<_>>().join(", ");
    match t {
        TyExpr::Name(n, args) if args.is_empty() => n.clone(),
        TyExpr::Name(n, args) => format!("{n}<{}>", list(args)),
        TyExpr::Ref(m, t) => format!("&{}{}", if *m { "mut " } else { "" }, show_ty(t)),
        TyExpr::Slice(t) => format!("[{}]", show_ty(t)),
        TyExpr::Array(t, _) => format!("[{}; _]", show_ty(t)),
        TyExpr::Unit => "()".into(),
        TyExpr::Never => "!".into(),
    }
}
