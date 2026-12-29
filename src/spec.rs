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

use crate::float::{FloatOp, word};
use crate::logic::*;
use crate::lower::Module;
use crate::mir::{IntTy, MAX_ELEMENTS, Ty};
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
    /// A float is a value of its own kind, with its bits inside.
    pub floats: [Sort; 2],
    /// What operations on floats give. There are no definitions.
    operations: RefCell<HashMap<(FloatOp, bool), u32>>,
    functions: HashMap<String, u32>,
    /// For types that contain themselves: the function that says what `typed` does.
    valid: HashMap<u32, u32>,
    pub lemmas: HashMap<String, Rc<Lemma>>,
}

impl<'a> Specs<'a> {
    pub fn new(module: &'a Module) -> Specs<'a> {
        let unit = declare_data(Data { name: "()".into(), variants: vec![("()".into(), vec![])] });
        let floats = ["f32", "f64"].map(|n| declare_data(Data { name: n.into(), variants: vec![(n.into(), vec![("bits".into(), Sort::Int)])] }));
        Specs { module, adts: RefCell::default(), unit, floats, operations: RefCell::default(), functions: HashMap::new(), valid: HashMap::new(), lemmas: HashMap::new() }
    }

    /// What an operation on floats gives.
    pub fn float(&self, op: FloatOp, wide: bool, args: &[Term]) -> Term {
        // Rounding a number once gives the same, whatever type it came in.
        let op = if op == FloatOp::FromUnsigned { FloatOp::FromSigned } else { op };
        match op {
            FloatOp::Bits => return field(args[0], 0, 0),
            FloatOp::FromBits => return ctor(&self.floats[usize::from(wide)], 0, args.to_vec()),
            _ => {}
        }
        let id = *self.operations.borrow_mut().entry((op, wide)).or_insert_with(|| {
            let params = args.iter().zip(["a", "b"]).map(|(a, n)| var(n, a.sort())).collect();
            declare_function(&format!("{op:?}{}", if wide { 64 } else { 32 }), params, self.sort(&op.result(wide)))
        });
        apply(id, args.to_vec())
    }

    pub fn sort(&self, ty: &Ty) -> Sort {
        match ty {
            Ty::Int(_) => Sort::Int,
            Ty::Bool => Sort::Bool,
            Ty::Float(wide) => self.floats[usize::from(*wide)].clone(),
            Ty::Unit => self.unit.clone(),
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => Sort::seq(self.sort(t)),
            Ty::Ref(_, t) | Ty::Box(t) | Ty::Thread(t) => self.sort(t),
            Ty::Adt(id) => {
                if let Some(s) = self.adts.borrow().get(id) {
                    return s.clone();
                }
                let adt = &self.module.program.adts[*id as usize];
                // It may contain itself.
                let sort = declare_data(Data { name: adt.name.clone(), variants: vec![] });
                self.adts.borrow_mut().insert(*id, sort.clone());
                let fields = |fs: &[(String, Ty)]| fs.iter().map(|(n, t)| (n.clone(), self.sort(t))).collect();
                define_data(&sort, adt.variants.iter().map(|(n, fs)| (n.clone(), fields(fs))).collect());
                sort
            }
        }
    }
    pub fn unit(&self) -> Term {
        ctor(&self.unit, 0, vec![])
    }

    /// The sort of a type in a specification, and the type itself if there is something to
    /// know about its values: an integer type, or one that contains itself.
    fn named_sort(&self, line: u32, t: &TyExpr) -> Res<(Sort, Option<Ty>)> {
        Ok(match t {
            TyExpr::Name(n, args) if !self.module.types.contains_key(n) && matches!((n.as_str(), args.len()), ("Box" | "Vec" | "Thread", 1)) => {
                let (sort, ty) = self.named_sort(line, &args[0])?;
                if n != "Vec" { (sort, ty) } else { (Sort::seq(sort), None) }
            }
            TyExpr::Name(n, args) => match (n.as_str(), args.as_slice()) {
                ("int", []) => (Sort::Int, None),
                ("bool", []) => (Sort::Bool, None),
                ("Seq", [of]) => (Sort::seq(self.named_sort(line, of)?.0), None),
                ("f32" | "f64", []) => {
                    let ty = Ty::Float(show_ty(t) == "f64");
                    (self.sort(&ty), Some(ty))
                }
                (n, []) if IntTy::named(n).is_some() => (Sort::Int, IntTy::named(n).map(Ty::Int)),
                _ => {
                    let name = show_ty(t);
                    let Some(id) = self.module.program.adts.iter().position(|a| a.name == name) else {
                        return err(line, format!("unknown type '{name}'"));
                    };
                    let ty = Ty::Adt(id as u32);
                    (self.sort(&ty), self.valid.contains_key(&(id as u32)).then_some(ty))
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
            Ty::Float(wide) => in_range(field(t, 0, 0), word(*wide)),
            Ty::Unit => vec![eq(t, self.unit())],
            Ty::Ref(_, of) | Ty::Box(of) | Ty::Thread(of) => self.typed_at(t, of, depth),
            Ty::Vec(of) => {
                let mut out = vec![le(len(t), int(i128::from(MAX_ELEMENTS)))];
                out.extend(self.elements(t, of, depth));
                out
            }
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
            Ty::Adt(id) => match self.valid.get(id) {
                Some(f) => vec![apply(*f, vec![t])],
                None if self.is_endless(*id) => vec![],
                None => self.fields(t, *id, depth),
            },
        }
    }
    /// Whether a type contains itself without another one that has a function in between.
    /// Not to know anything about its values is no mistake.
    fn is_endless(&self, id: u32) -> bool {
        let p = &self.module.program;
        p.parts(id).contains(&id) && !self.valid.keys().any(|h| !p.parts_without(id, *h).contains(&id))
    }
    /// What is true of the fields of a value, and its invariants.
    fn fields(&self, t: Term, id: u32, depth: usize) -> Vec<Term> {
        self.sort(&Ty::Adt(id));
        let adt = &self.module.program.adts[id as usize];
        let mut out = vec![];
        for (v, (_, fields)) in adt.variants.iter().enumerate() {
            let v = v as u32;
            let facts = fields.iter().enumerate().flat_map(|(i, (_, ty))| self.typed_at(field(t, v, i as u32), ty, depth));
            out.extend(facts.map(|f| implies(is(t, v), f)).collect::<Vec<_>>());
        }
        // They were looked at when the type was declared.
        out.extend(self.invariants(t, id).unwrap_or_default());
        out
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

/// What quantifiers assume of their variables.
fn in_range_of(t: Term, ty: &Option<Ty>) -> Vec<Term> {
    if let Some(Ty::Int(i)) = ty { in_range(t, *i) } else { vec![] }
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
