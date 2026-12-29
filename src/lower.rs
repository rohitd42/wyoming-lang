//! From the surface language to MIR: names, types, and one copy of each generic function
//! for each choice of types.

mod body;
mod call;
mod expr;
mod matching;
#[cfg(test)]
mod tests;

use crate::mir::{self, Adt, Contract, Decl, IntTy, Program, Ty};
use crate::syntax::{self, Expr, File, Impl, Item, Kind, Lemma, Res, SpecFunction, TyExpr, TypeDef, UnOp, err};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// A program together with what only its proofs mention.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub program: Program,
    /// In the order of the file.
    pub specs: Vec<Rc<SpecFunction>>,
    pub lemmas: Vec<Rc<Lemma>>,
    pub consts: HashMap<String, (i128, IntTy)>,
    pub types: HashMap<String, Rc<TypeDef>>,
    /// Generic functions nobody uses, whose bodies have not been looked at.
    pub unused: Vec<(u32, String)>,
}

type Subst = HashMap<String, Ty>;

struct Lowerer {
    module: Module,
    /// Overflow and the like panic.
    checked: bool,
    functions: HashMap<String, Rc<syntax::Function>>,
    impls: Vec<Rc<Impl>>,
    traits: HashMap<String, Vec<Rc<syntax::Function>>>,
    adts: HashMap<(String, Vec<Ty>), u32>,
    instances: HashMap<(String, Vec<Ty>), usize>,
    queue: Vec<Job>,
    /// The function behind each closure type.
    closures: HashMap<u32, usize>,
    used: HashSet<String>,
    ghosts: u32,
    /// Types on the heap, which are looked at when all types are complete.
    heap: Vec<(u32, Ty)>,
    /// The types that are being laid out one inside of the other.
    inside: Vec<u32>,
    /// Types of variables that start as a plain number, found by looking at their use.
    /// The key is the function and the how manieth such variable it is.
    guesses: HashMap<(usize, usize), IntTy>,
    /// A guess was added, so the function has to be lowered again.
    retry: bool,
}

/// A function body that still has to be lowered.
struct Job {
    id: usize,
    source: Rc<syntax::Function>,
    subst: Subst,
}

pub fn lower(file: &File) -> Res<Module> {
    let mut l = Lowerer {
        module: Module::default(),
        checked: file.checked,
        functions: HashMap::new(),
        impls: vec![],
        traits: HashMap::new(),
        adts: HashMap::new(),
        instances: HashMap::new(),
        queue: vec![],
        closures: HashMap::new(),
        used: HashSet::new(),
        ghosts: 0,
        heap: vec![],
        inside: vec![],
        guesses: HashMap::new(),
        retry: false,
    };
    l.collect(file)?;
    l.start()?;
    while let Some(job) = l.queue.pop() {
        while let Err(e) = body::lower_body(&mut l, &job) {
            if !std::mem::take(&mut l.retry) {
                return Err(e);
            }
        }
    }
    l.check_types()?;
    for f in l.functions.values().filter(|f| !l.used.contains(&f.name)) {
        l.module.unused.push((f.line, f.name.clone()));
    }
    l.module.unused.sort();
    l.module.program.functions.iter_mut().for_each(crate::mir::Function::split_blocks);
    Ok(l.module)
}

impl Lowerer {
    fn collect(&mut self, file: &File) -> Res<()> {
        let mut names = HashSet::new();
        for item in &file.items {
            let (line, name) = match item {
                Item::Function(f) => (f.line, &f.name),
                Item::Spec(f) => (f.line, &f.name),
                Item::Lemma(l) => (l.line, &l.name),
                Item::Type(t) => (t.line, &t.name),
                Item::Trait(line, name, _) | Item::Const(line, name, ..) => (*line, name),
                Item::Impl(i) => {
                    self.impls.push(i.clone());
                    continue;
                }
            };
            if !names.insert(name) {
                return err(line, format!("there are two items named '{name}'"));
            }
            match item {
                Item::Function(f) => drop(self.functions.insert(f.name.clone(), f.clone())),
                Item::Spec(f) => self.module.specs.push(f.clone()),
                Item::Lemma(l) => self.module.lemmas.push(l.clone()),
                Item::Type(t) => drop(self.module.types.insert(t.name.clone(), t.clone())),
                Item::Trait(_, name, fs) => drop(self.traits.insert(name.clone(), fs.clone())),
                Item::Const(line, name, ty, value) => {
                    let TyExpr::Name(ty, _) = ty else { return err(*line, "constants have to be integers") };
                    let Some(ty) = IntTy::named(ty) else { return err(*line, "constants have to be integers") };
                    let n = self.constant(value)?;
                    if !ty.holds(n) {
                        return err(*line, format!("{n} is not a {ty}"));
                    }
                    self.module.consts.insert(name.clone(), (n, ty));
                }
                Item::Impl(_) => {}
            }
        }
        Ok(())
    }

    /// Everything that is not generic is checked whether or not somebody uses it.
    /// The order is that of the source, so that the same source gives the same program.
    fn start(&mut self) -> Res<()> {
        if let Some(f) = self.functions.get("main").filter(|f| f.is_async || f.is_unsafe) {
            return err(f.line, "'main' cannot be async or unsafe");
        }
        let mut functions: Vec<_> = self.functions.values().cloned().collect();
        functions.sort_by_key(|f| (f.line, f.name.clone()));
        for f in functions.into_iter().filter(|f| f.generics.is_empty()) {
            self.instance(&f.name.clone(), f, HashMap::new(), &[])?;
        }
        let mut types: Vec<_> = self.module.types.values().cloned().collect();
        types.sort_by_key(|t| (t.line, t.name.clone()));
        for t in types.into_iter().filter(|t| t.generics.is_empty()) {
            self.adt(t.line, &t.name, vec![])?;
        }
        for i in self.impls.clone() {
            if let Some(name) = &i.of {
                self.check_impl(&i, name)?;
            }
            if i.generics.is_empty() {
                let own = self.ty(i.line, &i.target, &HashMap::new())?;
                for f in &i.functions {
                    if f.generics.is_empty() {
                        self.method(f, &i, HashMap::new(), own.clone(), vec![])?;
                    }
                }
            }
        }
        Ok(())
    }

    fn check_impl(&self, i: &Impl, name: &str) -> Res<()> {
        if ["Copy", "Drop"].contains(&name) {
            return if i.functions.is_empty() { Ok(()) } else { err(i.line, format!("{name} takes no functions; code that runs on drop is not supported yet")) };
        }
        let Some(wanted) = self.traits.get(name) else { return err(i.line, format!("unknown trait '{name}'")) };
        for w in wanted {
            let Some(f) = i.functions.iter().find(|f| f.name == w.name) else { return err(i.line, format!("'{}' is missing", w.name)) };
            let same = f.params.len() == w.params.len() && f.params.iter().zip(&w.params).all(|(a, b)| a.name == b.name);
            if !same {
                return err(f.line, format!("the parameters of '{}' need the names they have in the trait", w.name));
            }
            if !f.contract.requires.is_empty() {
                return err(f.line, "an implementation may not require more than its trait");
            }
            if (f.is_unsafe, f.is_async) != (w.is_unsafe, w.is_async) {
                return err(f.line, format!("the trait has another kind of '{}'", w.name));
            }
            if w.promises.never_panics & !f.promises.never_panics || w.promises.total & !f.promises.total || f.promises.io & !w.promises.io {
                return err(f.line, format!("the trait promises more about '{}'", w.name));
            }
        }
        match i.functions.iter().find(|f| wanted.iter().all(|w| w.name != f.name)) {
            Some(f) => err(f.line, format!("the trait has no function '{}'", f.name)),
            None => Ok(()),
        }
    }

    fn constant(&self, e: &Expr) -> Res<i128> {
        use syntax::BinOp::*;
        Ok(match &e.kind {
            Kind::Int(n, _) => *n,
            Kind::Path(p, _) if p.len() == 1 && self.module.consts.contains_key(&p[0]) => self.module.consts[&p[0]].0,
            Kind::Unary(UnOp::Neg, a) => -self.constant(a)?,
            Kind::Binary(op, a, b) => {
                let (a, b) = (self.constant(a)?, self.constant(b)?);
                let r = match op {
                    Add => a.checked_add(b),
                    Sub => a.checked_sub(b),
                    Mul => a.checked_mul(b),
                    Div => a.checked_div(b),
                    Rem => a.checked_rem(b),
                    _ => None,
                };
                r.map_or_else(|| err(e.line, "this constant cannot be computed"), Ok)?
            }
            _ => return err(e.line, "this is not a constant"),
        })
    }

    fn ty(&mut self, line: u32, t: &TyExpr, subst: &Subst) -> Res<Ty> {
        Ok(match t {
            TyExpr::Unit => Ty::Unit,
            TyExpr::Never => return err(line, "the type '!' is not supported yet"),
            TyExpr::Ref(m, t) => match self.ty_or_slice(line, t, subst)? {
                Ty::Ref(..) => return err(line, "references to references are not supported yet"),
                t => Ty::Ref(*m, Rc::new(t)),
            },
            TyExpr::Slice(_) => return err(line, "a slice needs a '&' in front"),
            TyExpr::Array(t, n) => {
                let (of, n) = (self.inner_ty(line, t, subst)?, self.constant(n)?);
                // Keeps every size far below what a machine word holds.
                if !(0..=1 << 32).contains(&n) {
                    return err(line, "bad array length");
                }
                Ty::Array(Rc::new(of), n as u64)
            }
            TyExpr::Name(n, args) => {
                if let Some(t) = subst.get(n) {
                    return Ok(t.clone());
                }
                if n == "bool" {
                    return Ok(Ty::Bool);
                }
                if (n == "f64" || n == "f32") && args.is_empty() {
                    return Ok(Ty::Float(n == "f64"));
                }
                if let Some(t) = IntTy::named(n) {
                    return Ok(Ty::Int(t));
                }
                if ["Box", "Vec", "Thread"].contains(&n.as_str()) && !self.module.types.contains_key(n) {
                    let [of] = args.as_slice() else { return err(line, format!("'{n}' takes one type")) };
                    // An address has the same size, whatever is there.
                    let around = std::mem::take(&mut self.inside);
                    let of = self.inner_ty(line, of, subst);
                    self.inside = around;
                    return Ok(self.on_heap(line, n, of?));
                }
                let args = args.iter().map(|a| self.inner_ty(line, a, subst)).collect::<Res<_>>()?;
                Ty::Adt(self.adt(line, n, args)?)
            }
        })
    }
    fn on_heap(&mut self, line: u32, name: &str, of: Ty) -> Ty {
        self.heap.push((line, of.clone()));
        match name {
            "Box" => Ty::Box(Rc::new(of)),
            "Thread" => Ty::Thread(Rc::new(of)),
            _ => Ty::Vec(Rc::new(of)),
        }
    }
    /// What can only be said about types when all of them are known.
    fn check_types(&self) -> Res<()> {
        let p = &self.module.program;
        if let Some((line, t)) = self.heap.iter().find(|(_, t)| p.has_refs(t)) {
            return err(*line, format!("references cannot be kept on the heap yet, as in {}", p.show_ty(t)));
        }
        // Types with a value that does not need another value of the type first. Without
        // one, proofs could speak about a value that cannot be.
        let mut finite = vec![false; p.adts.len()];
        loop {
            let before = finite.clone();
            for (id, adt) in p.adts.iter().enumerate() {
                finite[id] = adt.variants.iter().any(|v| v.1.iter().all(|f| is_finite(&f.1, &before)));
            }
            if finite == before {
                break;
            }
        }
        let bad = |((name, _), id): &(&(String, Vec<Ty>), &u32)| (!finite[**id as usize]).then(|| (self.module.types[name].line, **id));
        match self.adts.iter().filter_map(|a| bad(&a)).min() {
            Some((line, id)) => err(line, format!("'{}' has no value that is finite", p.adts[id as usize].name)),
            None => Ok(()),
        }
    }
    fn ty_or_slice(&mut self, line: u32, t: &TyExpr, subst: &Subst) -> Res<Ty> {
        match t {
            TyExpr::Slice(of) => Ok(Ty::Slice(Rc::new(self.inner_ty(line, of, subst)?))),
            t => self.ty(line, t, subst),
        }
    }
    /// A type inside another one.
    fn inner_ty(&mut self, line: u32, t: &TyExpr, subst: &Subst) -> Res<Ty> {
        match self.ty(line, t, subst)? {
            Ty::Ref(true, _) => err(line, "mutable references inside other types are not supported"),
            t => Ok(t),
        }
    }

    fn adt(&mut self, line: u32, name: &str, args: Vec<Ty>) -> Res<u32> {
        let key = (name.to_string(), args);
        if let Some(id) = self.adts.get(&key) {
            // The entry of a type exists before its fields do. On the heap that is enough.
            return if self.inside.contains(id) { err(line, format!("'{name}' would contain itself; a Box can hold the inner one")) } else { Ok(*id) };
        }
        let Some(def) = self.module.types.get(name).cloned() else { return err(line, format!("unknown type '{name}'")) };
        if def.generics.len() != key.1.len() {
            return err(line, format!("'{name}' takes {} types", def.generics.len()));
        }
        let id = self.module.program.adts.len() as u32;
        let shown: Vec<String> = key.1.iter().map(|t| self.module.program.show_ty(t)).collect();
        let shown = if shown.is_empty() { name.to_string() } else { format!("{name}<{}>", shown.join(", ")) };
        let subst: Subst = def.generics.iter().map(|g| g.name.clone()).zip(key.1.iter().cloned()).collect();
        let invariants: Vec<Rc<Expr>> = def.invariants.iter().cloned().map(Rc::new).collect();
        self.module.program.adts.push(Adt { name: shown, is_enum: def.is_enum, variants: vec![], copy: false, droppable: false, has_refs: false, invariants });
        self.adts.insert(key, id);
        self.inside.push(id);
        let mut variants = vec![];
        for (v, fields) in &def.variants {
            let fields = fields.iter().map(|(f, t)| Ok((f.clone(), self.inner_ty(def.line, t, &subst)?))).collect::<Res<Vec<_>>>()?;
            variants.push((v.clone(), fields));
        }
        self.inside.pop();
        let implements = |l: &Self, what: &str| {
            l.impls.iter().any(|i| i.of.as_deref() == Some(what) && matches!(&i.target, TyExpr::Name(n, _) if n == name))
        };
        let (copy, droppable) = (implements(self, "Copy"), implements(self, "Drop"));
        let types = || variants.iter().flat_map(|v| &v.1).map(|f| &f.1);
        // A generic type is only as copyable as what is in it.
        let copy = copy && types().all(|t| self.module.program.is_copy(t)) || {
            if copy && def.generics.is_empty() {
                return err(def.line, format!("'{name}' cannot be Copy, as not all its fields are"));
            }
            false
        };
        let droppable = droppable && types().all(|t| self.module.program.is_droppable(t));
        let has_refs = types().any(|t| self.module.program.has_refs(t));
        let adt = &mut self.module.program.adts[id as usize];
        (adt.variants, adt.copy, adt.droppable, adt.has_refs) = (variants, copy, droppable, has_refs);
        Ok(id)
    }

    /// The number of a function with these types, which is lowered later if it is new.
    fn instance(&mut self, name: &str, f: Rc<syntax::Function>, subst: Subst, types: &[Ty]) -> Res<usize> {
        self.used.insert(f.name.clone());
        let key = (name.to_string(), types.to_vec());
        if let Some(id) = self.instances.get(&key) {
            return Ok(*id);
        }
        if types.len() > 20 || self.instances.len() > 5000 {
            return err(f.line, format!("too many instances of '{name}'"));
        }
        let shown: Vec<String> = types.iter().map(|t| self.module.program.show_ty(t)).collect();
        let shown = if shown.is_empty() { name.to_string() } else { format!("{name}<{}>", shown.join(", ")) };
        let ret = self.ty(f.line, &f.ret, &subst)?;
        let mut locals = vec![Decl { name: "result".into(), ty: ret, mutable: true }];
        for p in &f.params {
            if ["result", "output", "input"].contains(&p.name.as_str()) || locals.iter().any(|l| l.name == p.name) {
                return err(f.line, format!("'{}' cannot be the name of a parameter here", p.name));
            }
            locals.push(Decl { name: p.name.clone(), ty: self.ty(f.line, &p.ty, &subst)?, mutable: p.mutable });
        }
        let id = self.module.program.functions.len();
        self.module.program.functions.push(mir::Function {
            name: shown,
            line: f.line,
            locals,
            params: f.params.len(),
            contract: contract(&f.contract),
            promises: f.promises,
            in_thread: false,
            blocks: vec![],
        });
        self.instances.insert(key, id);
        self.queue.push(Job { id, source: f, subst });
        Ok(id)
    }

    fn method(&mut self, f: &Rc<syntax::Function>, i: &Impl, mut subst: Subst, own: Ty, mut types: Vec<Ty>) -> Res<usize> {
        let shown = self.module.program.show_ty(&own);
        let name = match &i.of {
            Some(of) => format!("{shown}::{of}::{}", f.name),
            None => format!("{shown}::{}", f.name),
        };
        subst.insert("Self".into(), own);
        types.extend(f.generics.iter().filter_map(|g| subst.get(&g.name).cloned()));
        // What the trait says comes first, and callers may rely on both.
        let mut f = (**f).clone();
        if let Some(w) = i.of.as_ref().and_then(|of| self.traits.get(of)?.iter().find(|w| w.name == f.name)) {
            f.contract.requires = w.contract.requires.clone();
            f.contract.ensures = [w.contract.ensures.clone(), f.contract.ensures].concat();
        }
        self.instance(&name, Rc::new(f), subst, &types)
    }

    /// Finds types for the names in `t` that make it equal to `actual`.
    fn unify(&self, t: &TyExpr, actual: &Ty, names: &[String], found: &mut Subst) {
        match (t, actual) {
            (TyExpr::Name(n, _), _) if names.contains(n) => {
                found.entry(n.clone()).or_insert_with(|| actual.clone());
            }
            (TyExpr::Ref(_, t), Ty::Ref(_, a)) => self.unify(t, a, names, found),
            (TyExpr::Name(n, args), Ty::Box(a) | Ty::Vec(a) | Ty::Thread(a)) if args.len() == 1 && self.module.program.show_ty(actual).starts_with(&format!("{n}<")) => {
                self.unify(&args[0], a, names, found);
            }
            // An array or a Vec may be passed as a slice.
            (TyExpr::Slice(t), Ty::Slice(a) | Ty::Vec(a) | Ty::Array(a, _)) | (TyExpr::Array(t, _), Ty::Array(a, _)) => self.unify(t, a, names, found),
            (TyExpr::Name(n, args), Ty::Adt(id)) => {
                if let Some(((_, actual), _)) = self.adts.iter().find(|((m, _), i)| *i == id && m == n) {
                    for (t, a) in args.iter().zip(actual) {
                        self.unify(t, a, names, found);
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_finite(ty: &Ty, adts: &[bool]) -> bool {
    match ty {
        Ty::Adt(id) => adts[*id as usize],
        Ty::Array(_, 0) => true,
        Ty::Array(t, _) | Ty::Ref(_, t) | Ty::Box(t) | Ty::Thread(t) => is_finite(t, adts),
        Ty::Int(_) | Ty::Bool | Ty::Float(_) | Ty::Unit | Ty::Slice(_) | Ty::Vec(_) => true,
    }
}

fn contract(c: &syntax::Contract) -> Contract {
    let share = |v: &[Expr]| v.iter().cloned().map(Rc::new).collect();
    Contract { requires: share(&c.requires), ensures: share(&c.ensures), decreases: c.decreases.clone().map(Rc::new) }
}
