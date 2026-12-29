//! Calls, methods, constructors and closures.

use super::body::Cx;
use super::*;
use crate::float::{self, FloatOp};
use crate::mir::{Act, End, Named, Operand, Place, Promises, Proj, Rvalue, USIZE};
use crate::syntax::{BinOp, Block, Closure, Function, Param};

type Value = (Operand, Ty);

/// An argument that is known already, or one that still has to be looked at.
enum Arg<'a> {
    Place(Place, Ty),
    Expr(&'a Expr),
}

/// Takes a value out of its `Box`, also if it could be copied. No program can write this.
const TAKE_OUT: &str = "take out";

type Found = (Rc<Impl>, Rc<Function>, Subst);

impl Cx<'_> {
    pub fn call(&mut self, f: &Expr, args: &[Expr], want: Option<&Ty>) -> Res<Value> {
        let line = self.line;
        let awaited = std::mem::take(&mut self.awaited);
        let args = args.iter().map(Arg::Expr);
        let Kind::Path(path, types) = &f.kind else { return self.fail("only a name can be called") };
        match path.as_slice() {
            [name] => {
                if let Some(Named::Local(l)) = self.lookup(name) {
                    return self.call_closure(l, args.collect());
                }
                let Some(f) = self.l.functions.get(name).cloned() else {
                    let args: Vec<&Expr> = args.map(|a| if let Arg::Expr(e) = a { e } else { unreachable!() }).collect();
                    match (name.as_str(), args.as_slice()) {
                        ("block_on", [f]) => return self.wait_for(f, want),
                        ("unreachable_unchecked", []) => {
                            self.needs_unsafe(name)?;
                            self.end(End::Unreachable);
                            return Ok((Operand::Unit, Ty::Unit));
                        }
                        ("spawn", [f, x]) => return self.spawn(f, x),
                        ("spawn", _) => return self.fail("'spawn' takes a function and one value for it"),
                        ("drop", [x]) => return self.drop_value(x),
                        ("replace", [to, x]) => return self.replace(to, x),
                        _ => {}
                    }
                    let is_spec = self.l.module.specs.iter().any(|s| s.name == *name) || self.l.module.lemmas.iter().any(|l| l.name == *name);
                    let why = if is_spec { " in the program; it only exists in proofs" } else { "" };
                    return self.fail(format!("unknown function '{name}'{why}"));
                };
                self.may_call(&f, awaited)?;
                let mut found = self.explicit(&f, types)?;
                let args = self.arguments(&f, args.collect(), &mut found, want)?;
                let types: Vec<Ty> = f.generics.iter().map(|g| found[&g.name].clone()).collect();
                let id = self.l.instance(name, f, found, &types)?;
                self.emit(id, args)
            }
            [of, name] => {
                if let ("f64" | "f32", "from_bits", [Arg::Expr(x)]) = (of.as_str(), name.as_str(), args.clone().collect::<Vec<_>>().as_slice()) {
                    let wide = of == "f64";
                    let bits = Ty::Int(float::word(wide));
                    let (x, ty) = self.expr(x, Some(&bits))?;
                    let x = self.coerce(x, ty, &bits)?;
                    return Ok(self.compute(FloatOp::FromBits, wide, vec![x]));
                }
                if ["Box", "Vec"].contains(&of.as_str()) && !self.l.module.types.contains_key(of) {
                    return self.new_on_heap(of, name, args.collect(), want);
                }
                if let Some(of) = self.enum_named(of) {
                    let Some(def) = self.l.module.types.get(&of) else { unreachable!() };
                    if def.variants.iter().any(|(v, _)| v == name) {
                        let args: Vec<(String, &Expr)> = args.enumerate().map(|(i, a)| (i.to_string(), if let Arg::Expr(e) = a { e } else { unreachable!() })).collect();
                        return self.build(&path[0], Some(name), types, &args, want);
                    }
                }
                let own = self.type_named(of, args.len(), want)?;
                let Some((i, f, mut found)) = self.find_method(&own, name)? else {
                    return err(line, format!("{} has no function '{name}'", self.show(&own)));
                };
                self.may_call(&f, awaited)?;
                found.extend(self.explicit(&f, types)?);
                self.call_method(&i, &f, found, own, args.collect(), want)
            }
            _ => self.fail("this path is too long"),
        }
    }

    /// The type before a `::`.
    fn type_named(&mut self, name: &str, _args: usize, want: Option<&Ty>) -> Res<Ty> {
        // For a generic type the context may tell which one is meant.
        let is_generic = self.l.module.types.get(name).is_some_and(|t| !t.generics.is_empty());
        if is_generic {
            return match want.map(Ty::target) {
                Some(Ty::Adt(id)) if self.adt_key(*id).0 == name => Ok(Ty::Adt(*id)),
                _ => self.fail(format!("it is not clear which '{name}' this is")),
            };
        }
        let subst = self.subst.clone();
        self.l.ty(self.line, &TyExpr::Name(name.into(), vec![]), &subst)
    }

    fn adt_key(&self, id: u32) -> (String, Vec<Ty>) {
        self.l.adts.iter().find(|(_, i)| **i == id).map(|(k, _)| k.clone()).unwrap_or_default()
    }

    /// The name of the definition behind a name, which may be `Self`.
    fn enum_named(&self, name: &str) -> Option<String> {
        match self.subst.get(name) {
            Some(Ty::Adt(id)) => Some(self.adt_key(*id).0),
            Some(_) => None,
            None => self.l.module.types.contains_key(name).then(|| name.to_string()),
        }
    }

    fn explicit(&mut self, f: &Function, types: &[TyExpr]) -> Res<Subst> {
        if types.len() > f.generics.len() {
            return self.fail(format!("'{}' takes {} types", f.name, f.generics.len()));
        }
        let subst = self.subst.clone();
        f.generics.iter().zip(types).map(|(g, t)| Ok((g.name.clone(), self.l.inner_ty(self.line, t, &subst)?))).collect()
    }

    pub fn method_call(&mut self, x: &Expr, name: &str, args: &[Expr], want: Option<&Ty>) -> Res<Value> {
        let line = self.line;
        let awaited = std::mem::take(&mut self.awaited);
        let is_unchecked = name.starts_with("unchecked_");
        // Numbers without a type get theirs from the argument or the context.
        if let Some(op) = name.strip_prefix("wrapping_").or(name.strip_prefix("unchecked_")).and_then(|n| [("add", BinOp::Add), ("sub", BinOp::Sub), ("mul", BinOp::Mul)].into_iter().find(|(m, _)| *m == n)) {
            let [arg] = args else { return self.fail("this takes one argument") };
            // Methods look through references.
            let through = match &x.kind {
                Kind::Path(p, _) if p.len() == 1 => matches!(self.lookup(&p[0]), Some(Named::Local(l)) if self.f.locals[l].ty.is_ref()),
                _ => false,
            };
            let inner = Expr { line: x.line, kind: Kind::Unary(UnOp::Deref, Rc::new(x.clone())) };
            let ((a, b), ty) = self.same_type(if through { &inner } else { x }, arg, want)?;
            let Ty::Int(_) = ty else { return self.fail("this only works on integers") };
            if is_unchecked {
                self.needs_unsafe(name)?;
                // This faults if the result does not fit, so that has to be ruled out.
                return Ok((Operand::Copy(self.temp(ty.clone(), Rvalue::Bin(op.1, a, b)).into()), ty));
            }
            return Ok((Operand::Copy(self.temp(ty.clone(), Rvalue::Wrapping(op.1, a, b)).into()), ty));
        }
        if let ("get_unchecked" | "get_unchecked_mut", [i]) = (name, args) {
            self.needs_unsafe(name)?;
            let (place, ty) = self.element(x, i, false)?;
            let mutable = name.ends_with("mut");
            if mutable {
                self.check_mutable(&place)?;
            }
            if ty.is_ref() {
                return self.fail("references to references are not supported yet");
            }
            let ty = Ty::Ref(mutable, Rc::new(ty));
            let t = self.temp(ty.clone(), Rvalue::Ref(mutable, place));
            return Ok((self.used(t), ty));
        }
        if name == TAKE_OUT {
            let (place, ty) = self.place_of(x)?;
            let Ty::Box(of) = &ty else { unreachable!("this is a Box") };
            return Ok(self.act(Act::Take, vec![Operand::Move(place.local)], (**of).clone()));
        }
        let (place, ty) = self.dereferenced(x)?;
        self.line = line;
        match (&ty, name, args) {
            (Ty::Array(..) | Ty::Slice(_), "len", []) => return Ok((self.length(&place), Ty::Int(USIZE))),
            (Ty::Float(wide), "sqrt" | "abs" | "to_bits" | "is_nan", []) => {
                let a = Operand::Copy(place);
                return Ok(match name {
                    "sqrt" => self.compute(FloatOp::Sqrt, *wide, vec![a]),
                    "to_bits" => self.compute(FloatOp::Bits, *wide, vec![a]),
                    "abs" => self.with_sign(BinOp::BitAnd, a, *wide)?,
                    _ => {
                        let (same, _) = self.compute(FloatOp::Equal, *wide, vec![a.clone(), a]);
                        (Operand::Copy(self.temp(Ty::Bool, Rvalue::Un(UnOp::Not, same)).into()), Ty::Bool)
                    }
                });
            }
            (Ty::Thread(of), "join", []) => {
                let (thread, _) = self.read(place, ty.clone())?;
                let of = (**of).clone();
                let (result, _) = self.act(Act::Join, vec![thread], Ty::Box(Rc::new(of.clone())));
                return Ok(self.act(Act::Take, vec![result], of));
            }
            (Ty::Vec(_), "len", []) => return Ok((self.length(&place.then(Proj::Open)), Ty::Int(USIZE))),
            (Ty::Vec(of), "push", [x]) => {
                let (x, found) = self.expr(x, Some(of))?;
                let x = self.coerce(x, found, of)?;
                // It may come from the same Vec.
                let x = if matches!(&x, Operand::Copy(p) if !p.proj.is_empty()) { Operand::Copy(self.temp((**of).clone(), Rvalue::Use(x)).into()) } else { x };
                let to = self.lent(place, ty.clone())?;
                return Ok(self.act(Act::Push, vec![to, x], Ty::Unit));
            }
            (Ty::Vec(of), "remove_last", []) => {
                if self.l.checked {
                    let n = self.length(&place.then(Proj::Open));
                    let ok = self.temp(Ty::Bool, Rvalue::Bin(BinOp::Lt, Operand::Int(0, USIZE), n));
                    self.require(Operand::Copy(ok.into()));
                }
                let from = self.lent(place, ty.clone())?;
                return Ok(self.act(Act::Pop, vec![from], (**of).clone()));
            }
            (Ty::Vec(_), "pop", _) => return self.fail("a Vec has no 'pop' here; 'remove_last' gives the last element itself, and there has to be one"),
            _ => {}
        }
        let Some((i, f, found)) = self.find_method(&ty, name)? else {
            return self.fail(format!("{} has no method '{name}'", self.show(&ty)));
        };
        if f.params.first().is_none_or(|p| p.name != "self") {
            return self.fail(format!("'{name}' is not a method, call it with '::'"));
        }
        self.may_call(&f, awaited)?;
        let args = [Arg::Place(place, ty.clone())].into_iter().chain(args.iter().map(Arg::Expr)).collect();
        self.call_method(&i, &f, found, ty, args, want)
    }

    fn needs_unsafe(&self, name: &str) -> Res<()> {
        if self.is_unsafe { Ok(()) } else { self.fail(format!("'{name}' is unsafe, so it has to be inside of 'unsafe {{ }}'")) }
    }
    fn may_call(&self, f: &Function, awaited: bool) -> Res<()> {
        if f.is_unsafe {
            self.needs_unsafe(&f.name)?;
        }
        match (f.is_async, awaited) {
            (true, false) => self.fail(format!("nothing waits for '{}', so it would not run; write '.await' behind the call", f.name)),
            (false, true) => self.fail(format!("'{}' is not async, so there is nothing to wait for", f.name)),
            _ => Ok(()),
        }
    }
    /// An async function runs while it is waited for, and nothing else does meanwhile. So
    /// this is a call.
    pub fn wait_for(&mut self, f: &Expr, want: Option<&Ty>) -> Res<Value> {
        if !matches!(f.kind, Kind::Call(..) | Kind::Method(..)) {
            return self.fail("only a call of an async function can be waited for");
        }
        self.awaited = true;
        let out = self.expr(f, want)?;
        if std::mem::take(&mut self.awaited) { self.fail("only a call of an async function can be waited for") } else { Ok(out) }
    }

    /// A mutable reference for one call.
    fn lent(&mut self, place: Place, ty: Ty) -> Res<Operand> {
        self.check_mutable(&place)?;
        Ok(Operand::Move(self.temp(Ty::Ref(true, Rc::new(ty)), Rvalue::Ref(true, place))))
    }

    /// Starts a function in a thread. That is another function, which does the same but gets
    /// and gives a `Box`. So all that a thread has to pass on is an address.
    fn spawn(&mut self, f: &Expr, x: &Expr) -> Res<Value> {
        let known = if let Kind::Path(path, types) = &f.kind && let ([name], []) = (path.as_slice(), types.as_slice()) && self.lookup(name).is_none() { self.l.functions.get(name) } else { None };
        let Some(f) = known.cloned() else { return self.fail("a thread needs the name of a function first") };
        let name = &f.name;
        let [param] = f.params.as_slice() else { return self.fail(format!("a function for a thread takes one value, unlike '{name}'")) };
        if !f.generics.is_empty() {
            return self.fail(format!("'{name}' is generic, which functions for a thread cannot be yet"));
        }
        if f.is_async || f.is_unsafe {
            return self.fail(format!("'{name}' is async or unsafe, so it cannot be started in a thread"));
        }
        if f.promises.io {
            return self.fail(format!("'{name}' does input or output, and in a thread it would not be clear when"));
        }
        if !f.promises.total {
            return self.fail(format!("'{name}' has to be '#[total]' for a thread, or 'join' could wait forever"));
        }
        let line = f.line;
        let e = |kind: Kind| Expr { line, kind };
        let boxed = |t: &TyExpr| TyExpr::Name("Box".into(), vec![t.clone()]);
        let value = e(Kind::Method(Rc::new(e(Kind::Path(vec![param.name.clone()], vec![]))), TAKE_OUT.into(), vec![]));
        let call = e(Kind::Call(Rc::new(e(Kind::Path(vec![name.clone()], vec![]))), vec![value]));
        let body = e(Kind::Call(Rc::new(e(Kind::Path(vec!["Box".into(), "new".into()], vec![]))), vec![call]));
        let apart = Function {
            name: format!("{name} in a thread"),
            params: vec![Param { name: param.name.clone(), mutable: false, ty: boxed(&param.ty) }],
            ret: boxed(&f.ret),
            body: Some(Block { stmts: vec![], last: Some(Rc::new(body)) }),
            // A `Box` has the value of what it holds, so the contract stays as it is.
            ..(*f).clone()
        };
        let of = self.l.ty(self.line, &param.ty, &Subst::new())?;
        let (x, ty) = self.expr(x, Some(&of))?;
        let x = self.coerce(x, ty, &of)?;
        let (x, _) = self.act(Act::New, vec![x], Ty::Box(Rc::new(of)));
        let id = self.l.instance(&apart.name.clone(), Rc::new(apart), Subst::new(), &[])?;
        self.l.module.program.functions[id].in_thread = true;
        self.emit(id, vec![x])
    }

    fn new_on_heap(&mut self, of: &str, name: &str, args: Vec<Arg>, want: Option<&Ty>) -> Res<Value> {
        let line = self.line;
        match (of, name, args.as_slice(), want) {
            ("Box", "new", [Arg::Expr(x)], _) => {
                let want = if let Some(Ty::Box(t)) = want { Some((**t).clone()) } else { None };
                let (x, mut ty) = self.expr(x, want.as_ref())?;
                let x = if let Some(want) = want {
                    let x = self.coerce(x, ty, &want)?;
                    ty = want;
                    x
                } else {
                    x
                };
                if ty.is_mut_ref() {
                    return self.fail("mutable references inside other types are not supported");
                }
                let ty = self.l.on_heap(line, "Box", ty);
                Ok(self.act(Act::New, vec![x], ty))
            }
            ("Vec", "new", [], Some(Ty::Vec(t))) => {
                let ty = Ty::Vec(t.clone());
                let v = self.temp(ty.clone(), Rvalue::Empty((**t).clone()));
                Ok((Operand::Move(v), ty))
            }
            ("Vec", "new", [], _) => self.fail("it is not clear what this Vec is of; give its variable a type"),
            _ => self.fail(format!("{of} has no function '{name}' that takes this")),
        }
    }

    /// Uses up a value. For a `Box` or a `Vec`, its memory can be used again.
    fn drop_value(&mut self, x: &Expr) -> Res<Value> {
        let (x, ty) = self.expr(x, None)?;
        match &ty {
            Ty::Box(of) if self.l.module.program.is_droppable(of) => drop(self.act(Act::Take, vec![x], (**of).clone())),
            Ty::Box(_) => return self.fail(format!("what is in this {} may not be forgotten; take it out with '*'", self.show(&ty))),
            Ty::Vec(_) => drop(self.act(Act::Free, vec![x], Ty::Unit)),
            _ => drop(self.temp(ty.clone(), Rvalue::Use(x))),
        }
        Ok((Operand::Unit, Ty::Unit))
    }

    fn replace(&mut self, to: &Expr, x: &Expr) -> Res<Value> {
        let (to, ty) = self.expr(to, None)?;
        let Ty::Ref(true, of) = &ty else { return self.fail("'replace' takes a mutable reference first") };
        if let Ty::Slice(_) = **of {
            return self.fail("'replace' only works on whole values");
        }
        let (x, found) = self.expr(x, Some(of))?;
        let x = self.coerce(x, found, of)?;
        let to = self.lend(to, &ty)?;
        Ok(self.act(Act::Replace, vec![to, x], (**of).clone()))
    }

    fn find_method(&mut self, own: &Ty, name: &str) -> Res<Option<Found>> {
        let mut hits = vec![];
        for i in self.l.impls.clone() {
            let Some(f) = i.functions.iter().find(|f| f.name == name) else { continue };
            let names: Vec<String> = i.generics.iter().map(|g| g.name.clone()).collect();
            let mut found = Subst::new();
            self.l.unify(&i.target, own, &names, &mut found);
            if names.iter().all(|n| found.contains_key(n)) && self.l.ty(i.line, &i.target, &found)? == *own {
                hits.push((i.clone(), f.clone(), found));
            }
        }
        if hits.len() > 1 {
            return self.fail(format!("{} has more than one '{name}'", self.show(own)));
        }
        Ok(hits.pop())
    }

    fn call_method(&mut self, i: &Impl, f: &Rc<Function>, mut found: Subst, own: Ty, args: Vec<Arg>, want: Option<&Ty>) -> Res<Value> {
        found.insert("Self".into(), own.clone());
        let args = self.arguments(f, args, &mut found, want)?;
        let types = i.generics.iter().map(|g| found[&g.name].clone()).collect();
        let id = self.l.method(f, i, found, own, types)?;
        self.emit(id, args)
    }

    /// Works out the arguments, and the types that the call does not name.
    fn arguments(&mut self, f: &Function, args: Vec<Arg>, found: &mut Subst, want: Option<&Ty>) -> Res<Vec<Operand>> {
        let line = self.line;
        if args.len() != f.params.len() {
            return self.fail(format!("'{}' takes {} arguments, not {}", f.name, f.params.len(), args.len()));
        }
        let names: Vec<String> = f.generics.iter().map(|g| g.name.clone()).collect();
        if let Some(want) = want {
            self.l.unify(&f.ret, want, &names, found);
        }
        let mut values = vec![];
        for (k, (arg, p)) in args.iter().zip(&f.params).enumerate() {
            let known = |found: &Subst| names.iter().all(|n| found.contains_key(n) || !mentions(&p.ty, n));
            let want = if known(found) { Some(self.l.ty(line, &p.ty, found)?) } else { None };
            let (v, ty) = match arg {
                Arg::Expr(e) => self.expr(e, want.as_ref())?,
                Arg::Place(place, ty) => self.receiver(place, ty, &p.ty)?,
            };
            self.line = line;
            self.l.unify(&p.ty, &ty, &names, found);
            if !known(found) {
                return self.fail(format!("it is not clear which types '{}' is called with", f.name));
            }
            let want = self.l.ty(line, &p.ty, found)?;
            let v = self.lend(v, &ty)?;
            let v = self.coerce(v, ty, &want)?;
            let later: Vec<Expr> = args[k + 1..].iter().filter_map(|a| if let Arg::Expr(e) = a { Some((*e).clone()) } else { None }).collect();
            values.push(self.settled_before(v, &want, &later));
        }
        for g in &f.generics {
            let Some(ty) = found.get(&g.name).cloned() else { return self.fail(format!("it is not clear what '{}' is here", g.name)) };
            if ty.is_mut_ref() {
                return self.fail(format!("'{}' cannot be a mutable reference", g.name));
            }
            for b in &g.bounds {
                let ok = match b.as_str() {
                    "Copy" => self.is_copy(&ty),
                    "Drop" => self.l.module.program.is_droppable(&ty),
                    "Fn" => matches!(&ty, Ty::Adt(id) if self.l.closures.contains_key(id)),
                    b if self.l.traits.contains_key(b) => {
                        let mut hit = false;
                        for i in self.l.impls.clone().iter().filter(|i| i.of.as_deref() == Some(b)) {
                            let names: Vec<String> = i.generics.iter().map(|g| g.name.clone()).collect();
                            let mut s = Subst::new();
                            self.l.unify(&i.target, &ty, &names, &mut s);
                            hit |= names.iter().all(|n| s.contains_key(n)) && self.l.ty(i.line, &i.target, &s)? == ty;
                        }
                        hit
                    }
                    b => return err(f.line, format!("unknown trait '{b}'")),
                };
                if !ok {
                    return self.fail(format!("{} is not {b}", self.show(&ty)));
                }
            }
        }
        Ok(values)
    }

    /// The value before the dot, in the form the method takes it.
    fn receiver(&mut self, place: &Place, ty: &Ty, param: &TyExpr) -> Res<Value> {
        let TyExpr::Ref(m, _) = param else { return self.read(place.clone(), ty.clone()) };
        let root = &self.f.locals[place.local];
        if *m && !place.proj.contains(&Proj::Deref) && !root.mutable {
            return self.fail(format!("'{}' has to be declared with 'mut' to change it", root.name));
        }
        let ty = Ty::Ref(*m, Rc::new(ty.clone()));
        let t = self.temp(ty.clone(), Rvalue::Ref(*m, place.clone()));
        Ok((self.used(t), ty))
    }

    /// A mutable reference in a variable is lent to a call, not given away.
    pub fn lend(&mut self, v: Operand, ty: &Ty) -> Res<Operand> {
        match v {
            Operand::Move(l) if ty.is_mut_ref() && !self.f.locals[l].name.is_empty() => {
                Ok(Operand::Move(self.temp(ty.clone(), Rvalue::Ref(true, Place::from(l).then(Proj::Deref)))))
            }
            v => Ok(v),
        }
    }

    fn emit(&mut self, function: usize, args: Vec<Operand>) -> Res<Value> {
        let f = &self.l.module.program.functions[function];
        let ty = match &f.locals[0].ty {
            Ty::Box(of) if f.in_thread => Ty::Thread(of.clone()),
            ty => ty.clone(),
        };
        let to = self.local("", ty.clone(), true);
        let next = self.new_block();
        self.end(End::Call { function, args, to, next });
        self.go_on_in(next);
        Ok((self.used(to), ty))
    }

    /// Makes a struct, or an enum if there is a variant.
    pub fn build(&mut self, name: &str, variant: Option<&str>, types: &[TyExpr], args: &[(String, &Expr)], want: Option<&Ty>) -> Res<Value> {
        let line = self.line;
        let subst = self.subst.clone();
        let Some(of) = self.enum_named(name) else { return self.fail(format!("unknown type '{name}'")) };
        let def = self.l.module.types[&of].clone();
        let Some(v) = def.variants.iter().position(|(v, _)| variant.is_none_or(|w| w == v)).filter(|_| def.is_enum == variant.is_some()) else {
            return self.fail(format!("'{of}' cannot be made like this"));
        };
        let fields = &def.variants[v].1;
        if let Some((f, _)) = args.iter().enumerate().find(|(i, (f, _))| fields.iter().all(|g| g.0 != *f) || args[..*i].iter().any(|a| a.0 == *f)).map(|a| a.1) {
            return self.fail(format!("there is no place for '{f}' here"));
        }
        if let Some((f, _)) = fields.iter().find(|(f, _)| args.iter().all(|a| a.0 != *f)) {
            return self.fail(format!("'{f}' is missing"));
        }
        let names: Vec<String> = def.generics.iter().map(|g| g.name.clone()).collect();
        let mut found = Subst::new();
        for (g, t) in names.iter().zip(types) {
            found.insert(g.clone(), self.l.inner_ty(line, t, &subst)?);
        }
        let known = match (subst.get(name), want) {
            (Some(Ty::Adt(id)), _) => Some(*id),
            (_, Some(Ty::Adt(id))) if found.is_empty() && self.adt_key(*id).0 == of => Some(*id),
            _ => None,
        };
        if let Some(id) = known {
            found.extend(names.iter().cloned().zip(self.adt_key(id).1));
        }
        let mut values = vec![None; fields.len()];
        for (k, (f, e)) in args.iter().enumerate() {
            let i = fields.iter().position(|g| g.0 == *f).unwrap();
            let t = &fields[i].1;
            let ready = |found: &Subst| names.iter().all(|n| found.contains_key(n) || !mentions(t, n));
            let want = if ready(&found) { Some(self.l.ty(line, t, &found)?) } else { None };
            let (x, ty) = self.expr(e, want.as_ref())?;
            self.line = line;
            self.l.unify(t, &ty, &names, &mut found);
            if !ready(&found) {
                return self.fail(format!("it is not clear which '{of}' this is"));
            }
            let want = self.l.inner_ty(line, t, &found)?;
            let x = self.coerce(x, ty, &want)?;
            let later: Vec<Expr> = args[k + 1..].iter().map(|a| a.1.clone()).collect();
            values[i] = Some(self.settled_before(x, &want, &later));
        }
        let Some(types) = names.iter().map(|n| found.get(n).cloned()).collect::<Option<Vec<_>>>() else {
            return self.fail(format!("it is not clear which '{of}' this is"));
        };
        let ty = Ty::Adt(self.l.adt(line, &of, types)?);
        let Ty::Adt(id) = ty else { unreachable!() };
        let t = self.temp(ty.clone(), Rvalue::Aggregate(id, v as u32, values.into_iter().flatten().collect()));
        Ok((self.used(t), ty))
    }

    /// A closure is a struct with the values it uses, and a function that takes them
    /// as its first parameters.
    pub fn closure(&mut self, c: &Closure) -> Res<Value> {
        let mut names = vec![];
        c.body.names(&mut names);
        c.contract.requires.iter().chain(&c.contract.ensures).for_each(|e| e.names(&mut names));
        let (mut subst, mut params, mut fields, mut values) = (self.subst.clone(), vec![], vec![], vec![]);
        for n in names {
            let Some(Named::Local(l)) = self.lookup(&n).filter(|_| c.params.iter().all(|p| p.name != n)) else { continue };
            let ty = self.f.locals[l].ty.clone();
            if !self.is_copy(&ty) {
                return self.fail(format!("closures only capture values that are Copy so far, which '{n}' is not"));
            }
            let alias = format!("type of {n}");
            subst.insert(alias.clone(), ty.clone());
            params.push(Param { name: n.clone(), mutable: false, ty: TyExpr::Name(alias, vec![]) });
            fields.push((n, ty));
            values.push(Operand::Copy(l.into()));
        }
        params.extend(c.params.iter().cloned());
        let id = self.l.module.program.adts.len() as u32;
        let name = format!("{}::closure{id}", self.f.name);
        let has_refs = fields.iter().any(|f| self.l.module.program.has_refs(&f.1));
        self.l.module.program.adts.push(Adt { name: name.clone(), is_enum: false, variants: vec![(name.clone(), fields)], copy: true, droppable: true, has_refs, invariants: vec![] });
        let ret = match &c.ret {
            Some(t) => t.clone(),
            None => {
                let ty = self.result_of(c)?;
                subst.insert("type of the result".into(), ty);
                TyExpr::Name("type of the result".into(), vec![])
            }
        };
        let body = Block { stmts: vec![], last: Some(Rc::new(c.body.clone())) };
        let f = Function {
            line: self.line,
            name: name.clone(),
            generics: vec![],
            params,
            ret,
            contract: c.contract.clone(),
            // Input and output have to be in a function that says so.
            promises: Promises { io: false, ..self.f.promises },
            is_unsafe: false,
            is_async: false,
            body: Some(body),
        };
        let function = self.l.instance(&name, Rc::new(f), subst, &[])?;
        self.l.closures.insert(id, function);
        let ty = Ty::Adt(id);
        let t = self.temp(ty.clone(), Rvalue::Aggregate(id, 0, values));
        Ok((self.used(t), ty))
    }

    /// The type of a closure's body, found by translating it here and forgetting that.
    fn result_of(&mut self, c: &Closure) -> Res<Ty> {
        let before = (self.f.clone(), self.guessed.clone(), self.cur, self.dead);
        self.open();
        for p in &c.params {
            let subst = self.subst.clone();
            let ty = self.l.ty(self.line, &p.ty, &subst)?;
            let l = self.local(&p.name, ty, true);
            self.bind(&p.name, Named::Local(l));
        }
        let (_, ty) = self.expr(&c.body, None)?;
        self.scopes.pop();
        (self.f, self.guessed, self.cur, self.dead) = before;
        Ok(ty)
    }

    fn call_closure(&mut self, l: usize, args: Vec<Arg>) -> Res<Value> {
        let function = match self.f.locals[l].ty {
            Ty::Adt(id) => self.l.closures.get(&id).copied(),
            _ => None,
        };
        let Some(function) = function else { return self.fail(format!("'{}' is not a function", self.f.locals[l].name)) };
        let f = self.l.module.program.functions[function].clone();
        let captured = f.params - args.len().min(f.params);
        let Ty::Adt(id) = self.f.locals[l].ty else { unreachable!() };
        if self.l.module.program.adts[id as usize].variants[0].1.len() != captured {
            return self.fail("wrong number of arguments");
        }
        let captured: Vec<Ty> = f.param_locals().take(captured).map(|p| f.locals[p].ty.clone()).collect();
        let mut values = vec![];
        for (i, ty) in captured.iter().enumerate() {
            values.push(self.read(Place::from(l).then(Proj::Field(0, i as u32)), ty.clone())?.0);
        }
        for (k, arg) in args.iter().enumerate() {
            let Arg::Expr(e) = arg else { unreachable!() };
            let want = f.locals[1 + captured.len() + k].ty.clone();
            let (v, ty) = self.expr(e, Some(&want))?;
            let v = self.lend(v, &ty)?;
            let v = self.coerce(v, ty, &want)?;
            let later: Vec<Expr> = args[k + 1..].iter().filter_map(|a| if let Arg::Expr(e) = a { Some((*e).clone()) } else { None }).collect();
            values.push(self.settled_before(v, &want, &later));
        }
        self.emit(function, values)
    }
}

fn mentions(t: &TyExpr, name: &str) -> bool {
    match t {
        TyExpr::Name(n, args) => n == name || args.iter().any(|a| mentions(a, name)),
        TyExpr::Ref(_, t) | TyExpr::Slice(t) | TyExpr::Array(t, _) => mentions(t, name),
        TyExpr::Unit | TyExpr::Never => false,
    }
}
