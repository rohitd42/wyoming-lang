//! Expressions, except for calls.

use super::body::Cx;
use super::matching::Joined;
use super::*;
use crate::float::{self, FloatOp};
use crate::mir::{Act, End, I32, I64, Named, Operand, Place, Proj, Rvalue, U8, U64, USIZE};
use crate::syntax::BinOp;

/// Whether evaluating this changes nothing and cannot panic, so that it does not matter
/// if it happens a bit early or late.
fn is_simple(e: &Expr) -> bool {
    match &e.kind {
        Kind::Int(..) | Kind::Float(..) | Kind::Bool(_) | Kind::Bytes(_) | Kind::Path(..) => true,
        Kind::Field(a, _) | Kind::Unary(UnOp::Deref, a) | Kind::Ref(_, a) => is_simple(a),
        _ => false,
    }
}
pub fn is_literal(e: &Expr) -> bool {
    match &e.kind {
        Kind::Int(_, None) | Kind::Float(_, None) => true,
        Kind::Unary(UnOp::Neg | UnOp::Not, a) => is_literal(a),
        Kind::Binary(_, a, b) => is_literal(a) && is_literal(b),
        _ => false,
    }
}

type Value = (Operand, Ty);

impl Cx<'_> {
    pub fn expr(&mut self, e: &Expr, want: Option<&Ty>) -> Res<Value> {
        self.line = e.line;
        let unit = Ok((Operand::Unit, Ty::Unit));
        match &e.kind {
            Kind::Int(n, suffix) => {
                let ty = match (suffix, want) {
                    (Some(s), _) => IntTy::named(s).map_or_else(|| self.fail(format!("unknown type '{s}'")), Ok)?,
                    (None, Some(Ty::Int(t))) => *t,
                    _ => I32,
                };
                if ty.holds(*n) { Ok((Operand::Int(*n, ty), Ty::Int(ty))) } else { self.fail(format!("{n} does not fit into {ty}")) }
            }
            Kind::Float(text, suffix) => {
                let wide = match (suffix, want) {
                    (Some(s), _) => s == "f64",
                    (None, Some(Ty::Float(wide))) => *wide,
                    _ => true,
                };
                let Some(bits) = float::parse(text, wide) else { return self.fail(format!("{text} is not a number")) };
                Ok((Operand::Float(bits, wide), Ty::Float(wide)))
            }
            Kind::Bool(b) => Ok((Operand::Bool(*b), Ty::Bool)),
            Kind::Bytes(b) => {
                let ty = Ty::Ref(false, Rc::new(Ty::Slice(Rc::new(Ty::Int(U8)))));
                let t = self.temp(ty.clone(), Rvalue::Bytes(b.as_slice().into()));
                Ok((self.used(t), ty))
            }
            Kind::Path(p, _) if p.len() == 1 && self.lookup(&p[0]).is_none() => match self.l.module.consts.get(&p[0]) {
                Some((n, ty)) => Ok((Operand::Int(*n, *ty), Ty::Int(*ty))),
                None => self.fail(format!("unknown name '{}'", p[0])),
            },
            Kind::Path(p, types) if p.len() == 2 => self.build(&p[0], Some(&p[1]), types, &[], want),
            Kind::Path(p, _) if p.len() > 2 => self.fail("this path is too long"),
            Kind::Path(..) | Kind::Field(..) | Kind::Index(..) | Kind::Unary(UnOp::Deref, _) => {
                let (place, ty) = self.place_of(e)?;
                self.read(place, ty)
            }
            Kind::Call(f, args) => self.call(f, args, want),
            Kind::Method(x, name, args) => self.method_call(x, name, args, want),
            Kind::Range(..) => self.fail("a part of a slice needs a '&' or '&mut' in front"),
            Kind::Unary(UnOp::Neg, a) => {
                let (a, ty) = self.expr(a, want)?;
                match ty {
                    Ty::Int(t) if t.signed => self.arithmetic(BinOp::Sub, Operand::Int(0, t), a, t),
                    Ty::Float(wide) => self.with_sign(BinOp::BitXor, a, wide),
                    _ => self.fail("only floats and signed integers can be negated"),
                }
            }
            Kind::Unary(op, a) => {
                let (a, ty) = self.expr(a, want)?;
                match ty {
                    Ty::Int(_) | Ty::Bool => Ok((Operand::Copy(self.temp(ty.clone(), Rvalue::Un(*op, a)).into()), ty)),
                    _ => self.fail(format!("'!' does not work on {}", self.show(&ty))),
                }
            }
            Kind::Binary(op, a, b) => self.binary(*op, a, b, want),
            Kind::Ref(m, a) => self.reference(*m, a, want),
            Kind::Cast(a, to) => {
                let subst = self.subst.clone();
                let to = self.l.ty(e.line, to, &subst)?;
                let (a, ty) = self.expr(a, None)?;
                if matches!((&ty, &to), (Ty::Float(_), _) | (_, Ty::Float(_))) {
                    return self.cast_float(a, &ty, &to);
                }
                let Ty::Int(to) = to else { return self.fail("'as' only makes numbers") };
                if !matches!(ty, Ty::Int(_) | Ty::Bool) {
                    return self.fail(format!("'as' does not work on {}", self.show(&ty)));
                }
                Ok((Operand::Copy(self.temp(Ty::Int(to), Rvalue::Cast(a, to)).into()), Ty::Int(to)))
            }
            Kind::Assign(to, value) => {
                // The type of the target helps, but the value is computed first.
                let hint = self.type_hint(to);
                let (value, ty, place, want) = self.both_sides(to, value, hint)?;
                if want != ty {
                    self.guess_again(&Operand::Copy(place.clone()), &ty);
                }
                let value = self.coerce(value, ty, &want)?;
                self.assign(place, Rvalue::Use(value));
                unit
            }
            Kind::AssignOp(op, to, value) => {
                let hint = self.type_hint(to);
                let (value, ty, place, want) = self.both_sides(to, value, hint)?;
                let int = match want {
                    Ty::Int(int) => int,
                    Ty::Float(wide) => {
                        let value = self.coerce(value, ty, &want)?;
                        let (r, _) = self.float(*op, Operand::Copy(place.clone()), value, wide)?;
                        self.assign(place, Rvalue::Use(r));
                        return unit;
                    }
                    _ => return self.fail("this only works on numbers"),
                };
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                if want != ty && !shift {
                    self.guess_again(&Operand::Copy(place.clone()), &ty);
                }
                let value = if shift { value } else { self.coerce(value, ty, &want)? };
                let (r, _) = self.arithmetic(*op, Operand::Copy(place.clone()), value, int)?;
                self.assign(place, Rvalue::Use(r));
                unit
            }
            Kind::Block(b) => self.block(b, want),
            Kind::Unsafe(b) => {
                let before = std::mem::replace(&mut self.is_unsafe, true);
                let out = self.block(b, want);
                self.is_unsafe = before;
                out
            }
            Kind::Await(f) if self.is_async => self.wait_for(f, want),
            Kind::Await(_) => self.fail("only async functions can 'await'; elsewhere there is 'block_on'"),
            Kind::If(c, yes, no) => {
                let c = self.condition(c)?;
                let mut out = Joined::new(self, if no.is_some() { want } else { Some(&Ty::Unit) });
                let (a, b) = (self.new_block(), self.new_block());
                self.branch(c, a, b);
                self.go_on_in(a);
                let v = self.block(yes, out.want.clone().as_ref())?;
                out.add(self, v)?;
                self.end(End::Goto(out.next));
                self.go_on_in(b);
                let v = match no {
                    Some(no) => self.expr(no, out.want.clone().as_ref())?,
                    None => (Operand::Unit, Ty::Unit),
                };
                out.add(self, v)?;
                self.end(End::Goto(out.next));
                self.go_on_in(out.next);
                Ok(out.finish(self))
            }
            Kind::While(c, spec, body) => self.while_loop(Some(c), spec, body).and(unit),
            Kind::Loop(spec, body) => self.while_loop(None, spec, body).and(unit),
            Kind::For(name, from, to, spec, body) => self.for_loop(name, from, to, spec, body).and(unit),
            Kind::Match(value, arms) => self.match_expr(value, arms, want),
            Kind::Return(value) => {
                let ret = self.f.locals[0].ty.clone();
                let (value, ty) = match value {
                    Some(v) => self.expr(v, Some(&ret))?,
                    None => (Operand::Unit, Ty::Unit),
                };
                let value = self.coerce(value, ty, &ret)?;
                self.leave(value);
                unit
            }
            Kind::Break => self.jump(true).and(unit),
            Kind::Continue => self.jump(false).and(unit),
            Kind::Struct(name, types, fields) => {
                let args: Vec<(String, &Expr)> = fields.iter().map(|(n, e)| (n.clone(), e)).collect();
                self.build(name, None, types, &args, want)
            }
            Kind::Array(items) => {
                let mut of = if let Some(Ty::Array(t, _)) = want { Some((**t).clone()) } else { None };
                let mut out = vec![];
                for (i, item) in items.iter().enumerate() {
                    let (v, ty) = self.expr(item, of.as_ref())?;
                    let want = of.get_or_insert(ty.clone()).clone();
                    let v = self.coerce(v, ty, &want)?;
                    out.push(self.settled_before(v, &want, &items[i + 1..]));
                }
                let Some(of) = of else { return self.fail("an empty array needs a type") };
                if of.is_mut_ref() {
                    return self.fail("mutable references inside other types are not supported");
                }
                let ty = Ty::Array(Rc::new(of.clone()), items.len() as u64);
                let t = self.temp(ty.clone(), Rvalue::Array(of, out));
                Ok((self.used(t), ty))
            }
            Kind::Repeat(x, n) => {
                let of = if let Some(Ty::Array(t, _)) = want { Some((**t).clone()) } else { None };
                let (x, ty) = self.expr(x, of.as_ref())?;
                let n = self.l.constant(n)?;
                if !self.is_copy(&ty) || ty.is_ref() || !(0..=1 << 32).contains(&n) {
                    return self.fail("only a Copy value can be repeated, a constant number of times");
                }
                let array = Ty::Array(Rc::new(ty), n as u64);
                let t = self.temp(array.clone(), Rvalue::Repeat(x, n as u64));
                Ok((self.used(t), array))
            }
            Kind::Panic => {
                self.end(End::Panic);
                unit
            }
            Kind::Assert(c) => {
                let c = self.condition(c)?;
                self.require(c);
                unit
            }
            Kind::Print(x) => {
                let bytes = Ty::Ref(false, Rc::new(Ty::Slice(Rc::new(Ty::Int(U8)))));
                let (x, ty) = self.expr(x, Some(&bytes))?;
                let x = self.coerce(x, ty, &bytes)?;
                let next = self.new_block();
                self.end(End::Print(x, next));
                self.go_on_in(next);
                unit
            }
            Kind::Read(x) => {
                let bytes = Ty::Ref(true, Rc::new(Ty::Slice(Rc::new(Ty::Int(U8)))));
                let (x, ty) = self.expr(x, Some(&bytes))?;
                let x = self.lend(x, &ty)?;
                let x = self.coerce(x, ty, &bytes)?;
                Ok(self.act(Act::Read, vec![x], Ty::Int(USIZE)))
            }
            Kind::Closure(c) => self.closure(c),
            Kind::Forall(..) | Kind::Exists(..) | Kind::Is(..) => self.fail("this only makes sense in contracts and proofs"),
        }
    }

    /// The value of an assignment and its target.
    fn both_sides(&mut self, to: &Expr, value: &Expr, hint: Option<Ty>) -> Res<(Operand, Ty, Place, Ty)> {
        if hint.is_none() && is_literal(value) {
            // A plain number does not care when it is computed, but needs a type.
            let (place, want) = self.writable(to)?;
            let (value, ty) = self.expr(value, Some(&want))?;
            return Ok((value, ty, place, want));
        }
        let (value, ty) = self.expr(value, hint.as_ref())?;
        let value = self.settled(value, &ty, to);
        let (place, want) = self.writable(to)?;
        Ok((value, ty, place, want))
    }

    pub fn act(&mut self, act: Act, args: Vec<Operand>, ty: Ty) -> Value {
        let to = self.local("", ty.clone(), true);
        let next = self.new_block();
        self.end(End::Act { act, args, to, next });
        self.go_on_in(next);
        (self.used(to), ty)
    }

    pub fn condition(&mut self, c: &Expr) -> Res<Operand> {
        let (c, ty) = self.expr(c, Some(&Ty::Bool))?;
        self.coerce(c, ty, &Ty::Bool)
    }

    /// The type of a variable, if this is one.
    fn type_hint(&self, e: &Expr) -> Option<Ty> {
        match &e.kind {
            Kind::Path(p, _) if p.len() == 1 => match self.lookup(&p[0])? {
                Named::Local(l) => Some(self.f.locals[l].ty.clone()),
                Named::Ghost(_) => None,
            },
            Kind::Unary(UnOp::Deref, a) => self.type_hint(a).map(|t| if let Ty::Box(t) = t { (*t).clone() } else { t.target().clone() }),
            Kind::Index(a, _) => match self.type_hint(a)?.target() {
                Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => Some((**t).clone()),
                _ => None,
            },
            Kind::Field(a, name) => {
                let Ty::Adt(id) = *self.type_hint(a)?.target() else { return None };
                self.l.module.program.adts[id as usize].variants[0].1.iter().find(|f| f.0 == *name).map(|f| f.1.clone())
            }
            _ => None,
        }
    }

    /// The value as it is now, if working out `later` could change it.
    fn settled(&mut self, v: Operand, ty: &Ty, later: &Expr) -> Operand {
        if is_simple(later) || !matches!(v, Operand::Copy(_) | Operand::Move(_)) {
            return v;
        }
        let t = self.temp(ty.clone(), Rvalue::Use(v));
        self.used(t)
    }
    pub fn settled_before(&mut self, v: Operand, ty: &Ty, later: &[Expr]) -> Operand {
        later.iter().find(|e| !is_simple(e)).map_or(v.clone(), |e| self.settled(v, ty, e))
    }

    /// The value of a place, which is empty afterwards if the type is not Copy.
    pub fn read(&mut self, place: Place, ty: Ty) -> Res<Value> {
        let place = if ty.is_ref() { self.direct(place, &ty) } else { self.taken(place, &ty) };
        if self.is_copy(&ty) {
            Ok((Operand::Copy(place), ty))
        } else if place.proj.is_empty() {
            Ok((Operand::Move(place.local), ty))
        } else {
            self.fail(format!("a {} cannot be moved out of here; use a reference, or take the whole value apart", self.show(&ty)))
        }
    }

    /// Moving out of a `Box` uses it up.
    pub fn taken(&mut self, place: Place, ty: &Ty) -> Place {
        let whole = place.proj == [Proj::Open] && matches!(self.f.locals[place.local].ty, Ty::Box(_));
        if !whole || self.is_copy(ty) {
            return place;
        }
        let to = self.act(Act::Take, vec![Operand::Move(place.local)], ty.clone());
        self.taken_place(to.0)
    }
    fn taken_place(&self, o: Operand) -> Place {
        if let Operand::Move(l) = o { l.into() } else { unreachable!("this is not Copy") }
    }

    /// References inside of other values are copied to a local before they are used.
    pub fn direct(&mut self, place: Place, ty: &Ty) -> Place {
        if place.proj.is_empty() { place } else { self.temp(ty.clone(), Rvalue::Use(Operand::Copy(place))).into() }
    }

    /// The place an expression names, or a new one with its value.
    pub fn place_of(&mut self, e: &Expr) -> Res<(Place, Ty)> {
        self.line = e.line;
        match &e.kind {
            Kind::Path(p, _) if p.len() == 1 => match self.lookup(&p[0]) {
                Some(Named::Local(l)) => return Ok((l.into(), self.f.locals[l].ty.clone())),
                Some(Named::Ghost(_)) => return self.fail(format!("'{}' only exists in proofs", p[0])),
                None => {}
            },
            Kind::Unary(UnOp::Deref, a) => {
                let (p, ty) = self.place_of(a)?;
                if let Ty::Box(t) = &ty {
                    return Ok((p.then(Proj::Open), (**t).clone()));
                }
                let Ty::Ref(_, t) = &ty else { return self.fail(format!("a {} is not a reference", self.show(&ty))) };
                return Ok((self.direct(p, &ty).then(Proj::Deref), (**t).clone()));
            }
            Kind::Field(a, name) => {
                let (p, ty) = self.dereferenced(a)?;
                let Ty::Adt(id) = ty else { return self.fail(format!("a {} has no fields", self.show(&ty))) };
                let adt = &self.l.module.program.adts[id as usize];
                let Some(i) = adt.variants[0].1.iter().position(|f| f.0 == *name).filter(|_| !adt.is_enum) else {
                    return self.fail(format!("{} has no field '{name}'", adt.name));
                };
                let ty = adt.variants[0].1[i].1.clone();
                return Ok((p.then(Proj::Field(0, i as u32)), ty));
            }
            Kind::Index(a, i) => {
                return self.element(a, i, self.l.checked);
            }
            _ => {}
        }
        let (v, ty) = self.expr(e, None)?;
        if let Operand::Move(l) = v {
            return Ok((l.into(), ty));
        }
        Ok((self.temp(ty.clone(), Rvalue::Use(v)).into(), ty))
    }
    /// One element. If there is no test, it has to be proven that it is there.
    pub fn element(&mut self, a: &Expr, i: &Expr, test: bool) -> Res<(Place, Ty)> {
        let (p, ty) = self.elements(a)?;
                let (Ty::Array(of, _) | Ty::Slice(of)) = &ty else { return self.fail(format!("a {} has no elements", self.show(&ty))) };
                let size = Ty::Int(USIZE);
                let (i, ity) = self.expr(i, Some(&size))?;
                let i = self.coerce(i, ity, &size)?;
                let i = self.temp(size, Rvalue::Use(i));
                if test {
                    let n = self.length(&p);
                    let ok = self.temp(Ty::Bool, Rvalue::Bin(BinOp::Lt, Operand::Copy(i.into()), n));
                    self.require(Operand::Copy(ok.into()));
                }
        Ok((p.then(Proj::Index(i)), (**of).clone()))
    }

    /// The same, but if it is a reference or a `Box` then what is there.
    pub fn dereferenced(&mut self, e: &Expr) -> Res<(Place, Ty)> {
        let (mut p, mut ty) = self.place_of(e)?;
        if let Ty::Ref(_, t) = &ty {
            (p, ty) = (self.direct(p, &ty).then(Proj::Deref), (**t).clone());
        }
        while let Ty::Box(t) = &ty {
            (p, ty) = (p.then(Proj::Open), (**t).clone());
        }
        Ok((p, ty))
    }
    /// The same, and the elements of a `Vec`.
    fn elements(&mut self, e: &Expr) -> Res<(Place, Ty)> {
        let (p, ty) = self.dereferenced(e)?;
        Ok(if let Ty::Vec(t) = &ty { (p.then(Proj::Open), Ty::Slice(t.clone())) } else { (p, ty) })
    }

    fn writable(&mut self, e: &Expr) -> Res<(Place, Ty)> {
        if !matches!(e.kind, Kind::Path(..) | Kind::Field(..) | Kind::Index(..) | Kind::Unary(UnOp::Deref, _)) {
            return self.fail("this cannot be assigned to");
        }
        let (p, ty) = self.place_of(e)?;
        self.check_mutable(&p)?;
        Ok((p, ty))
    }
    /// Fields of types with an invariant only change together.
    pub fn check_mutable(&self, p: &Place) -> Res<()> {
        let decl = &self.f.locals[p.local];
        if !p.proj.contains(&Proj::Deref) && !decl.mutable {
            return self.fail(format!("'{}' has to be declared with 'mut' to change it", decl.name));
        }
        let mut ty = decl.ty.clone();
        for step in &p.proj {
            if let Ty::Adt(id) = ty && !self.l.module.program.adts[id as usize].invariants.is_empty() {
                return self.fail("a type with an invariant cannot change in parts; assign a whole new value");
            }
            ty = self.l.module.program.project(&ty, step);
        }
        Ok(())
    }

    fn reference(&mut self, m: bool, e: &Expr, want: Option<&Ty>) -> Res<Value> {
        if let Kind::Range(base, from, to) = &e.kind {
            let (p, ty) = self.elements(base)?;
            let (Ty::Array(of, _) | Ty::Slice(of)) = ty else { return self.fail(format!("a {} has no parts", self.show(&ty))) };
            if m {
                self.check_mutable(&p)?;
            }
            let size = Ty::Int(USIZE);
            let bound = |cx: &mut Self, e: &Option<Rc<Expr>>| -> Res<Option<Operand>> {
                let Some(e) = e else { return Ok(None) };
                let (v, ty) = cx.expr(e, Some(&size))?;
                let v = cx.coerce(v, ty, &size)?;
                Ok(Some(Operand::Copy(cx.temp(size.clone(), Rvalue::Use(v)).into())))
            };
            let from = bound(self, from)?.unwrap_or(Operand::Int(0, USIZE));
            let to = match bound(self, to)? {
                Some(to) => to,
                None => self.length(&p),
            };
            if self.l.checked {
                let n = self.length(&p);
                for (a, b) in [(from.clone(), to.clone()), (to.clone(), n)] {
                    let ok = self.temp(Ty::Bool, Rvalue::Bin(BinOp::Le, a, b));
                    self.require(Operand::Copy(ok.into()));
                }
            }
            let ty = Ty::Ref(m, Rc::new(Ty::Slice(of)));
            let t = self.temp(ty.clone(), Rvalue::Slice(m, p, from, to));
            return Ok((self.used(t), ty));
        }
        // An array in place knows what it is of.
        let array = matches!(e.kind, Kind::Array(_) | Kind::Repeat(..));
        let (p, ty) = if let (true, Some(Ty::Ref(_, t))) = (array, want) {
            // Its length does not matter here.
            let hint = if let Ty::Slice(of) = &**t { Ty::Array(of.clone(), 0) } else { (**t).clone() };
            let (v, ty) = self.expr(e, Some(&hint))?;
            (self.temp(ty.clone(), Rvalue::Use(v)).into(), ty)
        } else {
            self.place_of(e)?
        };
        if ty.is_ref() {
            return self.fail("references to references are not supported yet; use '&*x'");
        }
        if m {
            self.check_mutable(&p)?;
        }
        let ty = Ty::Ref(m, Rc::new(ty));
        let t = self.temp(ty.clone(), Rvalue::Ref(m, p));
        Ok((self.used(t), ty))
    }

    /// Two values of one type, where a number without a type takes that of the other.
    pub fn same_type(&mut self, a: &Expr, b: &Expr, want: Option<&Ty>) -> Res<((Operand, Operand), Ty)> {
        if is_literal(a) && !is_literal(b) {
            let (y, ty) = self.expr(b, want)?;
            let (x, other) = self.expr(a, Some(&ty))?;
            let x = self.coerce(x, other, &ty)?;
            return Ok(((x, y), ty));
        }
        let (x, ty) = self.expr(a, want)?;
        let x = self.settled(x, &ty, b);
        let (y, other) = self.expr(b, Some(&ty))?;
        if other != ty {
            self.guess_again(&x, &other);
        }
        let y = self.coerce(y, other, &ty)?;
        Ok(((x, y), ty))
    }

    fn binary(&mut self, op: BinOp, a: &Expr, b: &Expr, want: Option<&Ty>) -> Res<Value> {
        let line = self.line;
        match op {
            BinOp::And | BinOp::Or => {
                let first = self.condition(a)?;
                let out = self.temp(Ty::Bool, Rvalue::Use(first));
                let (more, next) = (self.new_block(), self.new_block());
                let c = Operand::Copy(out.into());
                if op == BinOp::And { self.branch(c, more, next) } else { self.branch(c, next, more) }
                self.go_on_in(more);
                let second = self.condition(b)?;
                self.assign(out, Rvalue::Use(second));
                self.end(End::Goto(next));
                self.go_on_in(next);
                Ok((Operand::Copy(out.into()), Ty::Bool))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let ((a, b), ty) = self.same_type(a, b, None)?;
                self.line = line;
                if let Ty::Float(wide) = ty {
                    return self.float(op, a, b, wide);
                }
                let works = matches!(ty, Ty::Int(_)) || ty == Ty::Bool && matches!(op, BinOp::Eq | BinOp::Ne);
                if !works {
                    return self.fail(format!("this does not work on {}", self.show(&ty)));
                }
                Ok((Operand::Copy(self.temp(Ty::Bool, Rvalue::Bin(op, a, b)).into()), Ty::Bool))
            }
            BinOp::Shl | BinOp::Shr => {
                let (x, ty) = self.expr(a, want)?;
                let x = self.settled(x, &ty, b);
                let (y, by) = self.expr(b, None)?;
                self.line = line;
                match (ty, by) {
                    (Ty::Int(t), Ty::Int(_)) => self.arithmetic(op, x, y, t),
                    _ => self.fail("only integers can be shifted"),
                }
            }
            BinOp::Implies | BinOp::Join => self.fail("this only makes sense in contracts and proofs"),
            _ => {
                let ((a, b), ty) = self.same_type(a, b, want)?;
                self.line = line;
                match (op, &ty) {
                    (_, Ty::Int(t)) => self.arithmetic(op, a, b, *t),
                    (_, Ty::Float(wide)) => self.float(op, a, b, *wide),
                    (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor, Ty::Bool) => {
                        Ok((Operand::Copy(self.temp(Ty::Bool, Rvalue::Bin(op, a, b)).into()), ty))
                    }
                    _ => self.fail(format!("this does not work on {}", self.show(&ty))),
                }
            }
        }
    }

    /// One operation on floats.
    pub fn compute(&mut self, op: FloatOp, wide: bool, xs: Vec<Operand>) -> Value {
        let ty = op.result(wide);
        (Operand::Copy(self.temp(ty.clone(), Rvalue::Float(op, wide, xs)).into()), ty)
    }
    fn float(&mut self, op: BinOp, a: Operand, b: Operand, wide: bool) -> Res<Value> {
        let (op, xs) = match op {
            BinOp::Gt | BinOp::Ge => (op.mirrored(), vec![b, a]),
            _ => (op, vec![a, b]),
        };
        let own = match op {
            BinOp::Add => FloatOp::Add,
            BinOp::Sub => FloatOp::Sub,
            BinOp::Mul => FloatOp::Mul,
            BinOp::Div => FloatOp::Div,
            BinOp::Lt => FloatOp::Less,
            BinOp::Le => FloatOp::AtMost,
            BinOp::Eq | BinOp::Ne => FloatOp::Equal,
            _ => return self.fail(format!("this does not work on {}", self.show(&Ty::Float(wide)))),
        };
        let (v, ty) = self.compute(own, wide, xs);
        if op == BinOp::Ne {
            return Ok((Operand::Copy(self.temp(Ty::Bool, Rvalue::Un(UnOp::Not, v)).into()), ty));
        }
        Ok((v, ty))
    }
    /// Changes the sign, or takes it away.
    pub fn with_sign(&mut self, op: BinOp, a: Operand, wide: bool) -> Res<Value> {
        let (int, sign) = (float::word(wide), float::sign(wide));
        let sign = if op == BinOp::BitXor { sign } else { int.max() - sign };
        let (bits, ty) = self.compute(FloatOp::Bits, wide, vec![a]);
        let bits = self.temp(ty, Rvalue::Bin(op, bits, Operand::Int(sign, int)));
        Ok(self.compute(FloatOp::FromBits, wide, vec![Operand::Copy(bits.into())]))
    }
    fn cast_float(&mut self, a: Operand, from: &Ty, to: &Ty) -> Res<Value> {
        match (from, to) {
            _ if from == to => Ok((a, to.clone())),
            (Ty::Float(_), Ty::Float(wide)) => Ok(self.compute(FloatOp::Convert, *wide, vec![a])),
            (Ty::Int(t), Ty::Float(wide)) => {
                let (op, whole) = if t.bits == 64 && !t.signed { (FloatOp::FromUnsigned, U64) } else { (FloatOp::FromSigned, I64) };
                let a = if *t == whole { a } else { Operand::Copy(self.temp(Ty::Int(whole), Rvalue::Cast(a, whole)).into()) };
                Ok(self.compute(op, *wide, vec![a]))
            }
            (Ty::Float(wide), Ty::Int(t)) => {
                let a = if *wide { a } else { self.compute(FloatOp::Convert, true, vec![a]).0 };
                let whole = if t.signed || t.bits < 64 { I64 } else { U64 };
                let op = if whole == I64 { FloatOp::ToSigned } else { FloatOp::ToUnsigned };
                let (n, ty) = self.compute(op, true, vec![a]);
                if *t == whole {
                    return Ok((n, ty));
                }
                // The closest number that fits.
                let out = self.temp(ty.clone(), Rvalue::Use(n.clone()));
                if t.bits < 64 {
                    for (least, op) in [(t.min(), BinOp::Lt), (t.max(), BinOp::Gt)] {
                        let limit = Operand::Int(least, whole);
                        let beyond = self.temp(Ty::Bool, Rvalue::Bin(op, n.clone(), limit.clone()));
                        let (change, next) = (self.new_block(), self.new_block());
                        self.branch(Operand::Copy(beyond.into()), change, next);
                        self.go_on_in(change);
                        self.assign(out, Rvalue::Use(limit));
                        self.end(End::Goto(next));
                        self.go_on_in(next);
                    }
                }
                Ok((Operand::Copy(self.temp(Ty::Int(*t), Rvalue::Cast(Operand::Copy(out.into()), *t)).into()), Ty::Int(*t)))
            }
            _ => self.fail(format!("'as' does not make {} from {}", self.show(to), self.show(from))),
        }
    }

    pub fn arithmetic(&mut self, op: BinOp, a: Operand, b: Operand, t: IntTy) -> Res<Value> {
        let bits = matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor);
        if self.l.checked && !bits {
            let ok = self.temp(Ty::Bool, Rvalue::Fits(op, a.clone(), b.clone()));
            self.require(Operand::Copy(ok.into()));
        }
        Ok((Operand::Copy(self.temp(Ty::Int(t), Rvalue::Bin(op, a, b)).into()), Ty::Int(t)))
    }

    /// Makes a value of one type into one of another, where that needs no saying.
    pub fn coerce(&mut self, v: Operand, ty: Ty, want: &Ty) -> Res<Operand> {
        if ty == *want || self.dead {
            return Ok(v);
        }
        if let (Ty::Ref(m, from), Ty::Ref(w, to)) = (&ty, want) && (*m || !*w) {
            let value = |mut p: Place| {
                let mut from = from.clone();
                while let Ty::Box(t) = &*from.clone() && from != *to {
                    (p, from) = (p.then(Proj::Open), t.clone());
                }
                if let (Ty::Vec(t), Ty::Slice(_)) = (&*from.clone(), &**to) {
                    (p, from) = (p.then(Proj::Open), Rc::new(Ty::Slice(t.clone())));
                }
                match (&*from, &**to) {
                (Ty::Array(t, n), Ty::Slice(u)) if t == u => {
                    Some(Rvalue::Slice(*w, p, Operand::Int(0, USIZE), Operand::Int(i128::from(*n), USIZE)))
                }
                (a, b) if a == b => Some(Rvalue::Ref(*w, p)),
                _ => None,
                }
            };
            let p = match &v {
                Operand::Copy(p) => p.clone(),
                Operand::Move(l) => (*l).into(),
                _ => unreachable!("a reference that is a constant"),
            };
            if let Some(r) = value(p.then(Proj::Deref)) {
                let t = self.temp(want.clone(), r);
                return Ok(self.used(t));
            }
        }
        self.guess_again(&v, want);
        self.fail(format!("expected {}, found {}", self.show(want), self.show(&ty)))
    }
}
