//! `match`, for enums, integers and bools.

use super::body::Cx;
use super::*;
use crate::mir::{End, I32, Local, Operand, Place, Proj, Rvalue};
use crate::syntax::{Arm, Pattern};

/// How the parts of the matched value get into the variables of an arm.
enum Parts {
    /// The value is taken apart.
    Taken(Local),
    Copied(Place),
    Borrowed(bool, Place),
}

impl Cx<'_> {
    pub fn match_expr(&mut self, value: &Expr, arms: &[Arm], want: Option<&Ty>) -> Res<(Operand, Ty)> {
        let line = self.line;
        self.open();
        let (place, ty) = self.place_of(value)?;
        let parts = match &ty {
            Ty::Ref(m, _) => Parts::Borrowed(*m, self.direct(place, &ty).then(Proj::Deref)),
            t if self.is_copy(t) => Parts::Copied(place),
            t => match self.taken(place, t) {
                Place { local, proj } if proj.is_empty() => Parts::Taken(local),
                _ => return self.fail("match on a reference to this, or take the whole value apart"),
            },
        };
        let place = match &parts {
            Parts::Taken(l) => Place::from(*l),
            Parts::Copied(p) | Parts::Borrowed(_, p) => p.clone(),
        };
        let ty = ty.target().clone();
        let mut cases: Vec<(i128, usize)> = vec![];
        let mut other = None;
        let mut starts = vec![];
        for arm in arms {
            self.line = arm.line;
            if other.is_some() {
                return self.fail("no value gets here");
            }
            let block = self.new_block();
            starts.push(block);
            let n = match (&arm.pattern, &ty) {
                (Pattern::Any | Pattern::Name(_), _) => {
                    other = Some(block);
                    continue;
                }
                (Pattern::Int(n), Ty::Int(t)) if t.holds(*n) => *n,
                (Pattern::Bool(b), Ty::Bool) => i128::from(*b),
                (Pattern::Variant(v, names), Ty::Adt(id)) => {
                    let adt = &self.l.module.program.adts[*id as usize];
                    let Some(at) = adt.variants.iter().position(|(n, _)| n == v).filter(|_| adt.is_enum) else {
                        return self.fail(format!("{} has no variant '{v}'", adt.name));
                    };
                    if adt.variants[at].1.len() != names.len() {
                        return self.fail(format!("'{v}' has {} fields", adt.variants[at].1.len()));
                    }
                    at as i128
                }
                _ => return self.fail(format!("this pattern does not fit a {}", self.show(&ty))),
            };
            if cases.iter().any(|c| c.0 == n) {
                return self.fail("this case was there already");
            }
            cases.push((n, block));
        }
        self.line = line;
        let count = match &ty {
            Ty::Adt(id) => Some(self.l.module.program.adts[*id as usize].variants.len()),
            Ty::Bool => Some(2),
            _ => None,
        };
        let otherwise = match other {
            Some(b) => b,
            None if Some(cases.len()) == count => self.new_block(),
            None => return self.fail("some values match none of the cases"),
        };
        let on = match &ty {
            Ty::Adt(_) => Operand::Copy(self.temp(Ty::Int(I32), Rvalue::Discr(place.clone())).into()),
            _ => Operand::Copy(place.clone()),
        };
        self.end(End::Switch(on, cases, otherwise));

        let mut out = Joined::new(self, want);
        for (arm, start) in arms.iter().zip(starts) {
            self.line = arm.line;
            self.go_on_in(start);
            self.open();
            match &arm.pattern {
                Pattern::Name(n) => {
                    let (ty, value) = match &parts {
                        Parts::Taken(l) => (ty.clone(), Rvalue::Use(Operand::Move(*l))),
                        Parts::Copied(p) => (ty.clone(), Rvalue::Use(Operand::Copy(p.clone()))),
                        Parts::Borrowed(m, p) => (Ty::Ref(*m, Rc::new(ty.clone())), Rvalue::Ref(*m, p.clone())),
                    };
                    self.bind_new(n, ty, value);
                }
                Pattern::Variant(v, names) => self.bind_parts(&parts, &ty, v, names)?,
                _ => {}
            }
            let r = self.expr(&arm.body, out.want.as_ref())?;
            out.add(self, r)?;
            self.close();
            self.end(End::Goto(out.next));
        }
        self.go_on_in(out.next);
        let result = out.finish(self);
        self.close_keeping(result)
    }

    fn bind_new(&mut self, name: &str, ty: Ty, value: Rvalue) {
        let l = self.local(name, ty, false);
        self.assign(l, value);
        self.bind(name, crate::mir::Named::Local(l));
    }

    fn bind_parts(&mut self, parts: &Parts, ty: &Ty, variant: &str, names: &[Option<String>]) -> Res<()> {
        let Ty::Adt(id) = ty else { unreachable!() };
        let variants = &self.l.module.program.adts[*id as usize].variants;
        let v = variants.iter().position(|(n, _)| n == variant).unwrap();
        let types: Vec<Ty> = variants[v].1.iter().map(|f| f.1.clone()).collect();
        let named = names.iter().zip(types).enumerate().filter_map(|(i, (n, t))| Some((i as u32, n.clone()?, t)));
        let v = v as u32;
        match parts {
            Parts::Taken(l) => self.unpack(*l, v, named.collect())?,
            Parts::Copied(p) => {
                for (i, n, t) in named {
                    self.bind_new(&n, t, Rvalue::Use(Operand::Copy(p.then(Proj::Field(v, i)))));
                }
            }
            Parts::Borrowed(m, p) => {
                for (i, n, t) in named {
                    let part = p.then(Proj::Field(v, i));
                    if t.is_ref() {
                        self.bind_new(&n, t, Rvalue::Use(Operand::Copy(part)));
                        continue;
                    }
                    self.bind_new(&n, Ty::Ref(*m, Rc::new(t)), Rvalue::Ref(*m, part));
                }
            }
        }
        Ok(())
    }
}

/// The place where the branches of an `if` or `match` meet, with their common value.
pub(super) struct Joined {
    pub next: usize,
    pub want: Option<Ty>,
    to: Local,
    reached: bool,
    /// The number of the guess, if the first branch is a plain number.
    site: Option<usize>,
}

impl Joined {
    pub fn new(cx: &mut Cx, want: Option<&Ty>) -> Joined {
        let (mut want, mut site) = (want.cloned(), None);
        if want.is_none() {
            let (ty, n) = cx.guess();
            site = ty.is_none().then_some(n);
            want = ty;
        }
        let to = cx.local("", want.clone().unwrap_or(Ty::Unit), true);
        Joined { next: cx.new_block(), want, to, reached: false, site }
    }
    /// Stores the value of a branch. The first one that gets to its end sets the type.
    pub fn add(&mut self, cx: &mut Cx, (value, ty): (Operand, Ty)) -> Res<()> {
        if cx.dead {
            return Ok(());
        }
        self.reached = true;
        let want = self.want.get_or_insert(ty.clone()).clone();
        cx.f.locals[self.to].ty = want.clone();
        if let (Some(site), Operand::Int(_, I32)) = (self.site, &value) {
            cx.guessed.insert(self.to, site);
        }
        if ty != want {
            cx.guess_again(&Operand::Copy(self.to.into()), &ty);
        }
        let value = cx.coerce(value, ty, &want)?;
        cx.assign(self.to, Rvalue::Use(value));
        Ok(())
    }
    pub fn finish(self, cx: &mut Cx) -> (Operand, Ty) {
        cx.dead = !self.reached;
        (cx.used(self.to), cx.f.locals[self.to].ty.clone())
    }
}
