//! Calls, which only rely on the contract of the other function.

use super::*;

impl Exec<'_> {
    /// The meaning of names in a contract. `after` has what went in and
    /// out up to the end, for a
    /// postcondition; there, what a mutable reference leads to has two values.
    pub fn contract_env(&self, f: &Function, params: &[Val], result: Option<Val>, (before, after): (Io, Option<Io>)) -> Env {
        let mut env = Env::new();
        for (l, v) in f.param_locals().zip(params) {
            let decl = &f.locals[l];
            let both = after.is_some() && decl.ty.is_mut_ref();
            let now = (!both).then_some(v.now);
            env.insert(decl.name.clone(), Named { old: Some(v.now), now, new: v.end.filter(|_| both) });
        }
        if let Some(r) = result {
            env.insert("result".into(), Named { old: None, now: Some(r.now), new: r.end });
        }
        if f.promises.io {
            let now = if after.is_some() { None } else { Some(before) };
            let mut add = |name: &str, of: fn(Io) -> Term| {
                env.insert(name.into(), Named { old: Some(of(before)), now: now.map(of), new: after.map(of) });
            };
            add("output", |io| io.output);
            add("input", |io| io.input);
        }
        env
    }

    pub fn call(&mut self, s: &mut State, function: usize, args: &[Operand], to: Local) -> Res<()> {
        let g = &self.p.functions[function];
        let args: Vec<Val> = args.iter().map(|a| self.operand(s, a)).collect();
        let before = s.io;
        let env = self.contract_env(g, &args, None, (before, None));
        for r in &g.contract.requires {
            let claim = self.specs.formula(r, &env)?;
            self.show(s, format!("what '{}' requires in line {}", g.name, r.line), claim);
        }
        // Whoever starts this function in a thread has shown the same already.
        let is_shown = self.f.in_thread;
        if self.f.promises.total && !is_shown && promises::may_call(self.p, function, self.id) {
            let (Some(own), Some(m)) = (self.measure, &g.contract.decreases) else {
                return err(self.line, format!("'{}' and '{}' call each other, so to be total they need a 'decreases'", self.f.name, g.name));
            };
            let next = self.specs.number(m, &env)?;
            self.show(s, "that the recursion ends", and(le(int(0), next), lt(next, own)));
        }
        let result = self.unknown(s, &g.name, &g.locals[RESULT].ty);
        if g.promises.io {
            s.io = Io::unknown();
        }
        let env = self.contract_env(g, &args, Some(result), (before, Some(s.io)));
        for e in &g.contract.ensures {
            s.learn(self.specs.formula(e, &env)?);
        }
        self.store(s, &to.into(), result);
        Ok(())
    }

    /// What the runtime does.
    pub fn act(&mut self, s: &mut State, act: Act, args: &[Operand], to: Local) -> Res<()> {
        let types: Vec<Ty> = args.iter().map(|a| self.p.operand_ty(self.f, a)).collect();
        let args: Vec<Val> = args.iter().map(|a| self.operand(s, a)).collect();
        let ty = &self.f.locals[to].ty;
        // Where the first argument is a mutable reference: what is there now and later.
        let now = args[0].now;
        let later = || args[0].end.map_or_else(|| err(self.line, "internal error: this cannot be changed"), Ok);
        let mut result = self.unknown(s, "", ty);
        match act {
            Act::Read => {
                let end = later()?;
                result.now = fresh("read", Sort::Int);
                let n = result.now;
                s.learn(le(int(0), n));
                s.learn(le(n, len(now)));
                // The rest stays as it is.
                let i = var("i'0", Sort::Int);
                s.learn(forall(i, implies(and(le(n, i), lt(i, len(end))), eq(get(end, i), get(now, i)))));
                s.io.input = append(s.io.input, take(end, n));
            }
            Act::New | Act::Take | Act::Join => result.now = now,
            Act::Push => {
                // The runtime does not come back if there is no room.
                s.learn(lt(len(now), int(i128::from(MAX_ELEMENTS))));
                s.learn(eq(later()?, append(now, unit(args[1].now))));
            }
            Act::Pop => {
                let end = later()?;
                self.show(s, "that this is not empty", lt(int(0), len(now)));
                let last = sub(len(now), int(1));
                result.now = get(now, last);
                self.specs.typed(result.now, ty).into_iter().for_each(|f| s.learn(f));
                s.learn(eq(end, take(now, last)));
            }
            Act::Free => {
                let Ty::Vec(of) = &types[0] else { return err(self.line, "internal error: this is no Vec") };
                if !self.p.is_droppable(of) {
                    self.show(s, "that no elements are left, which may not be forgotten", eq(len(now), int(0)));
                }
            }
            Act::Replace => {
                result.now = now;
                s.learn(eq(later()?, args[1].now));
            }
        }
        self.store(s, &to.into(), result);
        Ok(())
    }
}
