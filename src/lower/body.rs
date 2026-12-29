//! Blocks, statements and control flow.

use super::expr::is_literal;
use super::*;
use crate::mir::{Block, End, Function, I32, Local, Loop, Named, Operand, Place, RESULT, Rvalue, Scope, Spec, Stmt, USIZE};
use crate::syntax::{self, BinOp, LoopSpec, ProofStmt};

pub(super) struct Cx<'a> {
    pub l: &'a mut Lowerer,
    pub f: Function,
    pub subst: Subst,
    id: usize,
    /// Locals whose type is only a guess, with the number of the variable it began with.
    pub guessed: HashMap<Local, usize>,
    sites: usize,
    pub cur: usize,
    pub line: u32,
    /// Control cannot reach the current block.
    pub dead: bool,
    /// The names of each open block, and the locals that go away at its end.
    pub scopes: Vec<Open>,
    loops: Vec<LoopCx>,
    /// Whether this is inside of `unsafe`, and inside of an async function.
    pub is_unsafe: bool,
    pub is_async: bool,
    /// The next call is waited for.
    pub awaited: bool,
}

pub(super) type Open = (Vec<(String, Named)>, Vec<Local>);

struct LoopCx {
    again: usize,
    exit: usize,
    /// How many scopes were open outside of it.
    scopes: usize,
    /// Whether something leaves it by `break`.
    left: bool,
}

pub(super) fn lower_body(l: &mut Lowerer, job: &Job) -> Res<()> {
    let f = l.module.program.functions[job.id].clone();
    let Some(body) = &job.source.body else { return err(f.line, "this function needs a body") };
    let names = f.param_locals().map(|p| (f.locals[p].name.clone(), Named::Local(p))).collect();
    let params = f.param_locals().collect();
    let line = f.line;
    let mut cx = Cx { l, f, id: job.id, guessed: HashMap::new(), sites: 0, subst: job.subst.clone(), cur: 0, line, dead: false, scopes: vec![(names, params)], loops: vec![], is_unsafe: job.source.is_unsafe, is_async: job.source.is_async, awaited: false };
    cx.new_block();
    let ret = cx.f.locals[RESULT].ty.clone();
    let (value, ty) = cx.block(body, Some(&ret))?;
    if !cx.dead {
        let value = cx.coerce(value, ty, &ret)?;
        cx.leave(value);
    }
    let mut f = cx.f;
    remove_unreachable(&mut f);
    l.module.program.functions[job.id] = f;
    Ok(())
}

fn remove_unreachable(f: &mut Function) {
    let mut order = vec![0];
    let mut i = 0;
    while i < order.len() {
        for s in f.blocks[order[i]].end.1.successors() {
            if !order.contains(&s) {
                order.push(s);
            }
        }
        i += 1;
    }
    let new = |b: &mut usize| *b = order.iter().position(|o| o == b).unwrap();
    let mut blocks: Vec<Block> = order.iter().map(|b| f.blocks[*b].clone()).collect();
    for b in &mut blocks {
        match &mut b.end.1 {
            End::Goto(b) | End::Print(_, b) | End::Call { next: b, .. } | End::Act { next: b, .. } => new(b),
            End::If(_, x, y) => [x, y].into_iter().for_each(new),
            End::Switch(_, cases, other) => cases.iter_mut().map(|c| &mut c.1).chain([other]).for_each(new),
            End::Return | End::Panic | End::Unreachable => {}
        }
    }
    f.blocks = blocks;
}

impl Cx<'_> {
    pub fn fail<T>(&self, text: impl Into<String>) -> Res<T> {
        err(self.line, text)
    }
    pub fn show(&self, t: &Ty) -> String {
        self.l.module.program.show_ty(t)
    }
    pub fn is_copy(&self, t: &Ty) -> bool {
        self.l.module.program.is_copy(t)
    }

    pub fn new_block(&mut self) -> usize {
        self.f.blocks.push(Block { stmts: vec![], end: (self.line, End::Unreachable), head: None });
        self.f.blocks.len() - 1
    }
    pub fn go_on_in(&mut self, block: usize) {
        self.cur = block;
        self.dead = false;
    }
    pub fn end(&mut self, end: End) {
        if !self.dead {
            self.f.blocks[self.cur].end = (self.line, end);
        }
        self.dead = true;
    }
    pub fn push(&mut self, s: Stmt) {
        if !self.dead {
            self.f.blocks[self.cur].stmts.push((self.line, s));
        }
    }
    pub fn assign(&mut self, to: impl Into<Place>, value: Rvalue) {
        self.push(Stmt::Assign(to.into(), value));
    }

    pub fn local(&mut self, name: &str, ty: Ty, mutable: bool) -> Local {
        self.f.locals.push(Decl { name: name.into(), ty, mutable });
        let l = self.f.locals.len() - 1;
        self.scopes.last_mut().unwrap().1.push(l);
        l
    }
    pub fn bind(&mut self, name: &str, to: Named) {
        self.scopes.last_mut().unwrap().0.push((name.into(), to));
    }
    /// A new unnamed local with this value.
    pub fn temp(&mut self, ty: Ty, value: Rvalue) -> Local {
        let from = parts(&value).find_map(|l| self.guessed.get(&l).copied());
        let t = self.local("", ty.clone(), true);
        if let Some(site) = from.filter(|_| ty.target() == &Ty::Int(I32)) {
            self.guessed.insert(t, site);
        }
        self.assign(t, value);
        t
    }
    /// The type for a variable that starts as a plain number, if an earlier attempt
    /// found one, and otherwise the number of the guess.
    pub fn guess(&mut self) -> (Option<Ty>, usize) {
        self.sites += 1;
        (self.l.guesses.get(&(self.id, self.sites)).map(|t| Ty::Int(*t)), self.sites)
    }
    /// If the type of a value is a guess, makes a better one for the next attempt.
    pub fn guess_again(&mut self, v: &Operand, need: &Ty) {
        let root = match v {
            Operand::Copy(p) => p.local,
            Operand::Move(l) => *l,
            _ => return,
        };
        if let (Some(&site), Ty::Int(t)) = (self.guessed.get(&root), need.target())
            && self.l.guesses.insert((self.id, site), *t).is_none()
        {
            self.l.retry = true;
        }
    }
    /// How to use the value of an unnamed local.
    pub fn used(&self, t: Local) -> Operand {
        if self.is_copy(&self.f.locals[t].ty) { Operand::Copy(t.into()) } else { Operand::Move(t) }
    }
    pub fn lookup(&self, name: &str) -> Option<Named> {
        self.scopes.iter().rev().flat_map(|s| s.0.iter().rev()).find(|(n, _)| n == name).map(|(_, l)| *l)
    }
    pub fn scope(&self) -> Scope {
        Rc::new(self.scopes.iter().flat_map(|s| &s.0).cloned().collect())
    }

    pub fn open(&mut self) {
        self.scopes.push((vec![], vec![]));
    }
    pub fn close(&mut self) {
        self.bury(self.scopes.len() - 1);
        self.scopes.pop();
    }
    /// Ends the life of all locals in the scopes from this one on.
    fn bury(&mut self, from: usize) {
        let locals: Vec<Local> = self.scopes[from..].iter().rev().flat_map(|s| s.1.iter().rev()).copied().collect();
        locals.into_iter().for_each(|l| self.push(Stmt::Dead(l)));
    }
    pub fn leave(&mut self, value: Operand) {
        self.assign(RESULT, Rvalue::Use(value));
        self.bury(0);
        self.end(End::Return);
    }

    /// Goes on if the condition holds, and panics if not.
    pub fn require(&mut self, condition: Operand) {
        let (panic, next) = (self.new_block(), self.new_block());
        self.f.blocks[panic].end = (self.line, End::Panic);
        self.branch(condition, next, panic);
        self.go_on_in(next);
    }
    pub fn branch(&mut self, c: Operand, yes: usize, no: usize) {
        self.end(End::If(c, yes, no));
    }

    pub fn block(&mut self, b: &syntax::Block, want: Option<&Ty>) -> Res<(Operand, Ty)> {
        self.open();
        for s in &b.stmts {
            self.stmt(s)?;
        }
        let (value, ty) = match &b.last {
            Some(e) => self.expr(e, want)?,
            None => (Operand::Unit, Ty::Unit),
        };
        self.close_keeping((value, ty))
    }

    /// Ends a scope whose value has to outlive its locals.
    pub fn close_keeping(&mut self, (mut value, ty): (Operand, Ty)) -> Res<(Operand, Ty)> {
        if !self.dead && matches!(value, Operand::Copy(_) | Operand::Move(_)) {
            let t = self.temp(ty.clone(), Rvalue::Use(value));
            let own = self.scopes.last_mut().unwrap().1.pop();
            debug_assert_eq!(own, Some(t));
            let outer = self.scopes.len() - 2;
            self.scopes[outer].1.push(t);
            value = self.used(t);
        }
        self.close();
        Ok((value, ty))
    }

    fn stmt(&mut self, s: &syntax::Stmt) -> Res<()> {
        match s {
            syntax::Stmt::Let { line, name, mutable, ty, init } => {
                self.line = *line;
                self.check_name(name)?;
                let subst = self.subst.clone();
                let mut want = ty.as_ref().map(|t| self.l.ty(*line, t, &subst)).transpose()?;
                let Some(init) = init else {
                    let Some(ty) = want else { return self.fail(format!("'{name}' needs a type or a value")) };
                    // It gets its value later, by an assignment.
                    let l = self.local(name, ty, true);
                    self.bind(name, Named::Local(l));
                    return Ok(());
                };
                let mut site = None;
                if want.is_none() && is_literal(init) {
                    let (ty, n) = self.guess();
                    site = ty.is_none().then_some(n);
                    want = ty;
                }
                let (value, mut ty) = self.expr(init, want.as_ref())?;
                let value = match want {
                    Some(want) => {
                        let value = self.coerce(value, ty, &want)?;
                        ty = want;
                        value
                    }
                    None => value,
                };
                self.line = *line;
                let site = site.or_else(|| operand_local(&value).and_then(|l| self.guessed.get(&l).copied()));
                let l = self.local(name, ty, *mutable);
                if let Some(site) = site.filter(|_| self.f.locals[l].ty.target() == &Ty::Int(I32)) {
                    self.guessed.insert(l, site);
                }
                self.assign(l, Rvalue::Use(value));
                self.bind(name, Named::Local(l));
            }
            syntax::Stmt::Unpack { line, name, fields, init } => {
                self.line = *line;
                let (value, ty) = self.expr(init, None)?;
                let Ty::Adt(id) = ty else { return self.fail("only a struct can be taken apart") };
                let (_, all) = self.l.module.program.adts[id as usize].variants[0].clone();
                if self.l.module.program.adts[id as usize].is_enum || !self.show(&ty).split('<').next().is_some_and(|n| n == name) {
                    return self.fail(format!("this is a {}, not a {name}", self.show(&ty)));
                }
                let from = self.temp(ty, Rvalue::Use(value));
                let mut to = vec![];
                for (i, (field, t)) in all.iter().enumerate() {
                    match fields.iter().find(|(f, _)| f == field) {
                        Some((_, Some(name))) => to.push((i as u32, name.clone(), t.clone())),
                        Some((_, None)) => {}
                        None => return self.fail(format!("the field '{field}' is missing")),
                    }
                }
                if let Some((f, _)) = fields.iter().find(|(f, _)| all.iter().all(|a| a.0 != *f)) {
                    return self.fail(format!("there is no field '{f}'"));
                }
                self.unpack(from, 0, to)?;
            }
            syntax::Stmt::Expr(e) => {
                let (value, ty) = self.expr(e, None)?;
                if !self.dead && !self.l.module.program.is_droppable(&ty) {
                    let _ = value;
                    return self.fail(format!("this {} has to be used, as its type is not Drop", self.show(&ty)));
                }
            }
            syntax::Stmt::Proof(p) => self.proof(p),
        }
        Ok(())
    }

    fn check_name(&self, name: &str) -> Res<()> {
        if ["result", "output", "input"].contains(&name) { self.fail(format!("'{name}' has a meaning in contracts, so it cannot name a variable")) } else { Ok(()) }
    }

    /// Takes a value apart into new variables.
    pub fn unpack(&mut self, from: Local, variant: u32, to: Vec<(u32, String, Ty)>) -> Res<()> {
        let mut fields = vec![];
        for (i, name, ty) in to {
            self.check_name(&name)?;
            let l = self.local(&name, ty, false);
            self.bind(&name, Named::Local(l));
            fields.push((i, l));
        }
        self.push(Stmt::Unpack(from, variant, fields));
        Ok(())
    }

    fn proof(&mut self, p: &[ProofStmt]) {
        let first = self.l.ghosts;
        self.push(Stmt::Proof(Rc::new(p.to_vec()), self.scope(), first));
        for s in p {
            if let ProofStmt::Let(_, name, _) = s {
                self.bind(name, Named::Ghost(self.l.ghosts));
                self.l.ghosts += 1;
            }
        }
    }

    fn loop_spec(&mut self, spec: &LoopSpec, range: Option<(Local, Local, Local)>) -> Rc<Loop> {
        let scope = self.scope();
        let one = |e: Rc<Expr>| Spec { expr: e, scope: scope.clone() };
        let invariants = spec.invariants.iter().cloned().map(Rc::new).map(one).collect();
        Rc::new(Loop { line: self.line, invariants, decreases: spec.decreases.clone().map(one), range })
    }

    /// The body goes back to `again`, which may be the head itself.
    fn loop_body(&mut self, body: &syntax::Block, again: usize, exit: usize) -> Res<bool> {
        self.loops.push(LoopCx { again, exit, scopes: self.scopes.len(), left: false });
        let (value, ty) = self.block(body, Some(&Ty::Unit))?;
        if !self.dead {
            self.coerce(value, ty, &Ty::Unit)?;
        }
        self.end(End::Goto(again));
        Ok(self.loops.pop().unwrap().left)
    }

    pub fn while_loop(&mut self, c: Option<&Expr>, spec: &LoopSpec, body: &syntax::Block) -> Res<()> {
        let (head, exit) = (self.new_block(), self.new_block());
        self.f.blocks[head].head = Some(self.loop_spec(spec, None));
        self.end(End::Goto(head));
        self.go_on_in(head);
        self.open();
        if let Some(c) = c {
            let (c, ty) = self.expr(c, Some(&Ty::Bool))?;
            let c = self.coerce(c, ty, &Ty::Bool)?;
            let (start, stop) = (self.new_block(), self.new_block());
            self.branch(c, start, stop);
            self.go_on_in(stop);
            self.bury(self.scopes.len() - 1);
            self.end(End::Goto(exit));
            self.go_on_in(start);
        }
        // Whatever the condition needed is gone before the next round.
        self.close();
        let left = self.loop_body(body, head, exit)?;
        self.go_on_in(exit);
        // Without a condition and a `break`, nothing gets here.
        self.dead = c.is_none() && !left;
        Ok(())
    }

    pub fn for_loop(&mut self, name: &str, from: &Expr, to: &Expr, spec: &LoopSpec, body: &syntax::Block) -> Res<()> {
        self.check_name(name)?;
        if let Some(d) = &spec.decreases {
            return err(d.line, "a 'for' loop ends anyway");
        }
        self.open();
        let mut site = None;
        let mut want = None;
        if is_literal(from) && is_literal(to) {
            let (ty, n) = self.guess();
            site = ty.is_none().then_some(n);
            want = ty;
        }
        let ((a, b), ty) = self.same_type(from, to, want.as_ref())?;
        let site = site.or_else(|| [&a, &b].into_iter().filter_map(operand_local).find_map(|l| self.guessed.get(&l).copied()));
        let Ty::Int(int) = ty else { return self.fail("'for' counts from one integer to another") };
        let start = self.temp(ty.clone(), Rvalue::Use(a));
        let stop = self.temp(ty.clone(), Rvalue::Use(b));
        let i = self.local(name, ty, false);
        if let Some(site) = site {
            self.guessed.insert(i, site);
        }
        let copy = |l: Local| Operand::Copy(l.into());
        self.assign(i, Rvalue::Use(copy(start)));
        self.bind(name, Named::Local(i));
        let (head, start_body, next, exit) = (self.new_block(), self.new_block(), self.new_block(), self.new_block());
        self.f.blocks[head].head = Some(self.loop_spec(spec, Some((i, start, stop))));
        self.end(End::Goto(head));
        self.go_on_in(head);
        let more = self.temp(Ty::Bool, Rvalue::Bin(BinOp::Lt, copy(i), copy(stop)));
        self.branch(copy(more), start_body, exit);
        self.go_on_in(start_body);
        self.loop_body(body, next, exit)?;
        self.go_on_in(next);
        self.assign(i, Rvalue::Bin(BinOp::Add, copy(i), Operand::Int(1, int)));
        self.end(End::Goto(head));
        self.go_on_in(exit);
        self.close();
        Ok(())
    }

    pub fn jump(&mut self, out: bool) -> Res<()> {
        let dead = self.dead;
        let Some(l) = self.loops.last_mut() else { return self.fail("this is not inside a loop") };
        l.left |= out && !dead;
        let (target, scopes) = (if out { l.exit } else { l.again }, l.scopes);
        self.bury(scopes);
        self.end(End::Goto(target));
        Ok(())
    }

    /// The length of a slice or an array.
    pub fn length(&mut self, of: &Place) -> Operand {
        match self.l.module.program.place_ty(&self.f, of) {
            Ty::Array(_, n) => Operand::Int(i128::from(n), USIZE),
            _ => Operand::Copy(self.temp(Ty::Int(USIZE), Rvalue::Len(of.clone())).into()),
        }
    }
}

fn operand_local(o: &Operand) -> Option<Local> {
    match o {
        Operand::Copy(p) => Some(p.local),
        Operand::Move(l) => Some(*l),
        _ => None,
    }
}
/// The locals whose type this value shares.
fn parts(r: &Rvalue) -> impl Iterator<Item = Local> {
    let (a, b) = match r {
        Rvalue::Use(a) | Rvalue::Un(_, a) => (operand_local(a), None),
        Rvalue::Bin(_, a, b) | Rvalue::Wrapping(_, a, b) => (operand_local(a), operand_local(b)),
        Rvalue::Ref(_, p) => (Some(p.local), None),
        _ => (None, None),
    };
    a.into_iter().chain(b)
}
