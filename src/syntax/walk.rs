//! Which names an expression mentions.

use super::*;

impl Expr {
    /// Calls `f` on each expression directly inside this one.
    pub fn each_part(&self, f: &mut dyn FnMut(&Expr)) {
        match &self.kind {
            Kind::Int(..) | Kind::Float(..) | Kind::Bool(_) | Kind::Bytes(_) | Kind::Path(..) | Kind::Break | Kind::Continue | Kind::Panic => {}
            Kind::Field(a, _) | Kind::Unary(_, a) | Kind::Ref(_, a) | Kind::Cast(a, _) | Kind::Assert(a) | Kind::Print(a) | Kind::Read(a) | Kind::Await(a) | Kind::Is(a, _) => f(a),
            Kind::Forall(_, _, a) | Kind::Exists(_, _, a) => f(a),
            Kind::Call(a, args) | Kind::Method(a, _, args) => {
                f(a);
                args.iter().for_each(f);
            }
            Kind::Index(a, b) | Kind::Binary(_, a, b) | Kind::Assign(a, b) | Kind::AssignOp(_, a, b) | Kind::Repeat(a, b) => {
                f(a);
                f(b);
            }
            Kind::Range(a, from, to) => {
                f(a);
                from.iter().chain(to).for_each(|e| f(e));
            }
            Kind::Return(a) => a.iter().for_each(|e| f(e)),
            Kind::Struct(_, _, fields) => fields.iter().for_each(|(_, e)| f(e)),
            Kind::Array(items) => items.iter().for_each(f),
            Kind::Block(b) | Kind::Unsafe(b) => b.each_part(f),
            Kind::If(c, yes, no) => {
                f(c);
                yes.each_part(f);
                no.iter().for_each(|e| f(e));
            }
            Kind::While(c, spec, b) => {
                f(c);
                spec.each_part(f);
                b.each_part(f);
            }
            Kind::Loop(spec, b) => {
                spec.each_part(f);
                b.each_part(f);
            }
            Kind::For(_, a, b, spec, body) => {
                f(a);
                f(b);
                spec.each_part(f);
                body.each_part(f);
            }
            Kind::Match(a, arms) => {
                f(a);
                arms.iter().for_each(|a| f(&a.body));
            }
            Kind::Closure(c) => {
                c.contract.requires.iter().chain(&c.contract.ensures).for_each(&mut *f);
                f(&c.body);
            }
        }
    }

    /// All plain names in it, also those it defines itself.
    pub fn names(&self, out: &mut Vec<String>) {
        if let Kind::Path(p, _) = &self.kind && p.len() == 1 && !out.contains(&p[0]) {
            out.push(p[0].clone());
        }
        self.each_part(&mut |e| e.names(out));
    }
}

impl LoopSpec {
    fn each_part(&self, f: &mut dyn FnMut(&Expr)) {
        self.invariants.iter().for_each(&mut *f);
        self.decreases.iter().for_each(|e| f(e));
    }
}

impl Block {
    fn each_part(&self, f: &mut dyn FnMut(&Expr)) {
        for s in &self.stmts {
            match s {
                Stmt::Let { init, .. } => init.iter().for_each(&mut *f),
                Stmt::Unpack { init, .. } => f(init),
                Stmt::Expr(e) => f(e),
                Stmt::Proof(p) => p.iter().for_each(|s| s.each_part(f)),
            }
        }
        self.last.iter().for_each(|e| f(e));
    }
}

impl ProofStmt {
    fn each_part(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            ProofStmt::Assert(e) | ProofStmt::Let(_, _, e) => f(e),
            ProofStmt::AssertBy(e, proof) => {
                f(e);
                proof.iter().for_each(|s| s.each_part(f));
            }
            ProofStmt::Lemma(_, _, args) => args.iter().for_each(f),
            ProofStmt::If(c, yes, no) => {
                f(c);
                yes.iter().chain(no).for_each(|s| s.each_part(f));
            }
        }
    }
}
