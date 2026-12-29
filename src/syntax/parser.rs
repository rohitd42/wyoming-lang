//! Items and statements. Expressions are in `expr`.

mod expr;

use super::lexer::{Token, lex};
use super::*;

pub fn parse(text: &str) -> Res<File> {
    let mut p = Parser { tokens: lex(text)?, at: 0, plain: false };
    let mut file = File::default();
    while p.is("#") && p.tokens.get(p.at + 1).is_some_and(|t| t.1 == Token::Sign("!")) {
        p.at += 2;
        p.expect("[")?;
        p.word("dialect")?;
        p.expect("(")?;
        p.word("Rust")?;
        p.expect(")")?;
        p.expect("]")?;
        file.checked = true;
    }
    while *p.peek() != Token::End {
        file.items.push(p.item()?);
    }
    Ok(file)
}

pub(super) struct Parser {
    tokens: Vec<(u32, Token)>,
    at: usize,
    /// Where `name {` starts a block rather than a struct, as after `if`.
    plain: bool,
}

const NOT_YET: [(&str, &str); 6] = [
    ("async", "async blocks"),
    ("unsafe", "unsafe traits and implementations"),
    ("mod", "modules"),
    ("use", "modules"),
    ("static", "global variables"),
    ("dyn", "trait objects"),
];

impl Parser {
    fn line(&self) -> u32 {
        self.tokens[self.at].0
    }
    fn peek(&self) -> &Token {
        &self.tokens[self.at].1
    }
    fn is(&self, sign: &str) -> bool {
        matches!(self.peek(), Token::Sign(s) if *s == sign)
    }
    fn is_word(&self, word: &str) -> bool {
        matches!(self.peek(), Token::Name(n) if n == word)
    }
    fn fail<T>(&self, wanted: &str) -> Res<T> {
        let found = match self.peek() {
            Token::Name(n) => format!("'{n}'"),
            Token::Sign(s) => format!("'{s}'"),
            Token::Int(n, _) => n.to_string(),
            Token::Float(n, _) => n.clone(),
            Token::Bytes(_) => "text".into(),
            Token::End => "the end of the file".into(),
        };
        err(self.line(), format!("expected {wanted}, found {found}"))
    }
    /// Skips a sign if it comes next. Takes `>>` apart, for nested type arguments.
    fn eat(&mut self, sign: &'static str) -> bool {
        if sign == ">" && self.is(">>") {
            self.tokens[self.at].1 = Token::Sign(">");
            return true;
        }
        let hit = self.is(sign);
        self.at += usize::from(hit);
        hit
    }
    fn eat_word(&mut self, word: &str) -> bool {
        let hit = self.is_word(word);
        self.at += usize::from(hit);
        hit
    }
    fn expect(&mut self, sign: &'static str) -> Res<()> {
        if self.eat(sign) { Ok(()) } else { self.fail(&format!("'{sign}'")) }
    }
    fn word(&mut self, word: &str) -> Res<()> {
        if self.eat_word(word) { Ok(()) } else { self.fail(&format!("'{word}'")) }
    }
    fn name(&mut self) -> Res<String> {
        match self.peek() {
            Token::Name(n) => {
                let n = n.clone();
                if let Some((_, what)) = NOT_YET.iter().find(|(w, _)| *w == n) {
                    return err(self.line(), format!("{what} are not supported yet"));
                }
                self.at += 1;
                Ok(n)
            }
            _ => self.fail("a name"),
        }
    }
    /// Things separated by commas, up to a closing sign.
    fn list<T>(&mut self, close: &'static str, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut out = vec![];
        while !self.eat(close) {
            out.push(one(self)?);
            if !self.eat(",") {
                self.expect(close)?;
                break;
            }
        }
        Ok(out)
    }

    fn item(&mut self) -> Res<Item> {
        let promises = self.promises()?;
        self.eat_word("pub");
        let line = self.line();
        let kind = self.function_kind();
        if kind != (false, false) && !self.is_word("fn") {
            return self.fail("'fn'");
        }
        let word = self.name()?;
        if promises != Promises::default() && word != "fn" {
            return err(line, "only functions make promises");
        }
        Ok(match word.as_str() {
            "fn" => Item::Function(Rc::new(self.function(line, promises, kind)?)),
            "spec" => {
                self.word("fn")?;
                let name = self.name()?;
                let params = self.params(false)?;
                self.expect("->")?;
                let ret = self.ty()?;
                let decreases = if self.eat_word("decreases") { Some(self.clause()?.remove(0)) } else { None };
                let body = self.block_expr()?;
                Item::Spec(Rc::new(SpecFunction { line, name, params, ret, decreases, body }))
            }
            "lemma" => {
                let name = self.name()?;
                let params = self.params(false)?;
                let contract = self.contract()?;
                let body = self.proof()?;
                Item::Lemma(Rc::new(Lemma { line, name, params, contract, body }))
            }
            "struct" | "enum" => Item::Type(Rc::new(self.type_def(line, word == "enum")?)),
            "impl" => {
                let generics = self.generics()?;
                let mut target = self.ty()?;
                let mut of = None;
                if self.eat_word("for") {
                    let TyExpr::Name(name, _) = target else { return err(line, "this is not a trait") };
                    of = Some(name);
                    target = self.ty()?;
                }
                Item::Impl(Rc::new(Impl { line, generics, of, target, functions: self.functions()? }))
            }
            "trait" => {
                let name = self.name()?;
                Item::Trait(line, name, self.functions()?)
            }
            "const" => {
                let name = self.name()?;
                self.expect(":")?;
                let ty = self.ty()?;
                self.expect("=")?;
                let value = self.expr()?;
                self.expect(";")?;
                Item::Const(line, name, ty, value)
            }
            w => return err(line, format!("expected an item such as 'fn', found '{w}'")),
        })
    }

    fn promises(&mut self) -> Res<Promises> {
        let mut out = Promises::default();
        while self.eat("#") {
            self.expect("[")?;
            let line = self.line();
            match self.name()?.as_str() {
                "never_panics" => out.never_panics = true,
                "total" => (out.total, out.never_panics) = (true, true),
                "io" => out.io = true,
                w => return err(line, format!("unknown attribute '{w}'")),
            }
            self.expect("]")?;
        }
        Ok(out)
    }

    fn functions(&mut self) -> Res<Vec<Rc<Function>>> {
        self.expect("{")?;
        let mut out = vec![];
        while !self.eat("}") {
            let promises = self.promises()?;
            self.eat_word("pub");
            let line = self.line();
            let kind = self.function_kind();
            self.word("fn")?;
            out.push(Rc::new(self.function(line, promises, kind)?));
        }
        Ok(out)
    }

    /// Whether it is unsafe, and whether it is async.
    fn function_kind(&mut self) -> (bool, bool) {
        let is_async = self.eat_word("async");
        (self.eat_word("unsafe"), is_async)
    }
    fn function(&mut self, line: u32, promises: Promises, (is_unsafe, is_async): (bool, bool)) -> Res<Function> {
        let name = self.name()?;
        let generics = self.generics()?;
        let params = self.params(true)?;
        let ret = if self.eat("->") { self.ty()? } else { TyExpr::Unit };
        let contract = self.contract()?;
        let body = if self.eat(";") { None } else { Some(self.block()?) };
        Ok(Function { line, name, generics, params, ret, contract, promises, is_unsafe, is_async, body })
    }

    fn generics(&mut self) -> Res<Vec<Generic>> {
        if !self.eat("<") {
            return Ok(vec![]);
        }
        self.list(">", |p| {
            let name = p.name()?;
            let mut bounds = vec![];
            if p.eat(":") {
                loop {
                    bounds.push(p.name()?);
                    // The types a closure takes and returns only tell the reader.
                    if p.eat("(") {
                        p.list(")", Self::ty)?;
                        if p.eat("->") {
                            p.ty()?;
                        }
                    }
                    if !p.eat("+") {
                        break;
                    }
                }
            }
            Ok(Generic { name, bounds })
        })
    }

    fn params(&mut self, with_self: bool) -> Res<Vec<Param>> {
        self.expect("(")?;
        let own = || TyExpr::Name("Self".into(), vec![]);
        self.list(")", |p| {
            if with_self {
                let start = p.at;
                let by_ref = p.eat("&");
                let mutable = p.eat_word("mut");
                if p.eat_word("self") {
                    let ty = if by_ref { TyExpr::Ref(mutable, Box::new(own())) } else { own() };
                    return Ok(Param { name: "self".into(), mutable: mutable && !by_ref, ty });
                }
                p.at = start;
            }
            p.param()
        })
    }
    fn param(&mut self) -> Res<Param> {
        let mutable = self.eat_word("mut");
        let name = self.name()?;
        self.expect(":")?;
        Ok(Param { name, mutable, ty: self.ty()? })
    }

    fn contract(&mut self) -> Res<Contract> {
        let mut out = Contract::default();
        loop {
            if self.eat_word("requires") {
                out.requires.extend(self.clause()?);
            } else if self.eat_word("ensures") {
                out.ensures.extend(self.clause()?);
            } else if self.eat_word("decreases") {
                out.decreases = Some(self.clause()?.remove(0));
            } else {
                return Ok(out);
            }
        }
    }

    /// `{ a, b }` with at least one formula.
    fn clause(&mut self) -> Res<Vec<Expr>> {
        let plain = std::mem::replace(&mut self.plain, false);
        self.expect("{")?;
        let out = self.list("}", Self::expr)?;
        self.plain = plain;
        if out.is_empty() { self.fail("a formula") } else { Ok(out) }
    }

    fn loop_spec(&mut self) -> Res<LoopSpec> {
        let mut out = LoopSpec::default();
        loop {
            if self.eat_word("invariant") {
                out.invariants.extend(self.clause()?);
            } else if self.eat_word("decreases") {
                out.decreases = Some(Rc::new(self.clause()?.remove(0)));
            } else {
                return Ok(out);
            }
        }
    }

    fn type_def(&mut self, line: u32, is_enum: bool) -> Res<TypeDef> {
        let name = self.name()?;
        let generics = self.generics()?;
        let field = |p: &mut Self| {
            p.eat_word("pub");
            let name = p.name()?;
            p.expect(":")?;
            Ok((name, p.ty()?))
        };
        let mut variants = vec![];
        if is_enum {
            self.expect("{")?;
            variants = self.list("}", |p| {
                let name = p.name()?;
                let types = if p.eat("(") { p.list(")", Self::ty)? } else { vec![] };
                Ok((name, types.into_iter().enumerate().map(|(i, t)| (i.to_string(), t)).collect()))
            })?;
            if variants.is_empty() {
                return err(line, "an enum needs a variant");
            }
        } else if self.eat("{") {
            variants.push((name.clone(), self.list("}", field)?));
        } else {
            self.expect(";")?;
            variants.push((name.clone(), vec![]));
        }
        let mut invariants = vec![];
        while self.eat_word("invariant") {
            invariants.extend(self.clause()?);
        }
        Ok(TypeDef { line, name, generics, is_enum, variants, invariants })
    }

    pub(super) fn ty(&mut self) -> Res<TyExpr> {
        if self.eat("&") {
            let mutable = self.eat_word("mut");
            return Ok(TyExpr::Ref(mutable, Box::new(self.ty()?)));
        }
        if self.eat("*") {
            return err(self.line(), "raw pointers are not supported yet");
        }
        if self.eat("!") {
            return Ok(TyExpr::Never);
        }
        if self.eat("(") {
            self.expect(")")?;
            return Ok(TyExpr::Unit);
        }
        if self.eat("[") {
            let of = Box::new(self.ty()?);
            if self.eat(";") {
                let n = Rc::new(self.expr()?);
                self.expect("]")?;
                return Ok(TyExpr::Array(of, n));
            }
            self.expect("]")?;
            return Ok(TyExpr::Slice(of));
        }
        let name = self.name()?;
        let args = if self.eat("<") { self.list(">", Self::ty)? } else { vec![] };
        Ok(TyExpr::Name(name, args))
    }

    fn proof(&mut self) -> Res<Vec<ProofStmt>> {
        let plain = std::mem::replace(&mut self.plain, false);
        self.expect("{")?;
        let mut out = vec![];
        while !self.eat("}") {
            let line = self.line();
            if self.eat_word("assert") {
                let claims = self.clause()?;
                if self.eat_word("by") {
                    let [claim] = claims.as_slice() else { return err(line, "'by' proves one claim at a time") };
                    out.push(ProofStmt::AssertBy(claim.clone(), self.proof()?));
                } else {
                    out.extend(claims.into_iter().map(ProofStmt::Assert));
                }
                self.eat(";");
            } else if self.eat_word("let") {
                let name = self.name()?;
                self.expect("=")?;
                out.push(ProofStmt::Let(line, name, self.expr()?));
                self.expect(";")?;
            } else if self.eat_word("if") {
                out.push(self.proof_if()?);
            } else {
                let name = self.name()?;
                self.expect("(")?;
                out.push(ProofStmt::Lemma(line, name, self.list(")", Self::expr)?));
                self.expect(";")?;
            }
        }
        self.plain = plain;
        Ok(out)
    }
    fn proof_if(&mut self) -> Res<ProofStmt> {
        let c = self.condition()?;
        let yes = self.proof()?;
        let no = if !self.eat_word("else") {
            vec![]
        } else if self.eat_word("if") {
            vec![self.proof_if()?]
        } else {
            self.proof()?
        };
        Ok(ProofStmt::If(c, yes, no))
    }

    fn condition(&mut self) -> Res<Expr> {
        let plain = std::mem::replace(&mut self.plain, true);
        let c = self.expr();
        self.plain = plain;
        c
    }
}
