//! Expressions and blocks.

use super::*;

/// Operators by how tightly they bind, loosest first.
const LEVELS: [&[(&str, BinOp)]; 9] = [
    &[("||", BinOp::Or)],
    &[("&&", BinOp::And)],
    &[("==", BinOp::Eq), ("!=", BinOp::Ne), ("<=", BinOp::Le), (">=", BinOp::Ge), ("<", BinOp::Lt), (">", BinOp::Gt)],
    &[("|", BinOp::BitOr)],
    &[("^", BinOp::BitXor)],
    &[("&", BinOp::BitAnd)],
    &[("<<", BinOp::Shl), (">>", BinOp::Shr)],
    &[("+", BinOp::Add), ("-", BinOp::Sub), ("++", BinOp::Join)],
    &[("*", BinOp::Mul), ("/", BinOp::Div), ("%", BinOp::Rem)],
];
const COMPARISONS: usize = 2;
const ASSIGN: [(&str, BinOp); 10] = [
    ("+=", BinOp::Add), ("-=", BinOp::Sub), ("*=", BinOp::Mul), ("/=", BinOp::Div), ("%=", BinOp::Rem),
    ("&=", BinOp::BitAnd), ("|=", BinOp::BitOr), ("^=", BinOp::BitXor), ("<<=", BinOp::Shl), (">>=", BinOp::Shr),
];

fn sub(e: Expr) -> Rc<Expr> {
    Rc::new(e)
}

impl Parser {
    pub(super) fn expr(&mut self) -> Res<Expr> {
        let line = self.line();
        let left = self.implication()?;
        if self.eat("=") {
            let right = self.expr()?;
            return Ok(Expr { line, kind: Kind::Assign(sub(left), sub(right)) });
        }
        for (sign, op) in ASSIGN {
            if self.eat(sign) {
                let right = self.expr()?;
                return Ok(Expr { line, kind: Kind::AssignOp(op, sub(left), sub(right)) });
            }
        }
        Ok(left)
    }

    fn implication(&mut self) -> Res<Expr> {
        let line = self.line();
        let left = self.binary(0)?;
        if self.eat("==>") {
            let right = self.implication()?;
            return Ok(Expr { line, kind: Kind::Binary(BinOp::Implies, sub(left), sub(right)) });
        }
        Ok(left)
    }

    fn binary(&mut self, level: usize) -> Res<Expr> {
        if level == LEVELS.len() {
            return self.cast();
        }
        let mut left = self.binary(level + 1)?;
        loop {
            let line = self.line();
            if level == COMPARISONS && self.eat_word("is") {
                let name = self.name()?;
                left = Expr { line, kind: Kind::Is(sub(left), name) };
                continue;
            }
            let Some((_, op)) = LEVELS[level].iter().find(|(s, _)| self.is(s)) else { return Ok(left) };
            self.at += 1;
            let right = self.binary(level + 1)?;
            left = Expr { line, kind: Kind::Binary(*op, sub(left), sub(right)) };
            if level == COMPARISONS && LEVELS[level].iter().any(|(s, _)| self.is(s)) {
                return err(line, "comparisons cannot be chained");
            }
        }
    }

    fn cast(&mut self) -> Res<Expr> {
        let mut e = self.unary()?;
        while self.is_word("as") {
            let line = self.line();
            self.at += 1;
            e = Expr { line, kind: Kind::Cast(sub(e), self.ty()?) };
        }
        Ok(e)
    }

    fn unary(&mut self) -> Res<Expr> {
        let line = self.line();
        for (sign, op) in [("-", UnOp::Neg), ("!", UnOp::Not), ("*", UnOp::Deref)] {
            if self.eat(sign) {
                let e = self.unary()?;
                return Ok(match (op, &e.kind) {
                    (UnOp::Neg, Kind::Int(n, t)) => Expr { line, kind: Kind::Int(-n, t.clone()) },
                    _ => Expr { line, kind: Kind::Unary(op, sub(e)) },
                });
            }
        }
        if self.eat("&") {
            let mutable = self.eat_word("mut");
            return Ok(Expr { line, kind: Kind::Ref(mutable, sub(self.unary()?)) });
        }
        self.postfix()
    }

    fn arguments(&mut self) -> Res<Vec<Expr>> {
        let plain = std::mem::replace(&mut self.plain, false);
        let out = self.list(")", Self::expr);
        self.plain = plain;
        out
    }

    fn postfix(&mut self) -> Res<Expr> {
        let mut e = self.primary()?;
        loop {
            let line = self.line();
            let kind = if self.eat("(") {
                Kind::Call(sub(e), self.arguments()?)
            } else if self.eat("[") {
                let plain = std::mem::replace(&mut self.plain, false);
                let from = if self.is("..") { None } else { Some(sub(self.expr()?)) };
                let kind = if self.eat("..") {
                    let to = if self.is("]") { None } else { Some(sub(self.expr()?)) };
                    Kind::Range(sub(e), from, to)
                } else {
                    Kind::Index(sub(e), from.unwrap())
                };
                self.plain = plain;
                self.expect("]")?;
                kind
            } else if self.eat(".") {
                let name = match self.peek() {
                    Token::Int(n, None) => {
                        let n = n.to_string();
                        self.at += 1;
                        n
                    }
                    _ => self.name()?,
                };
                if name == "await" && !self.is("(") {
                    Kind::Await(sub(e))
                } else if self.eat("(") { Kind::Method(sub(e), name, self.arguments()?) } else { Kind::Field(sub(e), name) }
            } else if self.is("?") {
                return err(line, "'?' is not supported yet");
            } else {
                return Ok(e);
            };
            e = Expr { line, kind };
        }
    }

    fn primary(&mut self) -> Res<Expr> {
        let line = self.line();
        let kind = match self.peek().clone() {
            Token::Int(n, t) => {
                self.at += 1;
                Kind::Int(n, t)
            }
            Token::Float(n, t) => {
                self.at += 1;
                Kind::Float(n, t)
            }
            Token::Bytes(s) => {
                self.at += 1;
                Kind::Bytes(s)
            }
            Token::Sign("(") => {
                self.at += 1;
                let plain = std::mem::replace(&mut self.plain, false);
                let e = self.expr()?;
                self.plain = plain;
                self.expect(")")?;
                e.kind
            }
            Token::Sign("[") => {
                self.at += 1;
                let plain = std::mem::replace(&mut self.plain, false);
                let kind = self.array()?;
                self.plain = plain;
                kind
            }
            Token::Sign("{") => Kind::Block(self.block()?),
            Token::Sign("|" | "||") => self.closure()?,
            Token::Name(word) => return self.word_expr(line, &word),
            _ => return self.fail("an expression"),
        };
        Ok(Expr { line, kind })
    }

    fn array(&mut self) -> Res<Kind> {
        if self.eat("]") {
            return Ok(Kind::Array(vec![]));
        }
        let first = self.expr()?;
        if self.eat(";") {
            let n = self.expr()?;
            self.expect("]")?;
            return Ok(Kind::Repeat(sub(first), sub(n)));
        }
        let mut all = vec![first];
        if self.eat(",") {
            all.extend(self.list("]", Self::expr)?);
        } else {
            self.expect("]")?;
        }
        Ok(Kind::Array(all))
    }

    fn closure(&mut self) -> Res<Kind> {
        let params = if self.eat("||") {
            vec![]
        } else {
            self.expect("|")?;
            self.list("|", Self::param)?
        };
        let ret = if self.eat("->") { Some(self.ty()?) } else { None };
        let contract = self.contract()?;
        let body = self.expr()?;
        Ok(Kind::Closure(Rc::new(Closure { params, ret, contract, body })))
    }

    fn word_expr(&mut self, line: u32, word: &str) -> Res<Expr> {
        let start = self.at;
        self.at += 1;
        let kind = match word {
            "true" => Kind::Bool(true),
            "false" => Kind::Bool(false),
            "if" => {
                let c = self.condition()?;
                let yes = self.block()?;
                let no = if !self.eat_word("else") {
                    None
                } else if self.is_word("if") {
                    Some(sub(self.primary()?))
                } else {
                    Some(sub(self.block_expr()?))
                };
                Kind::If(sub(c), yes, no)
            }
            "while" => {
                let c = self.condition()?;
                Kind::While(sub(c), self.loop_spec()?, self.block()?)
            }
            "loop" => Kind::Loop(self.loop_spec()?, self.block()?),
            "for" => {
                let name = self.name()?;
                self.word("in")?;
                let from = self.condition()?;
                self.expect("..")?;
                let to = self.condition()?;
                Kind::For(name, sub(from), sub(to), self.loop_spec()?, self.block()?)
            }
            "match" => {
                let value = self.condition()?;
                self.expect("{")?;
                let plain = std::mem::replace(&mut self.plain, false);
                let mut arms = vec![];
                while !self.eat("}") {
                    let line = self.line();
                    let pattern = self.pattern()?;
                    self.expect("=>")?;
                    let body = self.expr()?;
                    let is_block = matches!(body.kind, Kind::Block(_) | Kind::Unsafe(_));
                    arms.push(Arm { line, pattern, body });
                    if !self.eat(",") && !is_block && !self.is("}") {
                        return self.fail("','");
                    }
                }
                self.plain = plain;
                Kind::Match(sub(value), arms)
            }
            "return" => {
                let empty = self.is(";") || self.is("}") || self.is(",");
                Kind::Return(if empty { None } else { Some(sub(self.expr()?)) })
            }
            "unsafe" => Kind::Unsafe(self.block()?),
            "break" => Kind::Break,
            "continue" => Kind::Continue,
            "forall" | "exists" => {
                self.expect("|")?;
                let name = self.name()?;
                self.expect(":")?;
                let ty = self.ty()?;
                self.expect("|")?;
                let body = sub(self.expr()?);
                if word == "forall" { Kind::Forall(name, ty, body) } else { Kind::Exists(name, ty, body) }
            }
            "panic" | "assert" | "print" | "read" if self.is("!") => {
                self.at += 1;
                self.expect("(")?;
                let mut args = self.arguments()?;
                match (word, args.len()) {
                    ("panic", 0) => Kind::Panic,
                    ("assert", 1) => Kind::Assert(sub(args.remove(0))),
                    ("print", 1) => Kind::Print(sub(args.remove(0))),
                    ("read", 1) => Kind::Read(sub(args.remove(0))),
                    _ => return err(line, format!("wrong number of arguments for {word}!")),
                }
            }
            _ => {
                self.at = start;
                return self.path(line);
            }
        };
        Ok(Expr { line, kind })
    }

    fn path(&mut self, line: u32) -> Res<Expr> {
        let mut names = vec![self.name()?];
        let mut types = vec![];
        while self.eat("::") {
            if self.eat("<") {
                types = self.list(">", Self::ty)?;
            } else {
                names.push(self.name()?);
            }
        }
        let starts_struct = names.len() == 1 && names[0].starts_with(char::is_uppercase) && !self.plain && self.is("{");
        if starts_struct {
            self.at += 1;
            let fields = self.list("}", |p| {
                let line = p.line();
                let name = p.name()?;
                let value = if p.eat(":") { p.expr()? } else { Expr { line, kind: Kind::Path(vec![name.clone()], vec![]) } };
                Ok((name, value))
            })?;
            return Ok(Expr { line, kind: Kind::Struct(names.remove(0), types, fields) });
        }
        Ok(Expr { line, kind: Kind::Path(names, types) })
    }

    fn pattern(&mut self) -> Res<Pattern> {
        let negative = self.eat("-");
        if let Token::Int(n, _) = *self.peek() {
            self.at += 1;
            return Ok(Pattern::Int(if negative { -n } else { n }));
        }
        let mut name = self.name()?;
        match name.as_str() {
            "_" => return Ok(Pattern::Any),
            "true" | "false" => return Ok(Pattern::Bool(name == "true")),
            _ => {}
        }
        let mut qualified = false;
        while self.eat("::") {
            name = self.name()?;
            qualified = true;
        }
        if self.eat("(") {
            let one = |p: &mut Self| Ok(Some(p.name()?).filter(|n| n != "_"));
            return Ok(Pattern::Variant(name, self.list(")", one)?));
        }
        let is_variant = qualified || name.starts_with(char::is_uppercase);
        Ok(if is_variant { Pattern::Variant(name, vec![]) } else { Pattern::Name(name) })
    }

    pub(super) fn block_expr(&mut self) -> Res<Expr> {
        let line = self.line();
        Ok(Expr { line, kind: Kind::Block(self.block()?) })
    }

    pub(super) fn block(&mut self) -> Res<Block> {
        let plain = std::mem::replace(&mut self.plain, false);
        self.expect("{")?;
        let mut out = Block::default();
        while !self.eat("}") {
            if self.eat(";") {
                continue;
            }
            let line = self.line();
            if self.eat_word("let") {
                out.stmts.push(self.let_stmt(line)?);
                continue;
            }
            if self.is_word("proof") {
                self.at += 1;
                out.stmts.push(Stmt::Proof(self.proof()?));
                continue;
            }
            // `if`, loops and blocks end a statement without a semicolon.
            let block_like = self.is("{") || ["if", "while", "loop", "for", "match", "unsafe"].iter().any(|w| self.is_word(w));
            let e = if block_like { self.primary()? } else { self.expr()? };
            if self.eat("}") {
                out.last = Some(sub(e));
                break;
            }
            if !block_like {
                self.expect(";")?;
            }
            out.stmts.push(Stmt::Expr(e));
        }
        self.plain = plain;
        Ok(out)
    }

    fn let_stmt(&mut self, line: u32) -> Res<Stmt> {
        let mutable = self.eat_word("mut");
        let name = self.name()?;
        if !mutable && self.eat("{") {
            let fields = self.list("}", |p| {
                let field = p.name()?;
                let to = if p.eat(":") { p.name()? } else { field.clone() };
                Ok((field, Some(to).filter(|n| n != "_")))
            })?;
            self.expect("=")?;
            let init = self.expr()?;
            self.expect(";")?;
            return Ok(Stmt::Unpack { line, name, fields, init });
        }
        let ty = if self.eat(":") { Some(self.ty()?) } else { None };
        let init = if self.eat("=") { Some(self.expr()?) } else { None };
        self.expect(";")?;
        Ok(Stmt::Let { line, name, mutable, ty, init })
    }
}
