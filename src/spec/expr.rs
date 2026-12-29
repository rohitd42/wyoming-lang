//! Expressions of contracts and proofs.

use super::*;
use crate::float;
use crate::syntax::{BinOp, Block, Kind, Pattern, Stmt, UnOp};

impl Specs<'_> {
    pub fn term(&self, e: &Expr, env: &Env, want: Option<&Sort>) -> Res<Term> {
        self.at(e, env, want, 0)
    }

    /// `depth` counts the quantifiers around, which names their variables. The same
    /// formula has to become the same term each time.
    fn at(&self, e: &Expr, env: &Env, want: Option<&Sort>, depth: usize) -> Res<Term> {
        let line = e.line;
        let go = |e: &Expr, want: Option<&Sort>| self.at(e, env, want, depth);
        let of_sort = |e: &Expr, s: &Sort| {
            let t = go(e, Some(s))?;
            if t.sort() == *s { Ok(t) } else { err(e.line, format!("expected {}, found {}", show(s), show(&t.sort()))) }
        };
        let number = |e: &Expr| of_sort(e, &Sort::Int);
        let truth = |e: &Expr| of_sort(e, &Sort::Bool);
        let sequence = |e: &Expr, want: Option<&Sort>| {
            let t = go(e, want)?;
            if matches!(t.sort(), Sort::Seq(_)) { Ok(t) } else { err(e.line, format!("expected a sequence, found {}", show(&t.sort()))) }
        };
        Ok(match &e.kind {
            Kind::Int(n, _) => int(*n),
            Kind::Float(text, suffix) => self.literal(line, text, suffix.as_deref(), want)?,
            Kind::Bool(b) => boolean(*b),
            Kind::Bytes(b) => bytes(b),
            Kind::Path(p, _) if p.len() == 1 => {
                let name = &p[0];
                match env.get(name) {
                    Some(n) => match n.now {
                        Some(t) => t,
                        None if n.old.is_none() && n.new.is_none() => return err(line, format!("'{name}' has no value here")),
                        None => return err(line, format!("say '{name}.old' or '{name}.new' here")),
                    },
                    None => match self.module.consts.get(name) {
                        Some((n, _)) => int(*n),
                        None => return err(line, format!("unknown name '{name}'")),
                    },
                }
            }
            Kind::Path(p, _) => self.build(line, p, vec![], want)?,
            Kind::Field(x, which) => {
                if let Kind::Path(p, _) = &x.kind
                    && let ([name], "old" | "now" | "new") = (p.as_slice(), which.as_str())
                    && let Some(n) = env.get(name)
                {
                    let t = match which.as_str() {
                        "old" => n.old,
                        "now" => n.now,
                        _ => n.new,
                    };
                    return t.map_or_else(|| err(line, format!("'{name}.{which}' has no meaning here")), Ok);
                }
                let t = go(x, None)?;
                let Sort::Data(_) = t.sort() else { return err(line, format!("a {} has no field '{which}'", show(&t.sort()))) };
                let d = data(&t.sort());
                let at = d.variants[0].1.iter().position(|(n, _)| n == which).filter(|_| d.variants.len() == 1);
                match at {
                    Some(i) => field(t, 0, i as u32),
                    None => return err(line, format!("{} has no field '{which}'", d.name)),
                }
            }
            Kind::Is(x, variant) => {
                let t = go(x, None)?;
                let v = self.variant(line, &t.sort(), variant)?;
                is(t, v)
            }
            Kind::Index(s, i) => get(sequence(s, None)?, number(i)?),
            Kind::Range(s, from, to) => {
                let s = sequence(s, None)?;
                let from = from.as_ref().map_or(Ok(int(0)), |e| number(e))?;
                match to {
                    Some(to) => take(drop(s, from), sub(number(to)?, from)),
                    None => drop(s, from),
                }
            }
            Kind::Array(items) => {
                let of = if let Some(Sort::Seq(s)) = want { Some((**s).clone()) } else { None };
                let Some(first) = items.first() else {
                    return of.map_or_else(|| err(line, "it is not clear what this sequence is of"), |s| Ok(empty(s)));
                };
                let mut out = unit(go(first, of.as_ref())?);
                for x in &items[1..] {
                    out = append(out, unit(of_sort(x, &element_sort(out))?));
                }
                out
            }
            Kind::Method(x, name, args) if name == "len" && args.is_empty() => len(sequence(x, None)?),
            Kind::Call(f, args) => {
                let Kind::Path(path, _) = &f.kind else { return err(line, "only a name can be called") };
                if path.len() > 1 {
                    return self.build(line, path, args.iter().map(|a| go(a, None)).collect::<Res<_>>()?, want);
                }
                match (path[0].as_str(), args.as_slice()) {
                    ("len", [s]) => len(sequence(s, None)?),
                    ("sqrt", [x]) => {
                        let x = go(x, want)?;
                        let Some(wide) = self.is_float(x) else { return err(line, "only floats have a root here") };
                        self.float(FloatOp::Sqrt, wide, &[x])
                    }
                    // As in a program: false for a NaN, and true for both zeros.
                    ("float_eq", [a, b]) => {
                        let (x, y) = self.pair(a, b, &go, &of_sort)?;
                        let Some(wide) = self.is_float(x) else { return err(line, "'float_eq' compares floats") };
                        self.float(FloatOp::Equal, wide, &[x, y])
                    }
                    ("height", [x]) => {
                        let x = go(x, None)?;
                        if !matches!(x.sort(), Sort::Data(_) | Sort::Seq(_)) {
                            return err(line, format!("{} has no height", show(&x.sort())));
                        }
                        height(x)
                    }
                    ("take", [s, n]) => take(sequence(s, want)?, number(n)?),
                    ("drop", [s, n]) => drop(sequence(s, want)?, number(n)?),
                    ("update", [s, i, x]) => {
                        let s = sequence(s, want)?;
                        update(s, number(i)?, of_sort(x, &element_sort(s))?)
                    }
                    (name, args) => {
                        let Some(&id) = self.functions.get(name) else {
                            return err(line, format!("unknown spec function '{name}' (it has to come first)"));
                        };
                        let params = function(id).params;
                        if params.len() != args.len() {
                            return err(line, format!("'{name}' takes {} arguments", params.len()));
                        }
                        apply(id, params.iter().zip(args).map(|(p, a)| of_sort(a, &p.sort())).collect::<Res<_>>()?)
                    }
                }
            }
            // A reference is as good as what it points to, and all integers are numbers.
            Kind::Unary(UnOp::Deref, x) | Kind::Ref(_, x) => go(x, want)?,
            Kind::Cast(x, to) => {
                let x = go(x, None)?;
                let to = if let TyExpr::Name(n, _) = to { n.as_str() } else { "" };
                match (self.is_float(x), to) {
                    (Some(from), "f32" | "f64") if from == (to == "f64") => x,
                    (Some(_), "f32" | "f64") => self.float(FloatOp::Convert, to == "f64", &[x]),
                    (Some(true), "i64") => self.float(FloatOp::ToSigned, true, &[x]),
                    (Some(true), "u64" | "usize") => self.float(FloatOp::ToUnsigned, true, &[x]),
                    (Some(_), _) => return err(line, "in contracts, only an f64 can become an integer, of 64 bits"),
                    (None, "f32" | "f64") if x.sort() == Sort::Int => self.float(FloatOp::FromSigned, to == "f64", &[x]),
                    _ if x.sort() == Sort::Int => x,
                    _ => return err(line, format!("expected a number, found {}", show(&x.sort()))),
                }
            }
            Kind::Unary(UnOp::Neg, x) => {
                let x = go(x, want)?;
                match self.is_float(x) {
                    Some(wide) => {
                        let flipped = bits(Op::BitXor, self.float(FloatOp::Bits, wide, &[x]), int(float::sign(wide)));
                        self.float(FloatOp::FromBits, wide, &[flipped])
                    }
                    None if x.sort() == Sort::Int => neg(x),
                    None => return err(line, format!("expected a number, found {}", show(&x.sort()))),
                }
            }
            Kind::Unary(UnOp::Not, x) => not(truth(x)?),
            Kind::Binary(op, a, b) => match op {
                BinOp::And => and(truth(a)?, truth(b)?),
                BinOp::Or => or(truth(a)?, truth(b)?),
                BinOp::Implies => implies(truth(a)?, truth(b)?),
                BinOp::Eq | BinOp::Ne => {
                    // Whichever side knows its type tells the other.
                    let (x, y) = self.pair(a, b, &go, &of_sort)?;
                    if *op == BinOp::Eq { eq(x, y) } else { not(eq(x, y)) }
                }
                BinOp::Join => {
                    let s = sequence(a, want)?;
                    append(s, of_sort(b, &s.sort())?)
                }
                _ => {
                    let (a, b) = self.pair(a, b, &go, &of_sort)?;
                    if let Some(wide) = self.is_float(a) {
                        let (own, a, b) = match op {
                            BinOp::Add => (FloatOp::Add, a, b),
                            BinOp::Sub => (FloatOp::Sub, a, b),
                            BinOp::Mul => (FloatOp::Mul, a, b),
                            BinOp::Div => (FloatOp::Div, a, b),
                            BinOp::Lt => (FloatOp::Less, a, b),
                            BinOp::Le => (FloatOp::AtMost, a, b),
                            BinOp::Gt => (FloatOp::Less, b, a),
                            BinOp::Ge => (FloatOp::AtMost, b, a),
                            _ => return err(line, "this does not work on floats"),
                        };
                        return Ok(self.float(own, wide, &[a, b]));
                    }
                    if a.sort() != Sort::Int {
                        return err(line, format!("expected a number, found {}", show(&a.sort())));
                    }
                    match op {
                        BinOp::Add => add(a, b),
                        BinOp::Sub => sub(a, b),
                        BinOp::Mul => mul(a, b),
                        BinOp::Div => div(a, b),
                        BinOp::Rem => modulo(a, b),
                        BinOp::Lt => lt(a, b),
                        BinOp::Le => le(a, b),
                        BinOp::Gt => lt(b, a),
                        BinOp::Ge => le(b, a),
                        BinOp::BitAnd => bits(Op::BitAnd, a, b),
                        BinOp::BitOr => bits(Op::BitOr, a, b),
                        BinOp::BitXor => bits(Op::BitXor, a, b),
                        _ => return err(line, "shifts have no meaning in contracts yet"),
                    }
                }
            },
            Kind::If(c, yes, Some(no)) => {
                let c = truth(c)?;
                let a = self.block(yes, env, want, depth)?;
                let b = go(no, Some(&a.sort()))?;
                if a.sort() != b.sort() {
                    return err(line, "the branches have different types");
                }
                ite(c, a, b)
            }
            Kind::Block(b) => self.block(b, env, want, depth)?,
            Kind::Match(x, arms) => {
                let x = go(x, None)?;
                let mut out: Option<Term> = None;
                // From the last arm backwards, which catches everything that is left.
                let mut left = if let Sort::Data(_) = x.sort() { (0..data(&x.sort()).variants.len() as u32).collect() } else { vec![] };
                let mut parts = vec![];
                for arm in arms {
                    let mut env = env.clone();
                    let test = match &arm.pattern {
                        Pattern::Any => None,
                        Pattern::Name(n) => {
                            env.insert(n.clone(), Named::plain(x));
                            None
                        }
                        Pattern::Int(n) if x.sort() == Sort::Int => Some(eq(x, int(*n))),
                        Pattern::Bool(b) if x.sort() == Sort::Bool => Some(if *b { x } else { not(x) }),
                        Pattern::Variant(v, names) => {
                            let v = self.variant(arm.line, &x.sort(), v)?;
                            if data(&x.sort()).variants[v as usize].1.len() != names.len() {
                                return err(arm.line, "wrong number of fields");
                            }
                            for (i, n) in names.iter().enumerate() {
                                if let Some(n) = n {
                                    env.insert(n.clone(), Named::plain(field(x, v, i as u32)));
                                }
                            }
                            left.retain(|w| *w != v);
                            Some(is(x, v))
                        }
                        _ => return err(arm.line, "this pattern does not fit"),
                    };
                    let t = self.at(&arm.body, &env, want, depth)?;
                    parts.push((arm.line, test, t));
                }
                let covered = parts.last().is_some_and(|p| p.1.is_none()) || matches!(x.sort(), Sort::Data(_)) && left.is_empty();
                if !covered {
                    return err(line, "some values match none of the cases");
                }
                for (line, test, t) in parts.into_iter().rev() {
                    out = Some(match (out, test) {
                        (None, _) | (_, None) => t,
                        (Some(o), Some(_)) if o.sort() != t.sort() => return err(line, "the cases have different types"),
                        (Some(o), Some(c)) => ite(c, t, o),
                    });
                }
                out.unwrap()
            }
            Kind::Forall(name, ty, body) | Kind::Exists(name, ty, body) => {
                let (sort, range) = self.named_sort(line, ty)?;
                let x = var(&format!("{name}'{depth}"), sort);
                let mut env = env.clone();
                env.insert(name.clone(), Named::plain(x));
                let body = self.at(body, &env, Some(&Sort::Bool), depth + 1)?;
                if body.sort() != Sort::Bool {
                    return err(line, "a formula was expected here");
                }
                let range = all(in_range_of(x, &range));
                if matches!(e.kind, Kind::Forall(..)) { forall(x, implies(range, body)) } else { not(forall(x, implies(range, not(body)))) }
            }
            _ => return err(line, "this has no meaning in contracts and proofs"),
        })
    }

    /// Two values of the same sort. Whichever side knows its type tells the other.
    fn pair(&self, a: &Expr, b: &Expr, go: &dyn Fn(&Expr, Option<&Sort>) -> Res<Term>, of_sort: &dyn Fn(&Expr, &Sort) -> Res<Term>) -> Res<(Term, Term)> {
        let unsure = |e: &Expr| matches!(&e.kind, Kind::Float(_, None)) || matches!(&e.kind, Kind::Unary(UnOp::Neg, x) if matches!(x.kind, Kind::Float(_, None)));
        if let (true, false) = (unsure(a), unsure(b)) {
            let y = go(b, None)?;
            return Ok((of_sort(a, &y.sort())?, y));
        }
        match go(a, None) {
            Ok(x) => Ok((x, of_sort(b, &x.sort())?)),
            Err(_) => {
                let y = go(b, None)?;
                Ok((of_sort(a, &y.sort())?, y))
            }
        }
    }
    /// Whether this is a float, and one of 64 bits.
    fn is_float(&self, t: Term) -> Option<bool> {
        self.floats.iter().position(|s| *s == t.sort()).map(|i| i == 1)
    }
    fn literal(&self, line: u32, text: &str, suffix: Option<&str>, want: Option<&Sort>) -> Res<Term> {
        let wide = suffix.map_or(want != Some(&self.floats[0]), |s| s == "f64");
        let Some(bits) = float::parse(text, wide) else { return err(line, format!("{text} is not a number")) };
        Ok(self.float(FloatOp::FromBits, wide, &[int(i128::from(bits))]))
    }

    /// Definitions and a value.
    fn block(&self, b: &Block, env: &Env, want: Option<&Sort>, depth: usize) -> Res<Term> {
        let mut env = env.clone();
        for s in &b.stmts {
            let Stmt::Let { line, name, init: Some(e), .. } = s else {
                return err(b.last.as_ref().map_or(0, |e| e.line), "only definitions and a value can be here");
            };
            let t = self.at(e, &env, None, depth).map_err(|e| if e.line == 0 { crate::syntax::Error { line: *line, ..e } } else { e })?;
            env.insert(name.clone(), Named::plain(t));
        }
        match &b.last {
            Some(e) => self.at(e, &env, want, depth),
            None => Ok(self.unit()),
        }
    }

    fn variant(&self, line: u32, sort: &Sort, name: &str) -> Res<u32> {
        let Sort::Data(_) = sort else { return err(line, format!("a {} has no variants", show(sort))) };
        let d = data(sort);
        let at = d.variants.iter().position(|(n, _)| n == name);
        at.map_or_else(|| err(line, format!("{} has no variant '{name}'", d.name)), |v| Ok(v as u32))
    }

    /// A value of an enum, written `Enum::Variant(..)`.
    fn build(&self, line: u32, path: &[String], fields: Vec<Term>, want: Option<&Sort>) -> Res<Term> {
        let [of, variant] = path else { return err(line, "this path is too long") };
        let fits = |sort: &Sort| {
            let Sort::Data(_) = sort else { return None };
            let d = data(sort);
            let right_name = d.name == *of || d.name.starts_with(&format!("{of}<"));
            let v = d.variants.iter().position(|(n, _)| n == variant).filter(|_| right_name)?;
            let same = d.variants[v].1.len() == fields.len() && d.variants[v].1.iter().zip(&fields).all(|((_, s), f)| *s == f.sort());
            same.then_some(v as u32)
        };
        let adts = 0..self.module.program.adts.len() as u32;
        // Instances that differ only in the kind of integer are different types.
        let all: Vec<Sort> = want.cloned().filter(|s| fits(s).is_some()).map_or_else(|| adts.map(|i| self.sort(&Ty::Adt(i))).filter(|s| fits(s).is_some()).collect(), |s| vec![s]);
        match all.as_slice() {
            [s] => Ok(ctor(s, fits(s).unwrap(), fields)),
            [] => err(line, format!("there is no '{of}::{variant}' with these fields")),
            _ => err(line, format!("it is not clear which '{of}' this is; use 'is' and 'match' instead")),
        }
    }
}

pub fn bytes(b: &[u8]) -> Term {
    b.iter().rev().fold(empty(Sort::Int), |s, b| append(unit(int(i128::from(*b))), s))
}

pub fn show(s: &Sort) -> String {
    match s {
        Sort::Int => "a number".into(),
        Sort::Bool => "a formula".into(),
        Sort::Seq(_) => "a sequence".into(),
        Sort::Data(_) => data(s).name.clone(),
    }
}
