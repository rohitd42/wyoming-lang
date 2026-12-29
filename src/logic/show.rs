//! Terms as text, for error messages.

use super::*;
use std::fmt::{Debug, Display, Formatter, Result};

impl Debug for Term {
    fn fmt(&self, f: &mut Formatter) -> Result {
        Display::fmt(self, f)
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter) -> Result {
        let n = self.node();
        let a = &n.args;
        let list = |f: &mut Formatter, xs: &[Term], between: &str| -> Result {
            for (i, x) in xs.iter().enumerate() {
                write!(f, "{}{x}", if i > 0 { between } else { "" })?;
            }
            Ok(())
        };
        let call = |f: &mut Formatter, name: &str| -> Result {
            write!(f, "{name}(")?;
            list(f, a, ", ")?;
            write!(f, ")")
        };
        match &n.op {
            Op::Var(name) => write!(f, "{}", name.split('\'').next().unwrap()),
            Op::Bound(k) => write!(f, "#{k}"),
            Op::Poly(ms, k) => sum(f, ms, *k),
            // Shown as a comparison with everything negative on the other side.
            Op::Nonneg | Op::Zero => {
                let (ms, k) = parts(a[0]);
                let side = |sign: i128| -> Vec<_> { ms.iter().filter(|(_, c)| c * sign > 0).map(|(m, c)| (m.clone(), c * sign)).collect() };
                sum(f, &side(-1), if k < 0 { -k } else { 0 })?;
                write!(f, " {} ", if n.op == Op::Zero { "==" } else { "<=" })?;
                sum(f, &side(1), k.max(0))
            }
            Op::Eq => write!(f, "{} == {}", a[0], a[1]),
            Op::True => write!(f, "true"),
            Op::False => write!(f, "false"),
            Op::Not => write!(f, "!({})", a[0]),
            Op::And | Op::Or => {
                write!(f, "(")?;
                list(f, a, if n.op == Op::And { " && " } else { " || " })?;
                write!(f, ")")
            }
            Op::Ite => write!(f, "(if {} {{ {} }} else {{ {} }})", a[0], a[1], a[2]),
            Op::Forall(name, _) => write!(f, "(forall {name}. {})", a[0]),
            Op::Div => write!(f, "({} / {})", a[0], a[1]),
            Op::Mod => write!(f, "({} % {})", a[0], a[1]),
            Op::BitAnd => write!(f, "({} & {})", a[0], a[1]),
            Op::BitOr => write!(f, "({} | {})", a[0], a[1]),
            Op::BitXor => write!(f, "({} ^ {})", a[0], a[1]),
            Op::Get => write!(f, "{}[{}]", a[0], a[1]),
            Op::Empty => write!(f, "[]"),
            Op::Unit => write!(f, "[{}]", a[0]),
            Op::Len => call(f, "len"),
            Op::Height => call(f, "height"),
            Op::Update => call(f, "update"),
            Op::Take => call(f, "take"),
            Op::Drop => call(f, "drop"),
            Op::Append => call(f, "append"),
            Op::Diff => call(f, "difference"),
            Op::Ctor(v) => call(f, &data(&n.sort).variants[*v as usize].0),
            Op::Field(v, i) => write!(f, "{}.{}", a[0], data(&a[0].sort()).variants[*v as usize].1[*i as usize].0),
            Op::Is(v) => write!(f, "({} is {})", a[0], data(&a[0].sort()).variants[*v as usize].0),
            Op::Fn(id) => call(f, &function(*id).name),
        }
    }
}

fn sum(f: &mut Formatter, ms: &[(Monomial, i128)], k: i128) -> Result {
    if ms.is_empty() {
        return write!(f, "{k}");
    }
    for (i, (m, c)) in ms.iter().enumerate() {
        match (i, *c < 0) {
            (0, false) => {}
            (0, true) => write!(f, "-")?,
            (_, false) => write!(f, " + ")?,
            (_, true) => write!(f, " - ")?,
        }
        if c.abs() != 1 {
            write!(f, "{}*", c.abs())?;
        }
        for (j, x) in m.iter().enumerate() {
            write!(f, "{}{x}", if j > 0 { "*" } else { "" })?;
        }
    }
    match k {
        0 => Ok(()),
        k if k < 0 => write!(f, " - {}", -k),
        k => write!(f, " + {k}"),
    }
}
