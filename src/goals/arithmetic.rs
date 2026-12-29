//! What the operators of the program compute.

use super::*;
use crate::mir::IntTy;
use crate::syntax::BinOp;

pub fn what(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "that this addition does not overflow",
        BinOp::Sub => "that this subtraction does not overflow",
        BinOp::Mul => "that this multiplication does not overflow",
        BinOp::Div | BinOp::Rem => "that this division has a result",
        BinOp::Shl | BinOp::Shr => "that this shift is by less than the number of bits",
        _ => "",
    }
}

/// When the operator works. This has to agree with the interpreter and both backends.
pub fn fits(op: BinOp, a: Term, b: Term, t: IntTy) -> Term {
    let inside = |x: Term| and(le(int(t.min()), x), le(x, int(t.max())));
    match op {
        BinOp::Add => inside(add(a, b)),
        BinOp::Sub => inside(sub(a, b)),
        BinOp::Mul => inside(mul(a, b)),
        BinOp::Div | BinOp::Rem => {
            let some = not(eq(b, int(0)));
            if t.signed { and(some, not(and(eq(a, int(t.min())), eq(b, int(-1))))) } else { some }
        }
        BinOp::Shl | BinOp::Shr => and(le(int(0), b), lt(b, int(i128::from(t.bits)))),
        _ => boolean(true),
    }
}

/// The number with the same lowest bits that fits into the type.
pub fn wrap(x: Term, t: IntTy) -> Term {
    if let Some(n) = x.as_int() {
        return int(t.wrap(n));
    }
    let inside = and(le(int(t.min()), x), le(x, int(t.max())));
    let min = int(t.min());
    ite(inside, x, add(modulo(sub(x, min), int(1 << t.bits)), min))
}

/// Comparisons and connectives of bools.
pub fn truth(op: BinOp, a: Term, b: Term) -> Term {
    match op {
        BinOp::Eq => eq(a, b),
        BinOp::Ne | BinOp::BitXor => not(eq(a, b)),
        BinOp::BitAnd => and(a, b),
        BinOp::BitOr => or(a, b),
        _ => panic!("{op:?} of bools"),
    }
}

impl Exec<'_> {
    /// The result without a limit on its size, where the operator works.
    pub fn exact(&self, s: &mut State, op: BinOp, a: Term, b: Term, t: IntTy) -> Term {
        match op {
            BinOp::Add => add(a, b),
            BinOp::Sub => sub(a, b),
            BinOp::Mul => mul(a, b),
            // Rounds towards zero, while the logic only divides by positive numbers and
            // rounds down.
            BinOp::Div | BinOp::Rem => {
                let abs = |x: Term| if t.signed { ite(le(int(0), x), x, neg(x)) } else { x };
                let (x, y) = (abs(a), abs(b));
                if op == BinOp::Rem {
                    let r = modulo(x, y);
                    if t.signed { ite(le(int(0), a), r, neg(r)) } else { r }
                } else {
                    let q = div(x, y);
                    if t.signed { ite(eq(le(int(0), a), lt(int(0), b)), q, neg(q)) } else { q }
                }
            }
            BinOp::Shl | BinOp::Shr => match b.as_int() {
                Some(n) if (0..i128::from(t.bits)).contains(&n) => {
                    if op == BinOp::Shl { wrap(mul(a, int(1 << n)), t) } else { div(a, int(1 << n)) }
                }
                _ => self.unknown(s, "shifted", &Ty::Int(t)).now,
            },
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let op = match op {
                    BinOp::BitAnd => Op::BitAnd,
                    BinOp::BitOr => Op::BitOr,
                    _ => Op::BitXor,
                };
                let r = bits(op, a, b);
                self.specs.typed(r, &Ty::Int(t)).into_iter().for_each(|f| s.learn(f));
                r
            }
            BinOp::Eq => eq(a, b),
            BinOp::Ne => not(eq(a, b)),
            BinOp::Lt => lt(a, b),
            BinOp::Le => le(a, b),
            BinOp::Gt => lt(b, a),
            BinOp::Ge => le(b, a),
            BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Join => unreachable!("{op:?} is not in MIR"),
        }
    }
}
