//! What the operators mean, as facts a proof may use. Trusted. The tests try every
//! one of these on many small values.

use crate::logic::*;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Axiom {
    /// An `if` is one of its branches.
    Ite(Term),
    /// Two integers are equal, or one is smaller.
    Order(Term, Term),
    /// A quotient and its remainder.
    Division(Term, Term),
    /// The product of two integers that are not negative is not negative either.
    Product(Term, Term),
    /// Bounds for a bit operation.
    Bits(Term),
    /// Lengths are not negative, and those of parts depend on the whole.
    Length(Term),
    /// What is found in a sequence that is built from others.
    Element(Term),
    /// Sequences are equal, or differ in length or somewhere inside.
    Different(Term, Term),
    /// A sequence is its first `n` elements and the rest.
    Halves(Term, Term),
    /// Taking one more element.
    TakeMore(Term, Term),
    /// Dropping one element less.
    DropLess(Term, Term),
    /// `take` or `drop` of a sequence that is built from others.
    Part(Term),
    /// A value is one of the variants of its type, and only one.
    Variants(Term),
    /// A value of a variant is that variant with its fields.
    Fields(Term, u32),
    /// Heights are not negative, and what is inside of a value is less high.
    Height(Term),
}

impl Axiom {
    pub fn subjects(&self) -> Vec<Term> {
        match *self {
            Axiom::Ite(t) | Axiom::Bits(t) | Axiom::Length(t) | Axiom::Element(t) | Axiom::Part(t) | Axiom::Variants(t) | Axiom::Fields(t, _) | Axiom::Height(t) => vec![t],
            Axiom::Order(a, b) | Axiom::Division(a, b) | Axiom::Product(a, b) | Axiom::Different(a, b) => vec![a, b],
            Axiom::Halves(a, b) | Axiom::TakeMore(a, b) | Axiom::DropLess(a, b) => vec![a, b],
        }
    }

    /// Fails for terms the axiom does not apply to.
    pub fn statement(&self) -> Result<Term, String> {
        let wrong = |t: Term| Err(format!("no axiom of this kind for {t}"));
        let is_int = |t: Term| t.sort() == Sort::Int;
        let is_seq = |t: Term| matches!(t.sort(), Sort::Seq(_));
        let zero = int(0);
        Ok(match *self {
            Axiom::Ite(t) => {
                let n = t.node();
                if n.op != Op::Ite {
                    return wrong(t);
                }
                let [c, a, b] = n.args[..] else { return wrong(t) };
                or(and(c, eq(t, a)), and(not(c), eq(t, b)))
            }
            Axiom::Order(a, b) if is_int(a) && is_int(b) => any([eq(a, b), lt(a, b), lt(b, a)]),
            Axiom::Division(a, b) if is_int(a) && is_int(b) => {
                let (q, r) = (div(a, b), modulo(a, b));
                implies(lt(zero, b), all([eq(a, add(mul(b, q), r)), le(zero, r), lt(r, b)]))
            }
            Axiom::Product(a, b) if is_int(a) && is_int(b) => implies(and(le(zero, a), le(zero, b)), le(zero, mul(a, b))),
            Axiom::Bits(t) => {
                let n = t.node();
                let [a, b] = n.args[..] else { return wrong(t) };
                let bounds = match n.op {
                    Op::BitAnd => all([le(zero, t), le(t, a), le(t, b)]),
                    Op::BitOr => all([le(a, t), le(b, t), le(t, add(a, b))]),
                    Op::BitXor => all([le(zero, t), le(t, add(a, b))]),
                    _ => return wrong(t),
                };
                implies(and(le(zero, a), le(zero, b)), bounds)
            }
            Axiom::Length(s) if is_seq(s) => {
                let n = s.node();
                let whole = match n.op {
                    Op::Take | Op::Drop => len(n.args[0]),
                    _ => return Ok(le(zero, len(s))),
                };
                let k = n.args[1];
                let clamped = ite(lt(k, zero), zero, ite(le(k, whole), k, whole));
                let l = if n.op == Op::Take { clamped } else { sub(whole, clamped) };
                // As cases, so that no `if` is left to be dealt with.
                let exact = |c: Term, l: Term| and(c, eq(len(s), l));
                let (none, some, most) = if n.op == Op::Take { (zero, k, whole) } else { (whole, sub(whole, k), zero) };
                debug_assert!(l.sort() == Sort::Int);
                all([le(zero, whole), any([exact(lt(k, zero), none), exact(and(le(zero, k), le(k, whole)), some), exact(lt(whole, k), most)])])
            }
            Axiom::Element(t) => {
                let n = t.node();
                if n.op != Op::Get {
                    return wrong(t);
                }
                let (s, j) = (n.args[0], n.args[1]);
                let m = s.node();
                let inside = |s: Term| and(le(zero, j), lt(j, len(s)));
                match m.op {
                    Op::Update => {
                        let (old, i, x) = (m.args[0], m.args[1], m.args[2]);
                        let here = and(eq(i, j), inside(old));
                        or(and(here, eq(t, x)), and(not(here), eq(t, get(old, j))))
                    }
                    Op::Take => implies(inside(s), eq(t, get(m.args[0], j))),
                    Op::Drop => {
                        let k = m.args[1];
                        all([
                            implies(and(inside(s), le(zero, k)), eq(t, get(m.args[0], add(j, k)))),
                            implies(lt(k, zero), eq(t, get(m.args[0], j))),
                        ])
                    }
                    Op::Append => {
                        let (a, b) = (m.args[0], m.args[1]);
                        let k = sub(j, len(a));
                        and(implies(inside(a), eq(t, get(a, j))), implies(and(le(zero, k), lt(k, len(b))), eq(t, get(b, k))))
                    }
                    Op::Unit => implies(eq(j, zero), eq(t, m.args[0])),
                    Op::Ite => or(and(m.args[0], eq(t, get(m.args[1], j))), and(not(m.args[0]), eq(t, get(m.args[2], j)))),
                    _ => return wrong(t),
                }
            }
            Axiom::Different(s, t) if is_seq(s) && s.sort() == t.sort() => {
                let d = diff(s, t);
                let differ = all([le(zero, d), lt(d, len(s)), not(eq(get(s, d), get(t, d)))]);
                any([eq(s, t), not(eq(len(s), len(t))), differ])
            }
            Axiom::Halves(s, n) if is_seq(s) && is_int(n) => eq(s, append(take(s, n), drop(s, n))),
            Axiom::TakeMore(s, n) if is_seq(s) && is_int(n) => {
                let more = append(take(s, n), unit(get(s, n)));
                implies(and(le(zero, n), lt(n, len(s))), eq(take(s, add(n, int(1))), more))
            }
            Axiom::DropLess(s, n) if is_seq(s) && is_int(n) => {
                let less = append(unit(get(s, n)), drop(s, add(n, int(1))));
                implies(and(le(zero, n), lt(n, len(s))), eq(drop(s, n), less))
            }
            Axiom::Part(t) => part(t).ok_or(format!("no axiom of this kind for {t}"))?,
            Axiom::Variants(x) if matches!(x.sort(), Sort::Data(_)) => {
                let count = data(&x.sort()).variants.len() as u32;
                let one = any((0..count).map(|v| is(x, v)));
                let pairs = (0..count).flat_map(|v| (0..v).map(move |w| (v, w)));
                all([one].into_iter().chain(pairs.map(|(v, w)| or(not(is(x, v)), not(is(x, w))))))
            }
            Axiom::Fields(x, v) if matches!(x.sort(), Sort::Data(_)) => {
                let sort = x.sort();
                let Some((_, fields)) = data(&sort).variants.get(v as usize).cloned() else { return wrong(x) };
                let fields = (0..fields.len() as u32).map(|i| field(x, v, i)).collect();
                implies(is(x, v), eq(x, ctor(&sort, v, fields)))
            }
            Axiom::Height(x) if matches!(x.sort(), Sort::Data(_) | Sort::Seq(_)) => {
                let n = x.node();
                let nested = |t: &Term| matches!(t.sort(), Sort::Data(_) | Sort::Seq(_));
                let below = |inner: Term, outer: Term| lt(height(inner), height(outer));
                let place = match n.op {
                    Op::Field(v, _) => implies(is(n.args[0], v), below(x, n.args[0])),
                    Op::Get => implies(and(le(zero, n.args[1]), lt(n.args[1], len(n.args[0]))), below(x, n.args[0])),
                    Op::Take | Op::Drop => le(height(x), height(n.args[0])),
                    Op::Append => all(n.args.iter().map(|a| le(height(*a), height(x)))),
                    Op::Ctor(_) | Op::Unit => all(n.args.iter().filter(|a| nested(a)).map(|a| below(*a, x))),
                    _ => boolean(true),
                };
                and(le(zero, height(x)), place)
            }
            Axiom::Order(t, _) | Axiom::Division(t, _) | Axiom::Product(t, _) | Axiom::Length(t) | Axiom::Different(t, _) => return wrong(t),
            Axiom::Halves(t, _) | Axiom::TakeMore(t, _) | Axiom::DropLess(t, _) | Axiom::Variants(t) | Axiom::Fields(t, _) | Axiom::Height(t) => return wrong(t),
        })
    }
}

fn part(t: Term) -> Option<Term> {
    let n = t.node();
    let taking = match n.op {
        Op::Take => true,
        Op::Drop => false,
        _ => return None,
    };
    let (s, k, zero) = (n.args[0], n.args[1], int(0));
    let m = s.node();
    Some(match m.op {
        Op::Take => {
            let (s, l) = (m.args[0], m.args[1]);
            if taking { implies(le(k, l), eq(t, take(s, k))) } else { implies(le(zero, k), eq(t, take(drop(s, k), sub(l, k)))) }
        }
        Op::Drop if !taking => implies(and(le(zero, k), le(zero, m.args[1])), eq(t, drop(m.args[0], add(m.args[1], k)))),
        Op::Append => {
            let (a, b) = (m.args[0], m.args[1]);
            let rest = sub(k, len(a));
            let (short, long) = if taking { (take(a, k), append(a, take(b, rest))) } else { (append(drop(a, k), b), drop(b, rest)) };
            and(implies(le(k, len(a)), eq(t, short)), implies(le(len(a), k), eq(t, long)))
        }
        Op::Update => {
            let (s, i, x) = (m.args[0], m.args[1], m.args[2]);
            if taking {
                let inside = and(le(zero, i), lt(i, k));
                and(implies(inside, eq(t, update(take(s, k), i, x))), implies(not(inside), eq(t, take(s, k))))
            } else {
                let after = and(le(zero, k), le(k, i));
                and(implies(after, eq(t, update(drop(s, k), sub(i, k), x))), implies(and(lt(i, k), le(zero, i)), eq(t, drop(s, k))))
            }
        }
        _ => return None,
    })
}
