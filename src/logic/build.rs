//! Constructors for everything that is not an integer. Trusted, like the parent.

use super::*;

// Truth values. Formulas are kept in negation normal form.

pub fn boolean(b: bool) -> Term {
    intern(if b { Op::True } else { Op::False }, vec![], Sort::Bool)
}

pub fn not(a: Term) -> Term {
    let n = a.node();
    assert!(n.sort == Sort::Bool, "negation of {a:?}");
    match &n.op {
        Op::True => boolean(false),
        Op::False => boolean(true),
        Op::Not => n.args[0],
        Op::And => any(n.args.iter().map(|x| not(*x))),
        Op::Or => all(n.args.iter().map(|x| not(*x))),
        Op::Nonneg => nonneg(sub(int(-1), n.args[0])),
        _ => intern(Op::Not, vec![a], Sort::Bool),
    }
}

/// `unit` is the operator's neutral value, whose negation decides everything.
fn junction(op: Op, unit: Term, terms: impl IntoIterator<Item = Term>) -> Term {
    let mut out: Vec<Term> = vec![];
    for t in terms {
        let n = t.node();
        assert!(n.sort == Sort::Bool, "connective on {t:?}");
        let inner = if n.op == op { n.args.clone() } else { vec![t] };
        for x in inner {
            // Only looks for opposite atoms, to keep this fast.
            let atom = !matches!(x.node().op, Op::And | Op::Or);
            if x == not(unit) || atom && out.contains(&not(x)) {
                return not(unit);
            }
            if x != unit && !out.contains(&x) {
                out.push(x);
            }
        }
    }
    match out.as_slice() {
        [] => unit,
        [one] => *one,
        _ => intern(op, out, Sort::Bool),
    }
}
pub fn all(terms: impl IntoIterator<Item = Term>) -> Term {
    junction(Op::And, boolean(true), terms)
}
pub fn any(terms: impl IntoIterator<Item = Term>) -> Term {
    junction(Op::Or, boolean(false), terms)
}
pub fn and(a: Term, b: Term) -> Term {
    all([a, b])
}
pub fn or(a: Term, b: Term) -> Term {
    any([a, b])
}
pub fn implies(a: Term, b: Term) -> Term {
    or(not(a), b)
}

pub fn ite(c: Term, a: Term, b: Term) -> Term {
    assert!(a.sort() == b.sort(), "branches {a:?} and {b:?}");
    match c.node().op {
        Op::True => a,
        Op::False => b,
        _ if a == b => a,
        _ if a.sort() == Sort::Bool => or(and(c, a), and(not(c), b)),
        _ => intern(Op::Ite, vec![c, a, b], a.sort()),
    }
}

pub fn eq(a: Term, b: Term) -> Term {
    let (sort, other) = (a.sort(), b.sort());
    assert!(sort == other, "comparison of {a:?} and {b:?}");
    if a == b {
        return boolean(true);
    }
    match sort {
        Sort::Int => return zero(sub(a, b)),
        Sort::Bool => return ite(a, b, not(b)),
        _ => {}
    }
    let (x, y) = (a.node(), b.node());
    match (&x.op, &y.op) {
        (Op::Ctor(i), Op::Ctor(j)) if i != j => boolean(false),
        (Op::Ctor(_), Op::Ctor(_)) | (Op::Unit, Op::Unit) => all(x.args.iter().zip(&y.args).map(|(p, q)| eq(*p, *q))),
        _ => intern(Op::Eq, vec![a.min(b), a.max(b)], Sort::Bool),
    }
}

/// For all values of the variable `x`.
pub fn forall(x: Term, body: Term) -> Term {
    let n = x.node();
    let Op::Var(name) = &n.op else { panic!("{x:?} is not a variable") };
    let body = replace(body, &mut |t, depth| (t == x).then(|| intern(Op::Bound(depth), vec![], n.sort.clone())));
    quantify(name.clone(), n.sort.clone(), body)
}
fn quantify(name: Rc<str>, sort: Sort, body: Term) -> Term {
    match body.node().op {
        Op::True | Op::False => body,
        _ => intern(Op::Forall(name, sort), vec![body], Sort::Bool),
    }
}

/// The body of a quantifier for one value, which must not contain bound variables.
pub fn instantiate(quantified: Term, value: Term) -> Term {
    let n = quantified.node();
    let Op::Forall(_, sort) = &n.op else { panic!("{quantified:?} is not a quantifier") };
    assert!(*sort == value.sort() && !has_bound(value), "instance {value:?}");
    replace(n.args[0], &mut |t, depth| match t.node().op {
        Op::Bound(k) if k == depth => Some(value),
        _ => None,
    })
}

/// Whether a bound variable occurs outside of its quantifier, or any at all if in doubt.
pub fn has_bound(t: Term) -> bool {
    matches!(t.node().op, Op::Bound(_)) || t.children().into_iter().any(has_bound)
}

/// Whether every bound variable belongs to a quantifier inside the term.
pub fn is_closed(t: Term) -> bool {
    let mut closed = true;
    replace(t, &mut |t, depth| {
        closed &= !matches!(t.node().op, Op::Bound(k) if k >= depth);
        None
    });
    closed
}

// Variables and functions.

pub fn var(name: &str, sort: Sort) -> Term {
    intern(Op::Var(name.into()), vec![], sort)
}
/// A variable that occurs nowhere else.
pub fn fresh(name: &str, sort: Sort) -> Term {
    let n = STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.fresh += 1;
        s.fresh
    });
    var(&format!("{name}'{n}"), sort)
}
pub fn apply(id: u32, args: Vec<Term>) -> Term {
    let f = function(id);
    let fits = f.params.len() == args.len() && f.params.iter().zip(&args).all(|(p, a)| p.sort() == a.sort());
    assert!(fits, "arguments of {}", f.name);
    intern(Op::Fn(id), args, f.sort)
}

// Sequences.

pub fn element_sort(s: Term) -> Sort {
    match s.sort() {
        Sort::Seq(e) => (*e).clone(),
        _ => panic!("{s:?} is not a sequence"),
    }
}
pub fn empty(element: Sort) -> Term {
    intern(Op::Empty, vec![], Sort::seq(element))
}
pub fn unit(x: Term) -> Term {
    intern(Op::Unit, vec![x], Sort::seq(x.sort()))
}
pub fn len(s: Term) -> Term {
    element_sort(s);
    let n = s.node();
    match n.op {
        Op::Empty => int(0),
        Op::Unit => int(1),
        Op::Update => len(n.args[0]),
        Op::Append => add(len(n.args[0]), len(n.args[1])),
        Op::Ite => ite(n.args[0], len(n.args[1]), len(n.args[2])),
        _ => intern(Op::Len, vec![s], Sort::Int),
    }
}
pub fn get(s: Term, i: Term) -> Term {
    let sort = element_sort(s);
    assert!(i.sort() == Sort::Int, "index {i:?}");
    let n = s.node();
    match n.op {
        Op::Unit if i.as_int() == Some(0) => return n.args[0],
        // Another place, whether or not either is inside.
        Op::Update if sub(n.args[1], i).as_int().is_some_and(|d| d != 0) => return get(n.args[0], i),
        _ => {}
    }
    intern(Op::Get, vec![s, i], sort)
}
pub fn update(s: Term, i: Term, x: Term) -> Term {
    assert!(element_sort(s) == x.sort() && i.sort() == Sort::Int, "update of {s:?} with {x:?}");
    let n = s.node();
    let s = if n.op == Op::Update && n.args[1] == i { n.args[0] } else { s };
    intern(Op::Update, vec![s, i, x], s.sort())
}
pub fn take(s: Term, n: Term) -> Term {
    assert!(n.sort() == Sort::Int, "length {n:?}");
    if n.as_int().is_some_and(|n| n <= 0) || s.node().op == Op::Empty {
        return empty(element_sort(s));
    }
    if n == len(s) { s } else { intern(Op::Take, vec![s, n], s.sort()) }
}
pub fn drop(s: Term, n: Term) -> Term {
    assert!(n.sort() == Sort::Int, "length {n:?}");
    if n.as_int().is_some_and(|n| n <= 0) || s.node().op == Op::Empty {
        return s;
    }
    if n == len(s) { empty(element_sort(s)) } else { intern(Op::Drop, vec![s, n], s.sort()) }
}
pub fn append(s: Term, t: Term) -> Term {
    assert!(s.sort() == t.sort(), "joining {s:?} and {t:?}");
    let (m, n) = (s.node(), t.node());
    match (&m.op, &n.op) {
        (Op::Empty, _) => t,
        (_, Op::Empty) => s,
        (Op::Append, _) => append(m.args[0], append(m.args[1], t)),
        _ => intern(Op::Append, vec![s, t], s.sort()),
    }
}
pub fn diff(s: Term, t: Term) -> Term {
    element_sort(s);
    assert!(s.sort() == t.sort(), "comparing {s:?} and {t:?}");
    intern(Op::Diff, vec![s.min(t), s.max(t)], Sort::Int)
}

// Datatypes.

pub fn ctor(sort: &Sort, variant: u32, fields: Vec<Term>) -> Term {
    let d = data(sort);
    let (name, sorts) = &d.variants[variant as usize];
    let fits = sorts.len() == fields.len() && sorts.iter().zip(&fields).all(|((_, s), f)| *s == f.sort());
    assert!(fits, "fields of {}::{name}", d.name);
    intern(Op::Ctor(variant), fields, sort.clone())
}
/// A field of a value that is known to be this variant. For others it is some value.
pub fn field(x: Term, variant: u32, i: u32) -> Term {
    let n = x.node();
    let sort = data(&n.sort).variants[variant as usize].1[i as usize].1.clone();
    match n.op {
        Op::Ctor(v) if v == variant => n.args[i as usize],
        Op::Ite => ite(n.args[0], field(n.args[1], variant, i), field(n.args[2], variant, i)),
        _ => intern(Op::Field(variant, i), vec![x], sort),
    }
}
pub fn is(x: Term, variant: u32) -> Term {
    let n = x.node();
    let count = data(&n.sort).variants.len() as u32;
    assert!(variant < count, "variant of {x:?}");
    match n.op {
        Op::Ctor(v) => boolean(v == variant),
        Op::Ite => ite(n.args[0], is(n.args[1], variant), is(n.args[2], variant)),
        _ if count == 1 => boolean(true),
        _ => intern(Op::Is(variant), vec![x], Sort::Bool),
    }
}

pub fn height(x: Term) -> Term {
    assert!(matches!(x.sort(), Sort::Data(_) | Sort::Seq(_)), "height of {x:?}");
    intern(Op::Height, vec![x], Sort::Int)
}

// Rewriting.

/// Makes the same term with other parts, which brings it back to normal form.
pub fn rebuild(t: Term, part: &mut dyn FnMut(Term) -> Term) -> Term {
    let n = t.node();
    if let Op::Poly(ms, k) = &n.op {
        return ms.iter().fold(int(*k), |sum, (m, c)| {
            let product = m.iter().fold(int(*c), |p, x| mul(p, part(*x)));
            add(sum, product)
        });
    }
    if n.args.is_empty() {
        return t;
    }
    let a: Vec<Term> = n.args.iter().map(|x| part(*x)).collect();
    if a == n.args {
        return t;
    }
    match &n.op {
        Op::Nonneg => nonneg(a[0]),
        Op::Zero => zero(a[0]),
        Op::Eq => eq(a[0], a[1]),
        Op::Not => not(a[0]),
        Op::And => all(a),
        Op::Or => any(a),
        Op::Ite => ite(a[0], a[1], a[2]),
        Op::Forall(name, sort) => quantify(name.clone(), sort.clone(), a[0]),
        Op::Div => div(a[0], a[1]),
        Op::Mod => modulo(a[0], a[1]),
        Op::BitAnd | Op::BitOr | Op::BitXor => bits(n.op.clone(), a[0], a[1]),
        Op::Len => len(a[0]),
        Op::Get => get(a[0], a[1]),
        Op::Update => update(a[0], a[1], a[2]),
        Op::Take => take(a[0], a[1]),
        Op::Drop => drop(a[0], a[1]),
        Op::Append => append(a[0], a[1]),
        Op::Unit => unit(a[0]),
        Op::Diff => diff(a[0], a[1]),
        Op::Ctor(v) => ctor(&n.sort, *v, a),
        Op::Field(v, i) => field(a[0], *v, *i),
        Op::Is(v) => is(a[0], *v),
        Op::Height => height(a[0]),
        Op::Fn(f) => apply(*f, a),
        Op::Var(_) | Op::Bound(_) | Op::True | Op::False | Op::Empty | Op::Poly(..) => unreachable!(),
    }
}

/// Replaces the parts for which `with` has an answer. It is told how many
/// quantifiers surround the part.
pub fn replace(t: Term, with: &mut dyn FnMut(Term, u32) -> Option<Term>) -> Term {
    fn go(t: Term, depth: u32, with: &mut dyn FnMut(Term, u32) -> Option<Term>, seen: &mut HashMap<(Term, u32), Term>) -> Term {
        if let Some(&r) = seen.get(&(t, depth)) {
            return r;
        }
        let r = with(t, depth).unwrap_or_else(|| {
            let inner = depth + u32::from(matches!(t.node().op, Op::Forall(..)));
            rebuild(t, &mut |x| go(x, inner, with, seen))
        });
        seen.insert((t, depth), r);
        r
    }
    go(t, 0, with, &mut HashMap::new())
}

/// Replaces variables. The new terms must not contain bound variables.
pub fn substitute(t: Term, map: &HashMap<Term, Term>) -> Term {
    replace(t, &mut |x, _| map.get(&x).copied())
}
