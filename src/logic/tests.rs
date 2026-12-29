use super::eval::{Value, Values, eval, meaning};
use super::*;
use crate::random::Random;

type Known = (Term, Value);

fn pick(r: &mut Random, pool: &[Known], sort: &Sort) -> Known {
    let fit: Vec<&Known> = pool.iter().filter(|(t, _)| t.sort() == *sort).collect();
    fit[r.below(fit.len())].clone()
}

/// Builds terms step by step and compares each with what the operator should give.
#[test]
fn constructors_keep_the_meaning() {
    for seed in 0..400 {
        reset();
        let r = &mut Random::new(seed);
        let (ints, pairs) = (Sort::seq(Sort::Int), "Pair");
        let two = vec![("A".into(), vec![("x".into(), Sort::Int), ("s".into(), ints.clone())]), ("B".into(), vec![])];
        let pair = declare_data(Data { name: pairs.into(), variants: two });
        let mut values = Values::new();
        let mut pool: Vec<Known> = vec![];
        for i in 0..3 {
            let some: Vec<Value> = (0..r.below(4)).map(|_| Value::Int(r.below(4) as i128 - 1)).collect();
            for (name, sort, v) in [("n", Sort::Int, Value::Int(r.below(7) as i128 - 2)), ("b", Sort::Bool, Value::Bool(r.below(2) == 0)), ("s", ints.clone(), Value::Seq(some))] {
                let t = var(&format!("{name}{i}"), sort);
                values.insert(t, v.clone());
                pool.push((t, v));
            }
            pool.push((int(i), Value::Int(i)));
        }
        pool.push((empty(Sort::Int), Value::Seq(vec![])));
        pool.push((ctor(&pair, 1, vec![]), Value::Data(1, vec![])));
        for _ in 0..120 {
            let [(a, x), (b, y)] = [(); 2].map(|_| pick(r, &pool, &Sort::Int));
            let [(p, c), (q, d)] = [(); 2].map(|_| pick(r, &pool, &Sort::Bool));
            let [(s, u), (t, v)] = [(); 2].map(|_| pick(r, &pool, &ints));
            let [(k, m), (l, n)] = [(); 2].map(|_| pick(r, &pool, &pair));
            let seq = |op: Op, args: &[&Value]| meaning(&op, &args.iter().map(|v| (*v).clone()).collect::<Vec<_>>(), &ints);
            let num = |op: Op, args: &[&Value]| meaning(&op, &args.iter().map(|v| (*v).clone()).collect::<Vec<_>>(), &Sort::Int);
            let truth = |b: bool| Some(Value::Bool(b));
            let number = |n: i128| Some(Value::Int(n));
            let (i, j) = (x.int(), y.int());
            let (term, expected) = match r.below(34) {
                0 => (add(a, b), number(i + j)),
                1 => (sub(a, b), number(i - j)),
                2 => (mul(a, b), number(i * j)),
                3 => (div(a, b), num(Op::Div, &[&x, &y])),
                4 => (modulo(a, b), num(Op::Mod, &[&x, &y])),
                5 => (bits(Op::BitAnd, a, b), num(Op::BitAnd, &[&x, &y])),
                6 => (bits(Op::BitOr, a, b), num(Op::BitOr, &[&x, &y])),
                7 => (bits(Op::BitXor, a, b), num(Op::BitXor, &[&x, &y])),
                8 => (le(a, b), truth(i <= j)),
                9 => (lt(a, b), truth(i < j)),
                10 => (eq(a, b), truth(i == j)),
                11 => (eq(s, t), truth(u == v)),
                12 => (eq(p, q), truth(c == d)),
                13 => (eq(k, l), truth(m == n)),
                14 => (not(p), truth(!c.bool())),
                15 => (and(p, q), truth(c.bool() && d.bool())),
                16 => (or(p, q), truth(c.bool() || d.bool())),
                17 => (implies(p, q), truth(!c.bool() || d.bool())),
                18 => (ite(p, a, b), Some(if c.bool() { x } else { y })),
                19 => (ite(p, s, t), Some(if c.bool() { u } else { v })),
                20 => (ite(p, k, l), Some(if c.bool() { m } else { n })),
                21 => (len(s), num(Op::Len, &[&u])),
                22 | 23 => (get(s, a), num(Op::Get, &[&u, &x])),
                24 | 25 => (update(s, a, b), seq(Op::Update, &[&u, &x, &y])),
                26 => (take(s, a), seq(Op::Take, &[&u, &x])),
                27 => (drop(s, a), seq(Op::Drop, &[&u, &x])),
                28 => (append(s, t), seq(Op::Append, &[&u, &v])),
                29 => (unit(a), seq(Op::Unit, &[&x])),
                30 => (ctor(&pair, 0, vec![a, s]), Some(Value::Data(0, vec![x, u]))),
                31 => (field(k, 0, 0), num(Op::Field(0, 0), &[&m])),
                32 => (field(k, 0, 1), seq(Op::Field(0, 1), &[&m])),
                _ => (is(k, 0), truth(matches!(m, Value::Data(0, _)))),
            };
            let Some(expected) = expected.filter(|v| !matches!(v, Value::Int(n) if n.abs() > 1000)) else { continue };
            // The parts may contain something open, such as a division by zero.
            if let Some(got) = eval(term, &values) {
                assert_eq!(got, expected, "seed {seed}: {term}");
                pool.push((term, expected));
            }
        }
        // Putting values in for variables must agree with computing.
        let numbers: HashMap<Term, Term> = values.iter().filter_map(|(t, v)| Some((*t, if let Value::Int(n) = v { int(*n) } else { return None }))).collect();
        for (t, v) in &pool {
            assert_eq!(eval(substitute(*t, &numbers), &values).as_ref(), Some(v), "seed {seed}: {t}");
        }
    }
}

#[test]
fn quantifiers_keep_track_of_their_variables() {
    reset();
    let [x, y, z] = ["x", "y", "z"].map(|n| var(n, Sort::Int));
    let inner = forall(y, le(x, add(y, z)));
    let both = forall(x, inner);
    assert!(is_closed(both) && !is_closed(both.node().args[0]));
    // The instance must not be caught by the inner quantifier.
    assert_eq!(instantiate(both, add(z, int(1))), forall(y, le(int(1), y)));
}
