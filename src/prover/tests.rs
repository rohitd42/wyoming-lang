use super::*;
use crate::kernel::{define, termination_goals};

const LIMIT: Duration = Duration::from_secs(10);

fn ints(names: &str) -> Vec<Term> {
    names.split(' ').map(|n| var(n, Sort::Int)).collect()
}
fn seq(name: &str) -> Term {
    var(name, Sort::seq(Sort::Int))
}
#[track_caller]
fn yes(facts: &[Term], claim: Term) {
    let start = clock();
    if let Err(f) = prove(&Goal { facts: facts.to_vec(), claim }, LIMIT) {
        panic!("not proven: {claim}\nstuck at {:?}", f.facts);
    }
    assert!((clock() - start) < Duration::from_secs(3), "{claim} took {:?}", (clock() - start));
}
#[track_caller]
fn no(facts: &[Term], claim: Term) {
    let r = prove(&Goal { facts: facts.to_vec(), claim }, Duration::from_millis(500));
    assert!(r.is_err(), "proven, though wrong: {claim}");
}

/// The number of elements above a limit, defined from the front.
fn above() -> impl Fn(Term, Term) -> Term {
    let (s, limit) = (seq("s"), var("limit", Sort::Int));
    let id = declare_function("above", vec![s, limit], Sort::Int);
    let first = ite(lt(limit, get(s, int(0))), int(1), int(0));
    let body = ite(eq(len(s), int(0)), int(0), add(first, apply(id, vec![drop(s, int(1)), limit])));
    let proofs: Vec<Proof> = termination_goals(id, body, len(s))
        .into_iter()
        .map(|g| {
            let facts = g.facts.iter().copied().chain([not(g.claim)]).collect();
            Search { depth: 0, deadline: clock() + LIMIT, stuck: None }.refute(State::new(facts), 0).expect("ends")
        })
        .collect();
    define(id, body, len(s), &proofs).unwrap();
    move |s, l| apply(id, vec![s, l])
}

#[test]
fn numbers() {
    reset();
    let v = ints("a b c d");
    let (a, b, c, zero) = (v[0], v[1], v[2], int(0));
    yes(&[lt(a, b), lt(b, c)], le(add(a, int(2)), c));
    no(&[lt(a, b), lt(b, c)], le(add(a, int(3)), c));
    yes(&[eq(add(a, a), add(b, b))], eq(a, b));
    // Only whole numbers rule this out.
    yes(&[lt(int(0), sub(add(a, a), b)), lt(sub(add(a, a), b), int(2)), eq(b, mul(int(2), c))], boolean(false));
    yes(&[le(zero, a), lt(a, int(256)), le(zero, b), lt(b, int(256))], le(mul(a, b), int(65025)));
    no(&[le(zero, a), lt(a, int(256)), le(zero, b), lt(b, int(256))], le(mul(a, b), int(65024)));
    yes(&[le(zero, a), lt(zero, b)], le(div(a, b), a));
    yes(&[le(zero, a)], and(lt(modulo(a, int(10)), int(10)), eq(a, add(mul(int(10), div(a, int(10))), modulo(a, int(10))))));
    yes(&[or(eq(a, b), eq(a, c)), not(eq(a, b))], eq(a, c));
    yes(&[], eq(ite(lt(a, b), a, b), ite(le(b, a), b, a)));
    no(&[], eq(ite(lt(a, b), a, b), a));
}

#[test]
fn sequences() {
    reset();
    let v = ints("i j x");
    let (i, j, x, zero) = (v[0], v[1], v[2], int(0));
    let (s, t) = (seq("s"), seq("t"));
    yes(&[le(zero, i), lt(i, len(s))], eq(get(update(s, i, x), i), x));
    no(&[le(zero, i)], eq(get(update(s, i, x), i), x));
    yes(&[not(eq(i, j))], eq(get(update(s, i, x), j), get(s, j)));
    yes(&[eq(t, update(s, i, x)), lt(j, i)], eq(get(t, j), get(s, j)));
    yes(&[le(zero, i), le(i, len(s))], eq(append(take(s, i), drop(s, i)), s));
    yes(&[eq(len(s), zero)], eq(append(s, t), t));
    yes(&[not(eq(len(s), zero))], eq(drop(append(s, t), int(1)), append(drop(s, int(1)), t)));
    yes(&[le(zero, i), lt(i, j)], eq(take(update(s, j, x), i), take(s, i)));
    let k = var("k", Sort::Int);
    let small = |s, n| forall(k, implies(and(le(zero, k), lt(k, n)), le(get(s, k), int(5))));
    yes(&[small(s, i), le(x, int(5)), le(zero, i), lt(i, len(s))], small(update(s, i, x), add(i, int(1))));
    no(&[small(s, i), le(x, int(6)), le(zero, i), lt(i, len(s))], small(update(s, i, x), add(i, int(1))));
    let sorted = |s| forall(k, implies(and(le(zero, k), lt(add(k, int(1)), len(s))), le(get(s, k), get(s, add(k, int(1))))));
    yes(&[sorted(s), eq(len(s), int(3))], le(get(s, zero), get(s, int(2))));
}

#[test]
fn datatypes() {
    reset();
    let option = declare_data(Data { name: "Option".into(), variants: vec![("None".into(), vec![]), ("Some".into(), vec![("0".into(), Sort::Int)])] });
    let point = declare_data(Data { name: "Point".into(), variants: vec![("Point".into(), vec![("x".into(), Sort::Int), ("y".into(), Sort::Int)])] });
    let (o, p, q) = (var("o", option.clone()), var("p", point.clone()), var("q", point.clone()));
    yes(&[not(is(o, 0))], is(o, 1));
    yes(&[is(o, 1), eq(field(o, 1, 0), int(3))], eq(o, ctor(&option, 1, vec![int(3)])));
    no(&[eq(field(o, 1, 0), int(3))], eq(o, ctor(&option, 1, vec![int(3)])));
    yes(&[eq(field(p, 0, 0), field(q, 0, 0)), eq(field(p, 0, 1), field(q, 0, 1))], eq(p, q));
    no(&[eq(field(p, 0, 0), field(q, 0, 0))], eq(p, q));
}

#[test]
fn definitions() {
    reset();
    let above = above();
    let v = ints("i n m");
    let (i, n, m) = (v[0], v[1], v[2]);
    let s = seq("r");
    yes(&[eq(len(s), int(0))], eq(above(s, m), int(0)));
    // One step of a loop that walks over a slice.
    let rest = drop(s, i);
    let facts = [le(int(0), i), lt(i, len(s)), eq(add(n, above(rest, m)), above(s, m)), lt(m, get(s, i))];
    yes(&facts, eq(add(add(n, int(1)), above(drop(s, add(i, int(1))), m)), above(s, m)));
    no(&facts, eq(add(n, above(drop(s, add(i, int(1))), m)), above(s, m)));
}

/// What was tried before must not decide what is found.
#[test]
fn searches_start_afresh() {
    reset();
    let [x, y] = ["x", "y"].map(|n| var(n, Sort::Int));
    let (old, first) = (add(x, y), mark());
    let new = mul(x, y);
    let next = mul(new, y);
    assert!(new < next);
    forget_since(first);
    // The other way around this time.
    let next_again = mul(mul(y, x), y);
    assert_eq!(add(y, x), old);
    assert!(next_again > next && next.to_string() == next_again.to_string());
    let goal = Goal { facts: vec![le(int(0), x), le(int(0), y)], claim: le(int(0), mul(x, y)) };
    let ids = [(); 2].map(|()| {
        let before = mark();
        prove(&goal, LIMIT).map(|_| mark() - before).unwrap_or_else(|_| panic!("not proven"))
    });
    assert_eq!(ids[0], ids[1]);
}

/// Neither the time of day nor other programs decide whether there is a proof.
#[test]
fn searches_always_take_the_same_work() {
    let once = || {
        reset();
        let s = var("s", Sort::seq(Sort::Int));
        let [i, j, k] = ["i", "j", "k"].map(|n| var(n, Sort::Int));
        let sorted = forall(i, forall(j, implies(all([le(int(0), i), lt(i, j), lt(j, len(s))]), le(get(s, i), get(s, j)))));
        let goal = Goal { facts: vec![sorted, le(int(1), k), lt(add(k, int(1)), len(s))], claim: le(get(s, sub(k, int(1))), get(s, add(k, int(1)))) };
        let before = work();
        assert!(prove(&goal, LIMIT).is_ok());
        // This one has no proof, and takes all of its time.
        let wrong = Goal { claim: lt(get(s, sub(k, int(1))), get(s, k)), ..goal };
        assert!(prove(&wrong, Duration::from_millis(50)).is_err());
        work() - before
    };
    let first = once();
    let others: Vec<u64> = std::thread::scope(|s| {
        let all: Vec<_> = (0..8).map(|_| s.spawn(once)).collect();
        all.into_iter().map(|t| t.join().unwrap()).collect()
    });
    assert!(others.iter().all(|n| *n == first), "{first} {others:?}");
}
