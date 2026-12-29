use super::*;
use crate::logic::eval::{Value, Values, eval};
use crate::random::Random;

fn small_sequence(r: &mut Random) -> Vec<Value> {
    (0..r.below(5)).map(|_| Value::Int(r.below(3) as i128)).collect()
}

/// Every axiom, for every shape of term it knows, on many small values.
#[test]
fn axioms_hold() {
    reset();
    let ints = Sort::seq(Sort::Int);
    let two = vec![("A".into(), vec![("x".into(), Sort::Int), ("y".into(), Sort::Int)]), ("B".into(), vec![]), ("C".into(), vec![("z".into(), Sort::Bool)])];
    let kind = declare_data(Data { name: "Kind".into(), variants: two });
    let [i, j, k] = ["i", "j", "k"].map(|n| var(n, Sort::Int));
    let [s, t] = ["s", "t"].map(|n| var(n, ints.clone()));
    let (c, d) = (var("c", Sort::Bool), var("d", kind));
    let shapes = [update(s, i, k), take(s, i), drop(s, i), append(s, t), unit(i), ite(c, s, t), s];
    let mut axioms = vec![
        Axiom::Ite(ite(c, i, j)),
        Axiom::Order(i, j),
        Axiom::Division(i, j),
        Axiom::Product(i, j),
        Axiom::Different(s, t),
        Axiom::Halves(s, i),
        Axiom::TakeMore(s, i),
        Axiom::DropLess(s, i),
        Axiom::Variants(d),
        Axiom::Fields(d, 0),
        Axiom::Fields(d, 1),
        Axiom::Fields(d, 2),
    ];
    axioms.extend([Op::BitAnd, Op::BitOr, Op::BitXor].map(|op| Axiom::Bits(bits(op, i, j))));
    for x in shapes {
        axioms.extend([Axiom::Length(x), Axiom::Element(get(x, j)), Axiom::Part(take(x, j)), Axiom::Part(drop(x, j))]);
    }
    let axioms: Vec<(Axiom, Term)> = axioms.into_iter().filter_map(|a| Some((a.clone(), a.statement().ok()?))).collect();
    assert_eq!(axioms.len(), 35);
    let mut tried = vec![0; axioms.len()];
    let r = &mut Random::new(1);
    for _ in 0..4000 {
        let mut values = Values::from([i, j, k].map(|x| (x, Value::Int(r.below(9) as i128 - 2))));
        values.insert(s, Value::Seq(small_sequence(r)));
        values.insert(t, Value::Seq(small_sequence(r)));
        values.insert(c, Value::Bool(r.below(2) == 0));
        values.insert(d, [Value::Data(0, vec![Value::Int(1), Value::Int(2)]), Value::Data(1, vec![]), Value::Data(2, vec![Value::Bool(true)])][r.below(3)].clone());
        for ((a, statement), n) in axioms.iter().zip(&mut tried) {
            if let Some(v) = eval(*statement, &values) {
                assert_eq!(v, Value::Bool(true), "{a:?}: {statement} for {values:?}");
                *n += 1;
            }
        }
    }
    assert!(tried.iter().all(|n| *n > 500), "{tried:?}");
}

fn some_tree(r: &mut Random, depth: u32) -> Value {
    if depth == 0 || r.below(3) == 0 {
        return Value::Data(0, vec![Value::Int(r.below(3) as i128)]);
    }
    let kids = (0..r.below(4)).map(|_| some_tree(r, depth - 1)).collect();
    Value::Data(1, vec![Value::Seq(kids), some_tree(r, depth - 1)])
}

/// Proofs about types that contain themselves end because of this.
#[test]
fn what_is_inside_is_less_high() {
    reset();
    let tree = declare_data(Data { name: "Tree".into(), variants: vec![] });
    let trees = Sort::seq(tree.clone());
    define_data(&tree, vec![("Leaf".into(), vec![("n".into(), Sort::Int)]), ("Node".into(), vec![("kids".into(), trees.clone()), ("last".into(), tree.clone())])]);
    let [i, j] = ["i", "j"].map(|n| var(n, Sort::Int));
    let [s, t] = ["s", "t"].map(|n| var(n, trees.clone()));
    let x = var("x", tree.clone());
    // Also fields of another variant, and elements that are not there.
    let terms = [x, s, field(x, 1, 0), field(x, 1, 1), get(s, i), get(field(x, 1, 0), i), take(s, i), drop(s, i), append(s, t), update(s, i, x), unit(x), ctor(&tree, 1, vec![s, x]), ctor(&tree, 0, vec![i])];
    let statements: Vec<Term> = terms.iter().map(|t| Axiom::Height(*t).statement().unwrap()).collect();
    assert!(Axiom::Height(i).statement().is_err());
    let mut tried = vec![0; statements.len()];
    let r = &mut Random::new(5);
    for _ in 0..3000 {
        let mut values = Values::from([i, j].map(|x| (x, Value::Int(r.below(7) as i128 - 2))));
        for v in [s, t] {
            values.insert(v, Value::Seq((0..r.below(4)).map(|_| some_tree(r, 2)).collect()));
        }
        values.insert(x, some_tree(r, 3));
        for (statement, n) in statements.iter().zip(&mut tried) {
            if let Some(v) = eval(*statement, &values) {
                assert_eq!(v, Value::Bool(true), "{statement} for {values:?}");
                *n += 1;
            }
        }
    }
    assert!(tried.iter().all(|n| *n > 500), "{tried:?}");
}

fn closed_by(steps: Vec<Step>) -> Proof {
    Proof { steps, end: End::Contradiction }
}

#[test]
fn accepts_only_sound_steps() {
    reset();
    let [x, y] = ["x", "y"].map(|n| var(n, Sort::Int));
    let s = var("s", Sort::seq(Sort::Int));
    let goal = Goal { facts: vec![le(x, y), le(y, int(3))], claim: le(x, int(3)) };
    assert!(check(&goal, &closed_by(vec![Step::Linear(vec![(0, 1), (1, 1), (2, 1)])])).is_ok());
    // Inequalities must not be turned around.
    assert!(check(&goal, &closed_by(vec![Step::Linear(vec![(0, -1), (1, 1), (2, 1)])])).is_err());
    assert!(check(&goal, &closed_by(vec![])).is_err());

    let everywhere = forall(x, le(int(0), get(s, x)));
    let goal = Goal { facts: vec![everywhere], claim: le(int(0), get(s, y)) };
    assert!(check(&goal, &closed_by(vec![Step::Instance(0, y), Step::Reduce(1)])).is_ok());

    // A witness has to be new: `y` is about something else already.
    let goal = Goal { facts: vec![le(int(0), get(s, y))], claim: everywhere };
    assert!(check(&goal, &closed_by(vec![Step::Witness(1, y), Step::Reduce(0)])).is_err());
    assert!(check(&goal, &closed_by(vec![Step::Witness(1, x), Step::Reduce(0)])).is_err());

    let goal = Goal { facts: vec![eq(x, y)], claim: eq(get(s, x), get(s, y)) };
    let equal = Step::Equal(vec![0], vec![(get(s, x), get(s, y))]);
    assert!(check(&goal, &closed_by(vec![equal.clone(), Step::Reduce(1)])).is_ok());
    // What a fact is equal to is a fact.
    let falsehood = Step::Equal(vec![0], vec![(not(goal.claim), boolean(false))]);
    assert!(check(&goal, &closed_by(vec![falsehood.clone()])).is_ok());
    assert!(check(&Goal { facts: vec![le(x, y)], ..goal }, &closed_by(vec![falsehood])).is_err());
    let goal = Goal { facts: vec![], claim: eq(get(s, x), get(s, y)) };
    assert!(check(&goal, &closed_by(vec![equal])).is_err());
}

#[test]
fn definitions_must_end() {
    reset();
    let n = var("n", Sort::Int);
    let id = declare_function("f", vec![n], Sort::Int);
    let zero = int(0);
    // f(n) = f(n) + 1 would make everything provable.
    assert!(define(id, add(apply(id, vec![n]), int(1)), n, &[closed_by(vec![])]).is_err());
    let body = ite(le(n, zero), zero, add(apply(id, vec![sub(n, int(1))]), int(1)));
    assert!(define(id, body, n, &[]).is_err());
    let goals = termination_goals(id, body, n);
    assert_eq!(goals.len(), 1);
    // The claim is that 0 <= n and n - 1 < n; the latter is always so.
    let proof = closed_by(vec![Step::Linear(vec![(0, 1), (1, 1)])]);
    define(id, body, n, &[proof]).unwrap();
    assert_eq!(eval(apply(id, vec![int(5)]), &Values::new()), Some(Value::Int(5)));
    assert!(define(id, zero, zero, &[]).is_err(), "defined twice");
}
