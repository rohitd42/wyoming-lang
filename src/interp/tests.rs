use super::*;
use crate::driver::{Options, check, module};
use crate::logic::eval::{self as eval_terms, Values, eval};
use crate::logic;
use crate::random::Random;
use crate::spec::{Env, Named, Specs};
use std::collections::HashMap;
use std::time::Duration;

/// Some value of a type, often close to its limits.
fn some(r: &mut Random, p: &Program, ty: &Ty) -> Value {
    some_at(r, p, ty, 0)
}
/// On the heap, values can contain others of the same type, which has to end somewhere.
fn some_at(r: &mut Random, p: &Program, ty: &Ty, depth: u32) -> Value {
    match ty {
        Ty::Int(t) => Value::Int(match r.below(4) {
            0 => t.min() + r.below(4) as i128,
            1 => t.max() - r.below(4) as i128,
            _ => t.wrap(r.below(12) as i128 - 4),
        }),
        Ty::Bool => Value::Bool(r.below(2) == 1),
        Ty::Float(wide) => Value::Float(crate::float::some(r, *wide)),
        Ty::Unit => Value::Unit,
        Ty::Adt(id) => {
            let variants = &p.adts[*id as usize].variants;
            let ends = |v: &usize| depth < 6 || variants[*v].1.iter().all(|f| !matches!(f.1, Ty::Box(_)));
            let fine: Vec<usize> = (0..variants.len()).filter(ends).collect();
            let v = fine[r.below(fine.len())];
            Value::Adt(v as u32, variants[v].1.iter().map(|(_, t)| some_at(r, p, t, depth + 1)).collect())
        }
        Ty::Array(t, n) => Value::Seq((0..*n).map(|_| some_at(r, p, t, depth)).collect()),
        Ty::Slice(t) | Ty::Vec(t) => Value::Seq((0..if depth < 4 { r.below(6) } else { 0 }).map(|_| some_at(r, p, t, depth)).collect()),
        Ty::Ref(_, t) | Ty::Box(t) | Ty::Thread(t) => some_at(r, p, t, depth),
    }
}

/// Puts what references lead to into memory. Up to here they are what they lead to.
fn placed(m: &mut Machine, p: &Program, ty: &Ty, v: Value) -> Value {
    match (ty, v) {
        (Ty::Box(t) | Ty::Thread(t), v) => placed(m, p, t, v),
        (Ty::Ref(_, t), v) => {
            let v = placed(m, p, t, v);
            m.lend(v)
        }
        (Ty::Adt(id), Value::Adt(v, fields)) => {
            let types = &p.adts[*id as usize].variants[v as usize].1;
            Value::Adt(v, fields.into_iter().zip(types).map(|(f, (_, t))| placed(m, p, t, f)).collect())
        }
        (Ty::Array(t, _) | Ty::Slice(t), Value::Seq(vs)) => Value::Seq(vs.into_iter().map(|v| placed(m, p, t, v)).collect()),
        (_, v) => v,
    }
}
/// The other direction.
fn followed(m: &mut Machine, v: &Value) -> Value {
    match v {
        Value::Ref(_) => {
            let v = m.load(v).unwrap();
            followed(m, &v)
        }
        Value::Adt(v, fields) => Value::Adt(*v, fields.iter().map(|f| followed(m, f)).collect()),
        Value::Seq(vs) => Value::Seq(vs.iter().map(|v| followed(m, v)).collect()),
        v => v.clone(),
    }
}

fn in_logic(v: &Value) -> eval_terms::Value {
    match v {
        Value::Int(n) => eval_terms::Value::Int(*n),
        Value::Float(b) => logic::eval::Value::Data(0, vec![logic::eval::Value::Int(i128::from(*b))]),
        Value::Bool(b) => eval_terms::Value::Bool(*b),
        Value::Unit => eval_terms::Value::Data(0, vec![]),
        Value::Adt(v, fields) => eval_terms::Value::Data(*v, fields.iter().map(in_logic).collect()),
        Value::Seq(items) => eval_terms::Value::Seq(items.iter().map(in_logic).collect()),
        Value::Ref(_) => panic!("a reference inside of a value"),
    }
}

/// Runs a function on random arguments that it allows, and compares with its contract.
/// Gives how many runs came back.
fn try_contract(p: &Program, specs: &Specs, id: usize, r: &mut Random, runs: usize) -> usize {
    let f = &p.functions[id];
    let mut returned = 0;
    for _ in 0..runs {
        let before: Vec<Value> = f.param_locals().map(|l| some(r, p, &f.locals[l].ty)).collect();
        let mut values = Values::new();
        let mut name = |n: String, ty: &Ty, v: &Value| {
            let t = logic::var(&n, specs.sort(ty));
            values.insert(t, in_logic(v));
            t
        };
        let mut env = Env::new();
        let mut allowed = vec![];
        for (l, v) in f.param_locals().zip(&before) {
            let d = &f.locals[l];
            let old = name(format!("{} before", d.name), &d.ty, v);
            allowed.extend(specs.typed(old, &d.ty));
            env.insert(d.name.clone(), Named { old: Some(old), now: Some(old), new: None });
        }
        allowed.extend(f.contract.requires.iter().map(|e| specs.formula(e, &env).unwrap()));
        let truth = |t: logic::Term, values: &Values| eval(t, values) != Some(eval_terms::Value::Bool(false));
        if !allowed.iter().all(|t| truth(*t, &values)) {
            continue;
        }
        let mut m = Machine::new(p, 10_000);
        let args: Vec<Value> = f.param_locals().zip(&before).map(|(l, v)| placed(&mut m, p, &f.locals[l].ty, v.clone())).collect();
        let shown = format!("{}({before:?})", f.name);
        let result = match m.call(id, args.clone()) {
            Ok(v) => v,
            Err(Stop::Fault(line, what)) => panic!("{shown} faults in line {line}: {what}"),
            Err(Stop::Panic) => {
                assert!(!f.promises.never_panics, "{shown} panics");
                continue;
            }
            Err(Stop::TooLong) => {
                assert!(!f.promises.total, "{shown} does not end");
                continue;
            }
        };
        returned += 1;
        let after: Vec<Value> = args.iter().map(|a| followed(&mut m, a)).collect();
        let result = followed(&mut m, &result);
        let mut values = values.clone();
        let mut name = |n: String, ty: &Ty, v: &Value| {
            let t = logic::var(&n, specs.sort(ty));
            values.insert(t, in_logic(v));
            t
        };
        for (l, v) in f.param_locals().zip(&after) {
            let d = &f.locals[l];
            if d.ty.is_mut_ref() {
                let new = name(format!("{} after", d.name), &d.ty, v);
                let old = env[&d.name].old;
                env.insert(d.name.clone(), Named { old, now: None, new: Some(new) });
            }
        }
        let ty = &f.locals[RESULT].ty;
        // A returned reference is not written through here, so it ends as it is.
        let value = name("result".into(), ty, &result);
        env.insert("result".into(), Named { old: None, now: Some(value), new: Some(value) });
        for e in &f.contract.ensures {
            let claim = specs.formula(e, &env).unwrap();
            assert!(truth(claim, &values), "{shown} = {result:?} but not {claim}");
        }
    }
    returned
}

#[test]
fn examples_keep_their_contracts() {
    let texts: Vec<_> = std::fs::read_dir("examples").unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wyo")).collect();
    assert!(texts.len() >= 3);
    // Terms belong to one thread.
    let one = |path: std::path::PathBuf| {
        let mut r = Random::new(5);
        let m = module(&std::fs::read_to_string(&path).unwrap()).unwrap();
        let mut specs = Specs::new(&m);
        specs.define_all(&mut |g| crate::prover::find(g, Duration::from_secs(5)).ok()).unwrap();
        for (i, f) in m.program.functions.iter().enumerate().filter(|(_, f)| !f.promises.io) {
            let n = try_contract(&m.program, &specs, i, &mut r, 400);
            assert!(n >= 10, "only {n} runs of {} in {path:?}", f.name);
        }
    };
    std::thread::scope(|s| texts.into_iter().for_each(|t| drop(s.spawn(move || one(t)))));
}

/// An expression of the type with this name, over variables of the same type.
pub fn expression(r: &mut Random, depth: u32, vars: &[&str]) -> String {
    if depth == 0 || r.below(5) == 0 {
        return if r.below(3) == 0 { r.below(9).to_string() } else { vars[r.below(vars.len())].to_string() };
    }
    let mut sub = || expression(r, depth - 1, vars);
    let (a, b) = (sub(), sub());
    let op = ["+", "-", "*", "/", "%", "&", "|", "^"][r.below(8)];
    match r.below(6) {
        0 => format!("(if {a} < {b} {{ {a} }} else {{ {b} }})"),
        1 => format!("({a} >> {})", r.below(4)),
        _ => format!("({a} {op} {b})"),
    }
}

/// Each part is a test of its own, so that they run at the same time.
macro_rules! parts {
    ($f:ident: $($name:ident $seed:expr),+) => { $(#[test] fn $name() { $f($seed); })+ };
}
parts!(proofs_agree_with_runs: runs_1 11, runs_2 12, runs_3 13, runs_4 14, runs_5 15, runs_6 16, runs_7 17, runs_8 18);

/// What is proven about random programs has to be true.
fn proofs_agree_with_runs(seed: u64) {
    let mut r = Random::new(seed);
    let (mut proven, mut refused) = (0, 0);
    for round in 0..25 {
        let ty = ["u8", "i8", "u32", "i64"][r.below(4)];
        let limit = [3, 10, 50][r.below(3)];
        let low = if ty.starts_with('i') && r.below(2) == 0 { -limit } else { 0 };
        let e = expression(&mut r, 2, &["a", "b"]);
        let f = expression(&mut r, 2, &["a", "b", "c", "m"]);
        // The variables change in a loop and through a reference on the way.
        let body = format!("let mut m: {ty} = a; let c: {ty} = {e}; let p = &mut m; if c > b {{ *p = c; }} let d: {ty} = {f}; d");
        let claim = ["result >= 0", "result == a", "result <= a + b", "a <= b ==> result <= b", "result != b", "result * 2 >= result"][r.below(6)];
        let text = |claim: &str| format!("fn f(a: {ty}, b: {ty}) -> {ty} requires {{ {low} <= a, a <= {limit}, {low} < b, b <= {limit} }} ensures {{ {claim} }} {{ {body} }}");
        let options = Options { limit: Duration::from_millis(100), threads: 1 };
        for claim in [claim, "true"] {
            let text = text(claim);
            let report = check(&text, options).unwrap_or_else(|e| panic!("{e}\n{text}"));
            if !report.failures.is_empty() {
                refused += 1;
                continue;
            }
            proven += 1;
            logic::reset();
            let m = module(&text).unwrap();
            let runs = try_contract(&m.program, &Specs::new(&m), 0, &mut r, 1500);
            assert!(runs > 0, "round {round}: {text}");
            break;
        }
    }
    assert!(proven >= 5 && refused >= 5, "{proven} proven, {refused} refused");
}

#[test]
fn operators_mean_the_same_everywhere() {
    use crate::goals::arithmetic::{fits, wrap};
    logic::reset();
    let mut r = Random::new(3);
    let (x, y) = (logic::var("x", logic::Sort::Int), logic::var("y", logic::Sort::Int));
    for name in ["u8", "i8", "u16", "i32", "u64", "i64"] {
        let t = IntTy::named(name).unwrap();
        for _ in 0..300 {
            let p = Program::default();
            let [Value::Int(a), Value::Int(b)] = [some(&mut r, &p, &Ty::Int(t)), some(&mut r, &p, &Ty::Int(t))] else { unreachable!() };
            let values: Values = HashMap::from([(x, eval_terms::Value::Int(a)), (y, eval_terms::Value::Int(b))]);
            for op in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Rem, BinOp::Shl, BinOp::Shr] {
                let expected = compute(op, a, b, Some(t)).is_some();
                // The evaluator gives up beyond 128 bits.
                if let Some(v) = eval(fits(op, x, y, t), &values) {
                    assert_eq!(v, eval_terms::Value::Bool(expected), "{op:?} of {a} and {b}");
                }
            }
            if let Some(v) = eval(wrap(logic::mul(x, y), t), &values) {
                assert_eq!(v, eval_terms::Value::Int(t.wrap_bits(a.wrapping_mul(b))));
            }
        }
    }
}
