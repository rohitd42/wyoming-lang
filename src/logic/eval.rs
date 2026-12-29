//! Computes terms for given values. Used by the interpreter to check contracts, and
//! by the tests as a second opinion on every rewrite rule and axiom.

use super::*;

#[derive(Clone, PartialEq, Debug)]
pub enum Value {
    Int(i128),
    Bool(bool),
    Seq(Vec<Value>),
    /// A variant and its fields.
    Data(u32, Vec<Value>),
}

pub type Values = HashMap<Term, Value>;

/// Quantifiers over integers are only tried on these.
const TRIED: std::ops::Range<i128> = -3..70;
const MAX_CALLS: u32 = 2000;

impl Value {
    pub fn int(&self) -> i128 {
        if let Value::Int(n) = self { *n } else { panic!("{self:?} is not an integer") }
    }
    pub fn bool(&self) -> bool {
        if let Value::Bool(b) = self { *b } else { panic!("{self:?} is not a truth value") }
    }
    pub fn seq(&self) -> &[Value] {
        if let Value::Seq(s) = self { s } else { panic!("{self:?} is not a sequence") }
    }
}

/// What reading outside of a sequence gives.
pub fn default(sort: &Sort) -> Value {
    match sort {
        Sort::Int => Value::Int(0),
        Sort::Bool => Value::Bool(false),
        Sort::Seq(_) => Value::Seq(vec![]),
        Sort::Data(_) => plain(sort, &mut vec![]).expect("every datatype has a finite value"),
    }
}
/// A value that does not go through the same type twice.
fn plain(sort: &Sort, around: &mut Vec<Sort>) -> Option<Value> {
    if !matches!(sort, Sort::Data(_)) {
        return Some(default(sort));
    }
    if around.contains(sort) {
        return None;
    }
    around.push(sort.clone());
    let d = data(sort);
    let mut found = None;
    for (v, (_, fields)) in d.variants.iter().enumerate() {
        if let Some(fields) = fields.iter().map(|(_, s)| plain(s, around)).collect() {
            found = Some(Value::Data(v as u32, fields));
            break;
        }
    }
    around.pop();
    found
}
fn height(v: &Value) -> i128 {
    match v {
        Value::Int(_) | Value::Bool(_) => 0,
        Value::Seq(parts) | Value::Data(_, parts) => 1 + parts.iter().map(height).max().unwrap_or(0),
    }
}

/// `None` if something has no known value, or takes too long.
pub fn eval(t: Term, values: &Values) -> Option<Value> {
    go(t, values, &mut vec![], &mut 0)
}

fn go(t: Term, values: &Values, bound: &mut Vec<Value>, calls: &mut u32) -> Option<Value> {
    if let Some(v) = values.get(&t) {
        return Some(v.clone());
    }
    let n = t.node();
    match &n.op {
        Op::Var(_) => return None,
        Op::Bound(k) => return bound.iter().rev().nth(*k as usize).cloned(),
        Op::Poly(ms, k) => {
            let mut sum = *k;
            for (m, c) in ms {
                let mut p = *c;
                for x in m {
                    p = p.checked_mul(go(*x, values, bound, calls)?.int())?;
                }
                sum = sum.checked_add(p)?;
            }
            return Some(Value::Int(sum));
        }
        // These do not need all of their parts.
        Op::Ite => {
            let c = go(n.args[0], values, bound, calls)?.bool();
            return go(n.args[if c { 1 } else { 2 }], values, bound, calls);
        }
        Op::And | Op::Or => {
            let decided_by = n.op == Op::Or;
            let mut unknown = false;
            for x in &n.args {
                match go(*x, values, bound, calls) {
                    Some(v) if v.bool() == decided_by => return Some(v),
                    v => unknown |= v.is_none(),
                }
            }
            return (!unknown).then_some(Value::Bool(!decided_by));
        }
        Op::Forall(_, sort) => {
            let tried = match sort {
                Sort::Int => TRIED.map(Value::Int).collect(),
                Sort::Bool => vec![Value::Bool(false), Value::Bool(true)],
                _ => return None,
            };
            for v in tried {
                bound.push(v);
                let r = go(n.args[0], values, bound, calls);
                bound.pop();
                if !r?.bool() {
                    return Some(Value::Bool(false));
                }
            }
            return Some(Value::Bool(true));
        }
        _ => {}
    }
    let a: Vec<Value> = n.args.iter().map(|x| go(*x, values, bound, calls)).collect::<Option<_>>()?;
    if let Op::Fn(id) = n.op {
        *calls += 1;
        let f = function(id);
        let inner = f.params.into_iter().zip(a).collect();
        return if *calls > MAX_CALLS { None } else { go(f.body?, &inner, &mut vec![], calls) };
    }
    meaning(&n.op, &a, &n.sort)
}

/// What an operator does with the values of its parts. `None` where the logic leaves
/// the result open.
pub fn meaning(op: &Op, a: &[Value], sort: &Sort) -> Option<Value> {
    let clamp = |s: &[Value], n: i128| n.clamp(0, s.len() as i128) as usize;
    let inside = |s: &[Value], i: i128| (0..s.len() as i128).contains(&i).then_some(i as usize);
    Some(match op {
        Op::Nonneg => Value::Bool(a[0].int() >= 0),
        Op::Zero => Value::Bool(a[0].int() == 0),
        Op::Eq => Value::Bool(a[0] == a[1]),
        Op::True => Value::Bool(true),
        Op::False => Value::Bool(false),
        Op::Not => Value::Bool(!a[0].bool()),
        Op::Div | Op::Mod => {
            let (x, y) = (a[0].int(), a[1].int());
            if y <= 0 {
                return None;
            }
            Value::Int(if *op == Op::Div { x.div_euclid(y) } else { x.rem_euclid(y) })
        }
        Op::BitAnd | Op::BitOr | Op::BitXor => {
            let (x, y) = (a[0].int(), a[1].int());
            if x < 0 || y < 0 {
                return None;
            }
            Value::Int(match op {
                Op::BitAnd => x & y,
                Op::BitOr => x | y,
                _ => x ^ y,
            })
        }
        Op::Len => Value::Int(a[0].seq().len() as i128),
        Op::Get => inside(a[0].seq(), a[1].int()).map_or_else(|| default(sort), |i| a[0].seq()[i].clone()),
        Op::Update => {
            let mut s = a[0].seq().to_vec();
            if let Some(i) = inside(&s, a[1].int()) {
                s[i] = a[2].clone();
            }
            Value::Seq(s)
        }
        Op::Take => Value::Seq(a[0].seq()[..clamp(a[0].seq(), a[1].int())].to_vec()),
        Op::Drop => Value::Seq(a[0].seq()[clamp(a[0].seq(), a[1].int())..].to_vec()),
        Op::Append => Value::Seq([a[0].seq(), a[1].seq()].concat()),
        Op::Empty => Value::Seq(vec![]),
        Op::Unit => Value::Seq(vec![a[0].clone()]),
        Op::Diff => {
            let (s, t) = (a[0].seq(), a[1].seq());
            Value::Int(s.iter().zip(t).position(|(x, y)| x != y).unwrap_or(0) as i128)
        }
        Op::Height => Value::Int(height(&a[0])),
        Op::Ctor(v) => Value::Data(*v, a.to_vec()),
        Op::Field(v, i) => match &a[0] {
            Value::Data(w, fields) if w == v => fields[*i as usize].clone(),
            _ => return None,
        },
        Op::Is(v) => Value::Bool(matches!(&a[0], Value::Data(w, _) if w == v)),
        _ => return None,
    })
}
