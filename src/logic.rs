//! Terms of the logic, kept in normal form. This file is trusted: every rewrite done
//! by a constructor here must be a true equation.
//!
//! Sequences are finite. Reading outside of one gives a fixed value for its sort, and
//! writing outside of one changes nothing.

mod build;
pub mod eval;
mod show;
pub use build::*;

#[cfg(test)]
mod tests;

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Sort {
    Int,
    Bool,
    Seq(Rc<Sort>),
    /// An entry of the table of datatypes.
    Data(u32),
}

impl Sort {
    pub fn seq(of: Sort) -> Sort {
        Sort::Seq(Rc::new(of))
    }
}

/// A term. Equal terms have equal numbers, unless some were forgotten in between.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Term(u32);

/// A product of atoms, sorted. The empty product is one.
pub type Monomial = Vec<Term>;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Var(Rc<str>),
    /// Refers to the quantifier this many levels out.
    Bound(u32),
    /// A sum of monomials with their factors, and a constant.
    Poly(Vec<(Monomial, i128)>, i128),
    /// `0 <= x`
    Nonneg,
    /// `x = 0`
    Zero,
    /// Equality between other sorts than integers and booleans.
    Eq,
    True,
    False,
    Not,
    And,
    Or,
    /// Not used for booleans.
    Ite,
    Forall(Rc<str>, Sort),
    /// Rounds down. Only has a meaning for positive divisors, like `Mod`.
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Len,
    Get,
    Update,
    Take,
    Drop,
    Append,
    Empty,
    Unit,
    /// A place where two sequences of equal length differ, if there is one.
    Diff,
    Ctor(u32),
    /// Field of a variant.
    Field(u32, u32),
    Is(u32),
    /// How deeply a datatype or sequence is nested: more than anything inside of it.
    Height,
    /// An entry of the table of functions.
    Fn(u32),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Node {
    pub op: Op,
    pub args: Vec<Term>,
    pub sort: Sort,
}

#[derive(Clone, Debug)]
pub struct Data {
    pub name: String,
    pub variants: Vec<(String, Vec<(String, Sort)>)>,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub params: Vec<Term>,
    pub sort: Sort,
    /// Set by the kernel once the definition is known to be sound.
    pub body: Option<Term>,
}

#[derive(Default)]
struct Store {
    nodes: Vec<Rc<Node>>,
    index: HashMap<Rc<Node>, Term>,
    data: Vec<Rc<Data>>,
    functions: Vec<Function>,
    fresh: u32,
}

thread_local! {
    static STORE: RefCell<Store> = RefCell::default();
    static WORK: Cell<u64> = const { Cell::new(0) };
}

/// How often this thread has looked at terms or made them. Unlike time, this is the same on
/// every computer.
pub fn work() -> u64 {
    WORK.get()
}
pub fn add_work(n: u64) {
    WORK.set(WORK.get() + n);
}

/// Forgets everything. Terms made before must not be used again.
pub fn reset() {
    STORE.with(|s| *s.borrow_mut() = Store::default());
}

/// A point in time, for `forget_since`.
pub fn mark() -> usize {
    STORE.with(|s| s.borrow().nodes.len())
}
/// Makes the terms since then anew when they are needed again. The order of terms depends on
/// when they were made, and a search should not go another way because of what was tried
/// before. The old ones stay what they are, as their numbers are not used again.
pub fn forget_since(mark: usize) {
    STORE.with(|s| {
        let Store { nodes, index, .. } = &mut *s.borrow_mut();
        for (k, n) in nodes.iter().enumerate().skip(mark) {
            if index.get(n) == Some(&Term(k as u32)) {
                index.remove(n);
            }
        }
    });
}

fn intern(op: Op, args: Vec<Term>, sort: Sort) -> Term {
    let node = Node { op, args, sort };
    add_work(1);
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        if let Some(&t) = s.index.get(&node) {
            return t;
        }
        let node = Rc::new(node);
        let t = Term(s.nodes.len() as u32);
        s.nodes.push(node.clone());
        s.index.insert(node, t);
        t
    })
}

pub fn declare_data(data: Data) -> Sort {
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.data.push(Rc::new(data));
        Sort::Data(s.data.len() as u32 - 1)
    })
}

/// Sets the variants of a datatype that was declared without them, because they contain
/// it. There has to be a value of finite height.
pub fn define_data(sort: &Sort, variants: Vec<(String, Vec<(String, Sort)>)>) {
    let old = data(sort);
    assert!(old.variants.is_empty(), "{} is defined already", old.name);
    let Sort::Data(id) = sort else { unreachable!() };
    STORE.with(|s| s.borrow_mut().data[*id as usize] = Rc::new(Data { name: old.name.clone(), variants }));
}

pub fn data(sort: &Sort) -> Rc<Data> {
    let Sort::Data(id) = sort else { panic!("{sort:?} is not a datatype") };
    STORE.with(|s| s.borrow().data[*id as usize].clone())
}

/// Adds a function without a definition. Its parameters must be distinct variables.
pub fn declare_function(name: &str, params: Vec<Term>, sort: Sort) -> u32 {
    let vars = params.iter().all(|p| matches!(p.node().op, Op::Var(_)));
    let distinct = (1..params.len()).all(|i| !params[..i].contains(&params[i]));
    assert!(vars && distinct, "parameters must be distinct variables");
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.functions.push(Function { name: name.into(), params, sort, body: None });
        s.functions.len() as u32 - 1
    })
}

pub fn function(id: u32) -> Function {
    STORE.with(|s| s.borrow().functions[id as usize].clone())
}

/// Only for the kernel, which checks that the function is well defined.
pub(crate) fn set_body(id: u32, body: Term) {
    STORE.with(|s| s.borrow_mut().functions[id as usize].body = Some(body));
}

impl Term {
    pub fn node(self) -> Rc<Node> {
        add_work(1);
        STORE.with(|s| s.borrow().nodes[self.0 as usize].clone())
    }
    pub fn sort(self) -> Sort {
        self.node().sort.clone()
    }
    pub fn as_int(self) -> Option<i128> {
        match &self.node().op {
            Op::Poly(ms, k) if ms.is_empty() => Some(*k),
            _ => None,
        }
    }
    /// All direct parts, including the atoms of a sum.
    pub fn children(self) -> Vec<Term> {
        let n = self.node();
        match &n.op {
            Op::Poly(ms, _) => ms.iter().flat_map(|(m, _)| m.iter().copied()).collect(),
            _ => n.args.clone(),
        }
    }
}

fn bug_if_large(n: Option<i128>) -> i128 {
    n.expect("a number in a proof is too large")
}

// Integers.

type Sum = (BTreeMap<Monomial, i128>, i128);

fn sum_of(t: Term) -> Sum {
    let n = t.node();
    assert!(n.sort == Sort::Int, "arithmetic on {t:?}");
    match &n.op {
        Op::Poly(ms, k) => (ms.iter().cloned().collect(), *k),
        _ => (BTreeMap::from([(vec![t], 1)]), 0),
    }
}

fn from_sum((ms, k): Sum) -> Term {
    let ms: Vec<(Monomial, i128)> = ms.into_iter().filter(|(_, c)| *c != 0).collect();
    match ms.as_slice() {
        [(m, 1)] if m.len() == 1 && k == 0 => m[0],
        _ => intern(Op::Poly(ms, k), vec![], Sort::Int),
    }
}

pub fn int(n: i128) -> Term {
    from_sum((BTreeMap::new(), n))
}

/// `a + factor * b`
pub fn add_scaled(a: Term, b: Term, factor: i128) -> Term {
    let (mut ms, k) = sum_of(a);
    let (more, l) = sum_of(b);
    for (m, c) in more {
        let slot = ms.entry(m).or_insert(0);
        *slot = bug_if_large(c.checked_mul(factor).and_then(|c| slot.checked_add(c)));
    }
    from_sum((ms, bug_if_large(l.checked_mul(factor).and_then(|l| k.checked_add(l)))))
}
pub fn add(a: Term, b: Term) -> Term {
    add_scaled(a, b, 1)
}
pub fn sub(a: Term, b: Term) -> Term {
    add_scaled(a, b, -1)
}
pub fn neg(a: Term) -> Term {
    sub(int(0), a)
}

pub fn mul(a: Term, b: Term) -> Term {
    let ((xs, k), (ys, l)) = (sum_of(a), sum_of(b));
    let with_one = |ms: BTreeMap<Monomial, i128>, k| ms.into_iter().chain([(vec![], k)]).collect::<Vec<_>>();
    let (xs, ys) = (with_one(xs, k), with_one(ys, l));
    let mut out: BTreeMap<Monomial, i128> = BTreeMap::new();
    for (m, c) in &xs {
        for (n, d) in &ys {
            let mut both = [m.as_slice(), n].concat();
            both.sort();
            let slot = out.entry(both).or_insert(0);
            *slot = bug_if_large(c.checked_mul(*d).and_then(|c| slot.checked_add(c)));
        }
    }
    let k = out.remove(&vec![]).unwrap_or(0);
    from_sum((out, k))
}

/// The atoms of a sum with their factors, and the constant.
pub fn parts(t: Term) -> (Vec<(Monomial, i128)>, i128) {
    let (ms, k) = sum_of(t);
    (ms.into_iter().collect(), k)
}

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// `0 <= t`. Dividing by a common factor rounds the constant down, which is exact
/// because the rest is a whole number.
pub fn nonneg(t: Term) -> Term {
    let (ms, k) = sum_of(t);
    let g = ms.values().fold(0, |g, c| gcd(g, *c));
    if g == 0 {
        return boolean(k >= 0);
    }
    let ms = ms.into_iter().map(|(m, c)| (m, c / g)).collect();
    intern(Op::Nonneg, vec![from_sum((ms, k.div_euclid(g)))], Sort::Bool)
}
pub fn le(a: Term, b: Term) -> Term {
    nonneg(sub(b, a))
}
pub fn lt(a: Term, b: Term) -> Term {
    nonneg(sub(sub(b, a), int(1)))
}

fn zero(t: Term) -> Term {
    let (ms, k) = sum_of(t);
    let g = ms.values().fold(0, |g, c| gcd(g, *c));
    if g == 0 {
        return boolean(k == 0);
    }
    if k % g != 0 {
        return boolean(false);
    }
    let first = *ms.values().find(|c| **c != 0).unwrap();
    let g = if first < 0 { -g } else { g };
    let ms = ms.into_iter().map(|(m, c)| (m, c / g)).collect();
    intern(Op::Zero, vec![from_sum((ms, k / g))], Sort::Bool)
}

pub fn div(a: Term, b: Term) -> Term {
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int().filter(|y| *y > 0)) {
        return int(x.div_euclid(y));
    }
    if b.as_int() == Some(1) { a } else { integer(Op::Div, a, b) }
}
pub fn modulo(a: Term, b: Term) -> Term {
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int().filter(|y| *y > 0)) {
        return int(x.rem_euclid(y));
    }
    if b.as_int() == Some(1) { int(0) } else { integer(Op::Mod, a, b) }
}
/// Bit operations have a meaning for operands that are not negative.
pub fn bits(op: Op, a: Term, b: Term) -> Term {
    assert!(matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor));
    if let (Some(x), Some(y)) = (a.as_int().filter(|x| *x >= 0), b.as_int().filter(|y| *y >= 0)) {
        return int(match op {
            Op::BitAnd => x & y,
            Op::BitOr => x | y,
            _ => x ^ y,
        });
    }
    integer(op, a.min(b), a.max(b))
}
fn integer(op: Op, a: Term, b: Term) -> Term {
    assert!(a.sort() == Sort::Int && b.sort() == Sort::Int, "arithmetic on {a:?} and {b:?}");
    intern(op, vec![a, b], Sort::Int)
}
