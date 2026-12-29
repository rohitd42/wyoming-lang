//! Values with a normal form: two that are written in different ways, but are equal by
//! simple rules of arithmetic, get the same number.

use std::collections::{BTreeMap, HashMap};

pub type Id = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Bits {
    And,
    Or,
    Xor,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Right {
    Unsigned,
    Signed,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Test {
    Equal,
    Below,
    Less,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// Something that these rules do not look into.
    Atom(String),
    /// Multiples of others plus a number, where only the lowest bits count. Never just
    /// one other term.
    Sum(Vec<(Id, u64)>, u64),
    Product(Id, Id),
    Bits(Bits, Id, Id),
    Shift(Right, Id, Id),
    /// To more bits, by the sign or with zeros.
    Extend(bool, Id),
    /// The lowest bits.
    Cut(Id),
    /// Of one bit.
    Test(Test, Id, Id),
    Not(Id),
}

#[derive(Default)]
pub struct Terms {
    known: HashMap<(Term, u32), Id>,
    pub all: Vec<(Term, u32)>,
}

fn mask(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}
/// A number of this many bits by its sign.
pub fn signed(n: u64, bits: u32) -> i64 {
    ((n << (64 - bits)) as i64) >> (64 - bits)
}

impl Terms {
    fn put(&mut self, t: Term, bits: u32) -> Id {
        if let Some(id) = self.known.get(&(t.clone(), bits)) {
            return *id;
        }
        self.all.push((t.clone(), bits));
        self.known.insert((t, bits), self.all.len() - 1);
        self.all.len() - 1
    }
    pub fn bits(&self, a: Id) -> u32 {
        self.all[a].1
    }
    fn term(&self, a: Id) -> &Term {
        &self.all[a].0
    }
    pub fn atom(&mut self, text: String, bits: u32) -> Id {
        self.put(Term::Atom(text), bits)
    }
    pub fn number(&mut self, n: u64, bits: u32) -> Id {
        self.put(Term::Sum(vec![], n & mask(bits)), bits)
    }
    pub fn known(&self, a: Id) -> Option<u64> {
        if let Term::Sum(parts, n) = self.term(a) && parts.is_empty() { Some(*n) } else { None }
    }

    /// `a * x + b * y + n`
    pub fn sum(&mut self, parts: &[(Id, u64)], n: u64, bits: u32) -> Id {
        let mut all: BTreeMap<Id, u64> = BTreeMap::new();
        let mut rest = n;
        for (a, times) in parts {
            match self.term(*a) {
                Term::Sum(inner, m) => {
                    rest = rest.wrapping_add(m.wrapping_mul(*times));
                    for (b, k) in inner {
                        let x = all.entry(*b).or_default();
                        *x = x.wrapping_add(k.wrapping_mul(*times));
                    }
                }
                _ => {
                    let x = all.entry(*a).or_default();
                    *x = x.wrapping_add(*times);
                }
            }
        }
        let parts: Vec<(Id, u64)> = all.into_iter().map(|(a, k)| (a, k & mask(bits))).filter(|p| p.1 != 0).collect();
        let rest = rest & mask(bits);
        if let ([(a, 1)], 0) = (parts.as_slice(), rest) { *a } else { self.put(Term::Sum(parts, rest), bits) }
    }
    pub fn add(&mut self, a: Id, b: Id) -> Id {
        self.sum(&[(a, 1), (b, 1)], 0, self.bits(a))
    }
    pub fn sub(&mut self, a: Id, b: Id) -> Id {
        self.sum(&[(a, 1), (b, u64::MAX)], 0, self.bits(a))
    }
    pub fn mul(&mut self, a: Id, b: Id) -> Id {
        let bits = self.bits(a);
        match (self.known(a), self.known(b)) {
            (_, Some(n)) => self.sum(&[(a, n)], 0, bits),
            (Some(n), _) => self.sum(&[(b, n)], 0, bits),
            _ => self.put(Term::Product(a.min(b), a.max(b)), bits),
        }
    }

    pub fn cut(&mut self, a: Id, to: u32) -> Id {
        if self.bits(a) == to {
            return a;
        }
        match self.term(a).clone() {
            Term::Sum(parts, n) => {
                let parts: Vec<(Id, u64)> = parts.into_iter().map(|(b, k)| (self.cut(b, to), k)).collect();
                self.sum(&parts, n, to)
            }
            Term::Product(b, c) => {
                let (b, c) = (self.cut(b, to), self.cut(c, to));
                self.mul(b, c)
            }
            Term::Bits(op, b, c) => {
                let (b, c) = (self.cut(b, to), self.cut(c, to));
                self.combine(op, b, c)
            }
            Term::Extend(sign, b) => if self.bits(b) >= to { self.cut(b, to) } else { self.extend(sign, b, to) },
            Term::Cut(b) => self.cut(b, to),
            _ => self.put(Term::Cut(a), to),
        }
    }
    pub fn extend(&mut self, sign: bool, a: Id, to: u32) -> Id {
        let bits = self.bits(a);
        if bits == to {
            return a;
        }
        if let Some(n) = self.known(a) {
            return self.number(if sign { signed(n, bits) as u64 } else { n }, to);
        }
        match *self.term(a) {
            // After zeros, the sign is a zero too.
            Term::Extend(false, b) => self.put(Term::Extend(false, b), to),
            Term::Extend(true, b) if sign => self.put(Term::Extend(true, b), to),
            _ => self.put(Term::Extend(sign, a), to),
        }
    }

    pub fn combine(&mut self, op: Bits, a: Id, b: Id) -> Id {
        let bits = self.bits(a);
        let (a, b) = if self.known(a).is_some() { (b, a) } else { (a, b) };
        if let Some(n) = self.known(b) {
            if let Some(m) = self.known(a) {
                return self.number(match op { Bits::And => m & n, Bits::Or => m | n, Bits::Xor => m ^ n }, bits);
            }
            match (op, n) {
                (Bits::And, 0) => return b,
                (Bits::Or | Bits::Xor, 0) => return a,
                (Bits::And, n) if n == mask(bits) => return a,
                (Bits::Or, n) if n == mask(bits) => return b,
                (Bits::Xor, 1) if bits == 1 => return self.not(a),
                // Keeping the lowest bits is the same as cutting off the others.
                (Bits::And, n) if [mask(1), mask(8), mask(16), mask(32)].contains(&n) => {
                    let low = self.cut(a, n.count_ones());
                    return self.extend(false, low, bits);
                }
                _ => {}
            }
        }
        if a == b {
            return if op == Bits::Xor { self.number(0, bits) } else { a };
        }
        self.put(Term::Bits(op, a.min(b), a.max(b)), bits)
    }

    /// `by` has to be less than the number of bits, or else the result is undefined.
    pub fn left(&mut self, a: Id, by: Id) -> Id {
        let bits = self.bits(a);
        match self.known(by) {
            Some(n) if n < u64::from(bits) => self.sum(&[(a, 1 << n)], 0, bits),
            _ => self.atom(format!("#{a} << #{by}"), bits),
        }
    }
    pub fn right(&mut self, how: Right, a: Id, by: Id) -> Id {
        let bits = self.bits(a);
        let Some(n) = self.known(by).filter(|n| *n < u64::from(bits)) else { return self.put(Term::Shift(how, a, by), bits) };
        if n == 0 {
            return a;
        }
        if let Some(m) = self.known(a) {
            return self.number(if how == Right::Signed { (signed(m, bits) >> n) as u64 } else { m >> n }, bits);
        }
        // Shifts what was there before it was extended.
        match self.term(a).clone() {
            Term::Extend(false, b) => {
                let small = self.bits(b);
                if n >= u64::from(small) {
                    return self.number(0, bits);
                }
                let by = self.number(n, small);
                let v = self.right(Right::Unsigned, b, by);
                self.extend(false, v, bits)
            }
            Term::Extend(true, b) if how == Right::Signed => {
                let small = self.bits(b);
                let by = self.number(n.min(u64::from(small) - 1), small);
                let v = self.right(Right::Signed, b, by);
                self.extend(true, v, bits)
            }
            _ => self.put(Term::Shift(how, a, by), bits),
        }
    }
    /// Division by a power of two, if this is one.
    pub fn divide(&mut self, a: Id, b: Id, rest: bool) -> Option<Id> {
        let (n, bits) = (self.known(b)?, self.bits(a));
        if !n.is_power_of_two() {
            return None;
        }
        let by = self.number(if rest { n - 1 } else { u64::from(n.trailing_zeros()) }, bits);
        Some(if rest { self.combine(Bits::And, a, by) } else { self.right(Right::Unsigned, a, by) })
    }

    /// Whether the exact result does not fit. `op` is `add`, `sub` or `mul`.
    pub fn overflow(&mut self, sign: bool, op: &str, a: Id, b: Id) -> Option<Id> {
        let bits = self.bits(a);
        if !sign && op == "sub" {
            return Some(self.test(Test::Below, a, b));
        }
        // With more bits there is an exact result, which changes when it is cut off.
        let enough = if op == "mul" { bits * 2 } else { bits + 1 };
        if bits == 1 || enough > 32 && (bits != 32 || sign || op != "mul") {
            let (a, b) = if op == "sub" { (a, b) } else { (a.min(b), a.max(b)) };
            return Some(self.atom(format!("{sign} {op} overflow #{a} #{b}"), 1));
        }
        let wide = if bits == 32 { 64 } else { 32 };
        let (a, b) = (self.extend(sign, a, wide), self.extend(sign, b, wide));
        let exact = match op {
            "add" => self.add(a, b),
            "sub" => self.sub(a, b),
            "mul" => self.mul(a, b),
            _ => return None,
        };
        let low = self.cut(exact, bits);
        let back = self.extend(sign, low, wide);
        let fits = self.test(Test::Equal, back, exact);
        Some(self.not(fits))
    }

    pub fn not(&mut self, a: Id) -> Id {
        match *self.term(a) {
            Term::Not(b) => b,
            Term::Sum(_, n) if self.known(a).is_some() => self.number(n ^ 1, 1),
            _ => self.put(Term::Not(a), 1),
        }
    }

    /// Both without the bits that extending them added, if that is the same for both.
    fn shorter(&mut self, sign: bool, a: Id, b: Id) -> Option<(Id, Id)> {
        let inner = |t: &Terms, a: Id| if let Term::Extend(s, b) = t.term(a) && *s == sign { Some((*b, t.bits(*b))) } else { None };
        let (small, bits) = match (inner(self, a), inner(self, b)) {
            (Some((x, n)), Some((y, m))) => return (n == m).then_some((x, y)),
            (Some((x, n)), None) => ((x, self.known(b)?, false), n),
            (None, Some((y, n))) => ((y, self.known(a)?, true), n),
            _ => return None,
        };
        let (x, n, turned) = small;
        let wide = self.bits(a);
        let back = if sign { signed(n & mask(bits), bits) as u64 & mask(wide) } else { n & mask(bits) };
        if back != n {
            return None;
        }
        let n = self.number(n, bits);
        Some(if turned { (n, x) } else { (x, n) })
    }

    pub fn test(&mut self, how: Test, a: Id, b: Id) -> Id {
        let bits = self.bits(a);
        if a == b {
            return self.number(u64::from(how == Test::Equal), 1);
        }
        if let (Some(m), Some(n)) = (self.known(a), self.known(b)) {
            let holds = match how {
                Test::Equal => m == n,
                Test::Below => m < n,
                Test::Less => signed(m, bits) < signed(n, bits),
            };
            return self.number(u64::from(holds), 1);
        }
        if let Some((x, y)) = self.shorter(false, a, b) {
            // With zeros in front, both orders are the same.
            return self.test(if how == Test::Less { Test::Below } else { how }, x, y);
        }
        if let Some((x, y)) = self.shorter(true, a, b) {
            return self.test(how, x, y);
        }
        match (how, self.known(a), self.known(b)) {
            (Test::Equal, None, Some(n)) if bits == 1 => return if n == 1 { a } else { self.not(a) },
            (Test::Equal, Some(_), None) => return self.test(how, b, a),
            (Test::Below, None, Some(0)) => return self.number(0, 1),
            (Test::Below, None, Some(1)) => {
                let zero = self.number(0, bits);
                return self.test(Test::Equal, a, zero);
            }
            (Test::Below, Some(0), None) => {
                let zero = self.test(Test::Equal, b, a);
                return self.not(zero);
            }
            _ => {}
        }
        let (a, b) = if how == Test::Equal && self.known(b).is_none() { (a.min(b), a.max(b)) } else { (a, b) };
        self.put(Term::Test(how, a, b), 1)
    }
}
