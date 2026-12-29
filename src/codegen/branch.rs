//! Tests, and the jumps that depend on them.

use super::*;
use crate::mir::{Rvalue, Stmt};
use crate::syntax::{BinOp, UnOp};

/// What a test comes down to.
pub(super) enum Test {
    Always(bool),
    /// The flags say so.
    When(Cond),
}

fn compares(op: BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}
fn does_something(s: &Stmt) -> bool {
    !matches!(s, Stmt::Dead(_) | Stmt::Proof(..))
}

/// The last statement of a block, if it is a test that only the branch after it needs.
pub(super) fn test_at_end<'a>(f: &'a Function, pieces: &Pieces, b: usize) -> Option<(usize, &'a Rvalue)> {
    let block = &f.blocks[b];
    let End::If(c, ..) = &block.end.1 else { return None };
    let c = match c {
        Operand::Move(l) => *l,
        Operand::Copy(p) if p.proj.is_empty() => p.local,
        _ => return None,
    };
    let (i, (_, s)) = block.stmts.iter().enumerate().rfind(|(_, s)| does_something(&s.1))?;
    let Stmt::Assign(to, r) = s else { return None };
    let tests = matches!(r, Rvalue::Bin(op, ..) if compares(*op)) || matches!(r, Rvalue::Fits(..) | Rvalue::Un(UnOp::Not, _));
    let later = block.end.1.successors().iter().any(|n| pieces.needed(*n).contains(&c));
    (tests && *to == c.into() && pieces.homes[c] == Home::Word && !later).then_some((i, r))
}

/// Locals that need no place, as only branches look at them.
pub(super) fn only_tested(f: &Function, pieces: &Pieces) -> BTreeSet<Local> {
    let mut sets: BTreeMap<Local, bool> = f.param_locals().map(|l| (l, false)).collect();
    for (b, block) in f.blocks.iter().enumerate() {
        let test = test_at_end(f, pieces, b);
        for (i, (_, s)) in block.stmts.iter().enumerate() {
            match s {
                Stmt::Assign(to, _) => *sets.entry(to.local).or_insert(true) &= test.is_some_and(|t| t.0 == i),
                Stmt::Unpack(_, _, to) => sets.extend(to.iter().map(|t| (t.1, false))),
                _ => {}
            }
        }
        if let End::Call { to, .. } = &block.end.1 {
            sets.insert(*to, false);
        }
    }
    sets.into_iter().filter(|s| s.1).map(|s| s.0).collect()
}

fn same_value(a: &Operand, b: &Operand) -> bool {
    let place = |o: &Operand| match o {
        Operand::Move(l) => Some((*l).into()),
        Operand::Copy(p) => Some(p.clone()),
        _ => None,
    };
    a == b || place(a).is_some_and(|p: Place| Some(p) == place(b))
}

impl Generator<'_> {
    pub(super) fn jump(&mut self, c: Cond, yes: usize, no: usize) {
        if self.next == Some(yes) {
            self.out.items.push(Item::Branch(c.opposite(), no));
            self.out.items.push(Item::Jump(yes));
        } else {
            self.out.items.push(Item::Branch(c, yes));
            self.out.items.push(Item::Jump(no));
        }
    }

    pub(super) fn branch(&mut self, r: &Rvalue, yes: usize, no: usize) {
        if let Rvalue::Fits(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) = r && let Some((i, to)) = self.then_computes(r, yes, no) {
            let register = self.register_for(&to, &[a, b]);
            let (fits, exact, t) = self.checked(*op, a, b, register);
            self.out.items.push(Item::Branch(fits.opposite(), no));
            if let Some(t) = t {
                self.narrow(exact, exact, t);
            }
            self.assign(&to, exact);
            self.done.insert((yes, i));
            return self.out.items.push(Item::Jump(yes));
        }
        match self.test(r) {
            Test::Always(is) => self.out.items.push(Item::Jump(if is { yes } else { no })),
            Test::When(c) => self.jump(c, yes, no),
        }
    }

    /// Whether the program goes on to compute what was just tested, and stops if that
    /// does not fit. Then both can be done at once, because nothing sees the result too
    /// early.
    fn then_computes(&self, r: &Rvalue, yes: usize, no: usize) -> Option<(usize, Place)> {
        let Rvalue::Fits(op, a, b) = r else { return None };
        let stops = matches!(self.f.blocks[no].end.1, End::Panic) && self.pieces.needed(no).is_empty();
        if !stops || self.pieces.cuts.contains(&yes) {
            return None;
        }
        let (i, (_, s)) = self.f.blocks[yes].stmts.iter().enumerate().find(|(_, s)| does_something(&s.1))?;
        let Stmt::Assign(to, Rvalue::Bin(o, x, y) | Rvalue::Wrapping(o, x, y)) = s else { return None };
        let same = o == op && same_value(a, x) && same_value(b, y);
        (same && to.proj.is_empty() && matches!(self.spots[to.local], Spot::Word(_))).then(|| (i, to.clone()))
    }

    /// Compares a register with a number of its type.
    pub(super) fn compare(&mut self, r: Reg, n: u64, t: Word) {
        let wide = matches!(t, Word::Int(t) if t.bits == 64);
        match small(n, wide) {
            Some(n) => self.put(Inst::With(Alu::Compare, r, n, wide)),
            None => {
                self.put(Inst::Set(RCX, n));
                self.put(Inst::Binary(Alu::Compare, r, RCX, wide));
            }
        }
    }

    pub(super) fn test(&mut self, r: &Rvalue) -> Test {
        match r {
            Rvalue::Un(_, a) => match self.number(a) {
                Some(n) => Test::Always(n == 0),
                None => {
                    let r = self.word_in(a, RAX);
                    self.put(Inst::With(Alu::Compare, r, 0, false));
                    Test::When(Cond::Equal)
                }
            },
            Rvalue::Bin(op, a, b) => self.comparison(*op, a, b),
            Rvalue::Fits(op, a, b) => self.fits(*op, a, b),
            _ => unreachable!("not a test"),
        }
    }
    /// Puts the answer into a register.
    pub(super) fn answer(&mut self, t: Test, to: Reg) {
        match t {
            Test::Always(is) => self.put(Inst::Set(to, u64::from(is))),
            Test::When(c) => {
                self.put(Inst::Flag(c, to));
                self.put(Inst::Extend { to, from: to, size: 1, signed: false });
            }
        }
    }

    fn comparison(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Test {
        let t = self.word_of(a);
        let signed = matches!(t, Word::Int(t) if t.signed);
        let pick = |s: Cond, u: Cond| if signed { s } else { u };
        let (a, b, op) = match (self.number(a), self.number(b), op) {
            (Some(_), None, BinOp::Lt) => (b, a, BinOp::Gt),
            (Some(_), None, BinOp::Le) => (b, a, BinOp::Ge),
            (Some(_), None, BinOp::Gt) => (b, a, BinOp::Lt),
            (Some(_), None, BinOp::Ge) => (b, a, BinOp::Le),
            (Some(_), None, _) => (b, a, op),
            _ => (a, b, op),
        };
        let cond = match op {
            BinOp::Eq => Cond::Equal,
            BinOp::Ne => Cond::NotEqual,
            BinOp::Lt => pick(Cond::Less, Cond::Below),
            BinOp::Le => pick(Cond::LessEqual, Cond::BelowEqual),
            BinOp::Gt => pick(Cond::Greater, Cond::Above),
            _ => pick(Cond::GreaterEqual, Cond::AboveEqual),
        };
        if let (Some(x), Some(y)) = (self.number(a), self.number(b)) {
            let order = if signed { (x as i64).cmp(&(y as i64)) } else { x.cmp(&y) };
            return Test::Always(match op {
                BinOp::Eq => order.is_eq(),
                BinOp::Ne => order.is_ne(),
                BinOp::Lt => order.is_lt(),
                BinOp::Le => order.is_le(),
                BinOp::Gt => order.is_gt(),
                _ => order.is_ge(),
            });
        }
        let x = self.word_in(a, RAX);
        if let Some(n) = self.number(b) {
            self.compare(x, n, t);
        } else {
            let y = self.word_in(b, RCX);
            self.put(Inst::Binary(Alu::Compare, x, y, matches!(t, Word::Int(t) if t.bits == 64)));
        }
        Test::When(cond)
    }

    fn fits(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Test {
        let Word::Int(t) = self.word_of(a) else { return Test::Always(true) };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => Test::When(self.checked(op, a, b, RAX).0),
            BinOp::Shl | BinOp::Shr => match self.number(b) {
                Some(n) => Test::Always(n < u64::from(t.bits)),
                None => {
                    let r = self.word_in(b, RCX);
                    self.put(Inst::With(Alu::Compare, r, t.bits as i32, true));
                    Test::When(Cond::Below)
                }
            },
            BinOp::Div | BinOp::Rem => self.divides(t, a, b),
            _ => Test::Always(true),
        }
    }
    fn divides(&mut self, t: IntTy, a: &Operand, b: &Operand) -> Test {
        let (word, least) = (Word::Int(t), t.min() as i64 as u64);
        match self.number(b) {
            Some(0) => return Test::Always(false),
            Some(u64::MAX) if t.signed => {
                // The least number and -1 have no quotient.
                let x = self.word_in(a, RAX);
                self.compare(x, least, word);
                return Test::When(Cond::NotEqual);
            }
            Some(_) => return Test::Always(true),
            None => {}
        }
        if !t.signed {
            let y = self.word_in(b, RCX);
            self.compare(y, 0, word);
            return Test::When(Cond::NotEqual);
        }
        self.word(RAX, a);
        let y = self.word_in(b, RCX);
        self.put(Inst::Set(RDX, least));
        self.put(Inst::Binary(Alu::Compare, RAX, RDX, true));
        self.answer(Test::When(Cond::NotEqual), RAX);
        self.compare(y, u64::MAX, word);
        self.answer(Test::When(Cond::NotEqual), RDX);
        self.put(Inst::Binary(Alu::Or, RAX, RDX, false));
        self.compare(y, 0, word);
        self.answer(Test::When(Cond::NotEqual), RDX);
        self.put(Inst::Binary(Alu::And, RAX, RDX, false));
        self.put(Inst::With(Alu::Compare, RAX, 0, false));
        Test::When(Cond::NotEqual)
    }

    /// Computes a result, and tells how to see whether it fits. Then it is in the
    /// register that is given back, but may still have to be narrowed.
    fn checked(&mut self, op: BinOp, a: &Operand, b: &Operand, to: Reg) -> (Cond, Reg, Option<IntTy>) {
        let Word::Int(t) = self.word_of(a) else { unreachable!("arithmetic is on integers") };
        let own = (t.bits < 64).then_some(t);
        if op == BinOp::Mul && !t.signed && t.bits == 64 {
            self.word(RAX, a);
            let by = self.word_in(b, RCX);
            self.put(Inst::MultiplyWide(by));
            return (Cond::NoOverflow, RAX, None);
        }
        // Products of 32 bits without a sign fit into 64.
        let wide = t.bits == 64 || op == BinOp::Mul && !t.signed && t.bits == 32;
        self.arithmetic(op, a, b, to, wide);
        match (op, t.signed, t.bits) {
            (BinOp::Sub, false, _) => (Cond::AboveEqual, to, own),
            (BinOp::Add, false, 32 | 64) => (Cond::AboveEqual, to, own.filter(|t| t.bits < 32)),
            (_, true, 32 | 64) => (Cond::NoOverflow, to, own),
            _ => {
                self.narrow(RDX, to, t);
                self.put(Inst::Binary(Alu::Compare, RDX, to, wide));
                (Cond::Equal, RDX, None)
            }
        }
    }
}

/// A number that fits into an instruction. If only the lowest half counts, it always
/// does.
pub(super) fn small(n: u64, wide: bool) -> Option<i32> {
    if wide { i32::try_from(n as i64).ok() } else { Some(n as u32 as i32) }
}
