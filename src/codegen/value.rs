//! What statements compute.

use super::branch::small;
use super::*;
use crate::float::FloatOp;
use crate::layout::builds_in_place;
use crate::mir::{Rvalue, Stmt};
use crate::syntax::{BinOp, UnOp};
use crate::x64::Shift;

impl Generator<'_> {
    pub(super) fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Assign(place, r) => {
                if self.p.place_ty(self.f, place) == Ty::Unit {
                    return;
                }
                self.rvalue(place, r);
            }
            Stmt::Unpack(from, variant, to) => {
                for (i, l) in to {
                    let part = Operand::Copy(Place::from(*from).then(Proj::Field(*variant, *i)));
                    if self.f.locals[*l].ty != Ty::Unit {
                        self.rvalue(&(*l).into(), &Rvalue::Use(part));
                    }
                }
            }
            Stmt::Dead(_) | Stmt::Proof(..) => {}
        }
    }

    /// Where to compute a word: in its own register, unless something that is read later
    /// is there.
    pub(super) fn register_for(&self, place: &Place, later: &[&Operand]) -> Reg {
        match self.spots[place.local] {
            Spot::Word(Cell::Register(r)) if place.proj.is_empty() && !later.iter().any(|o| self.uses(o, r)) => r,
            _ => RAX,
        }
    }

    fn rvalue(&mut self, place: &Place, r: &Rvalue) {
        let ty = self.p.place_ty(self.f, place);
        let nowhere = matches!(self.spots[place.local], Spot::Nothing | Spot::Fixed(_));
        if nowhere {
            return;
        }
        let register = |g: &Self, later: &[&Operand]| g.register_for(place, later);
        let result = match r {
            Rvalue::Use(o) if is_bulky(&ty) => {
                let from = self.bulk(o);
                let to = self.at(place, RDI, RCX).0;
                return self.copy(to, from, self.p.layout(&ty).0);
            }
            Rvalue::Use(Operand::Copy(from)) if words(&ty).len() == 2 && !from.proj.is_empty() => {
                let m = self.at(from, RDX, RCX).0;
                self.put(Inst::Load { to: RAX, from: Mem { plus: m.plus + 8, ..m }, size: 8, signed: false });
                self.put(Inst::Load { to: RDX, from: m, size: 8, signed: false });
                return self.assign_pair(place, Source::Cell(Cell::Register(RDX)), Source::Cell(Cell::Register(RAX)));
            }
            Rvalue::Use(o) if words(&ty).len() == 2 => {
                let (a, n) = self.pair(o);
                return self.assign_pair(place, Source::Cell(a), Source::Cell(n));
            }
            Rvalue::Use(o) => {
                let to = register(self, &[]);
                self.word_in(o, to)
            }
            Rvalue::Bin(op, a, b) | Rvalue::Wrapping(op, a, b) => self.binary(place, *op, a, b),
            Rvalue::Fits(..) | Rvalue::Un(UnOp::Not, _) if !matches!((r, &ty), (Rvalue::Un(..), Ty::Int(_))) => {
                let test = self.test(r);
                let to = register(self, &[]);
                self.answer(test, to);
                to
            }
            Rvalue::Un(_, a) => {
                let Word::Int(t) = self.word_of(a) else { unreachable!("an operator that does not exist here") };
                let to = register(self, &[]);
                self.word(to, a);
                self.put(Inst::With(Alu::Xor, to, -1, t.signed || t.bits == 64));
                if t.bits < 32 && !t.signed {
                    self.narrow(to, to, t);
                }
                to
            }
            Rvalue::Fits(..) => unreachable!("this is always a test"),
            Rvalue::Ref(_, p) => {
                let (m, length, _) = self.at(p, RDX, RCX);
                if words(&ty).len() == 2 {
                    self.address(RAX, m);
                    self.bring(RDX, length.expect("a slice has a length"));
                    return self.assign_pair(place, Source::Cell(Cell::Register(RAX)), Source::Cell(Cell::Register(RDX)));
                }
                let to = register(self, &[]);
                self.address(to, m);
                to
            }
            Rvalue::Slice(_, p, from, to) => {
                self.slice(p, from, to);
                return self.assign_pair(place, Source::Cell(Cell::Register(RAX)), Source::Cell(Cell::Register(RDX)));
            }
            Rvalue::Len(p) => {
                let length = self.at(p, RDX, RCX).1.expect("this has a length");
                let to = register(self, &[]);
                self.bring(to, length);
                to
            }
            Rvalue::Cast(a, t) => {
                let to = register(self, &[]);
                let from = self.word_in(a, to);
                let fits = match self.word_of(a) {
                    Word::Int(f) => f == *t || f.bits < t.bits && (t.signed || !f.signed),
                    _ => true,
                };
                if fits || t.bits == 64 {
                    from
                } else {
                    self.narrow(to, from, *t);
                    to
                }
            }
            Rvalue::Float(FloatOp::Bits | FloatOp::FromBits, _, xs) => {
                let to = register(self, &[]);
                self.word_in(&xs[0], to)
            }
            Rvalue::Float(op, wide, xs) => {
                self.word(RAX, &xs[0]);
                if let Some(b) = xs.get(1) {
                    // This leaves `rax` alone.
                    self.word(RCX, b);
                }
                self.put(Inst::Float(*op, *wide));
                RAX
            }
            Rvalue::Aggregate(id, variant, fields) => {
                let first = self.p.adts[*id as usize].is_enum.then_some(*variant);
                return self.build(place, &ty, fields, |x, i| x.p.offset(&ty, *variant, i as u32), first);
            }
            Rvalue::Array(of, items) => {
                let size = self.p.layout(of).0;
                return self.build(place, &ty, items, |_, i| i as u64 * size, None);
            }
            Rvalue::Empty(_) => {
                let to = self.at(place, RDX, RCX).0;
                self.put(Inst::Set(RAX, 0));
                for (at, size) in chunks(self.p.layout(&ty).0) {
                    self.put(Inst::Store { to: Mem { plus: to.plus + at as i32, ..to }, from: RAX, size: size as u8 });
                }
                return;
            }
            Rvalue::Repeat(x, _) => return self.repeat(place, &ty, x),
            Rvalue::Discr(p) => {
                let from = self.at(p, RDX, RCX).0;
                let to = register(self, &[]);
                self.put(Inst::Load { to, from, size: 4, signed: true });
                to
            }
            Rvalue::Bytes(b) => {
                self.out.constants.push(b.clone());
                self.out.items.push(Item::Constant(RAX, self.out.constants.len() - 1));
                return self.assign_pair(place, Source::Cell(Cell::Register(RAX)), Source::Number(b.len() as u64));
            }
        };
        self.assign(place, result);
    }

    /// The address goes to `rax`, and the length to `rdx`.
    fn slice(&mut self, p: &Place, from: &Operand, to: &Operand) {
        let (m, _, of) = self.at(p, RDX, RCX);
        self.address(RAX, m);
        let one = self.p.project(&of, &Proj::Index(0));
        let size = self.p.layout(&one).0;
        // Loading the second one may use both registers, but loading the first does so
        // after it only if it is not a plain word.
        let waits = self.number(from).is_none() && self.cell(from).is_none();
        if waits {
            self.word(RCX, from);
            let at = self.space(8);
            self.save(at, RCX);
            self.word(RDX, to);
            self.fetch(RCX, at);
        } else {
            self.word(RDX, to);
            self.word(RCX, from);
        }
        self.put(Inst::Binary(Alu::Sub, RDX, RCX, true));
        let index = if [1, 2, 4, 8].contains(&size) {
            (RCX, size as u8)
        } else {
            let size = self.further(0, size);
            self.put(Inst::MultiplyBy(RCX, RCX, size, true));
            (RCX, 1)
        };
        self.put(Inst::Address(RAX, Mem { index: Some(index), ..Mem::at(RAX, 0) }));
    }

    /// Fills a register from the lowest bits of another one.
    pub(super) fn narrow(&mut self, to: Reg, from: Reg, t: IntTy) {
        if t.bits < 64 {
            self.put(Inst::Extend { to, from, size: t.bytes() as u8, signed: t.signed });
        }
    }

    /// Where to put a bulky value together, and whether it is there already then.
    fn target(&mut self, place: &Place, size: u64, parts: &[Operand]) -> (Source, bool) {
        if builds_in_place(self.p, self.f, place, parts) {
            return (self.source_of(place.local), true);
        }
        (Source::Region(self.region(size)), false)
    }
    /// Copies a finished value to its place.
    fn built(&mut self, place: &Place, from: Source, size: u64) {
        let Source::Region(from) = from else { unreachable!("it was built in the frame") };
        let to = self.at(place, RDI, RCX).0;
        self.copy(to, slot(from), size);
    }

    fn build(&mut self, place: &Place, ty: &Ty, parts: &[Operand], offset: impl Fn(&Self, usize) -> u64, variant: Option<u32>) {
        let size = self.p.layout(ty).0;
        // Words that are read from memory might be about to change.
        let mut waiting = vec![];
        for o in parts {
            let ty = self.p.operand_ty(self.f, o);
            let in_memory = matches!(o, Operand::Copy(p) if !p.proj.is_empty() || matches!(self.spots[p.local], Spot::Here(_)));
            let wait = in_memory && !is_bulky(&ty) && ty != Ty::Unit;
            waiting.push(wait.then(|| {
                self.word(RAX, o);
                let at = self.space(8);
                self.save(at, RAX);
                at
            }));
        }
        let (to, there) = self.target(place, size, parts);
        self.clear(to, size);
        let part = |g: &mut Self, plus: u64| {
            let m = g.memory(to);
            Mem { plus: m.plus + plus as i32, ..m }
        };
        if let Some(v) = variant {
            self.put(Inst::Set(RAX, u64::from(v)));
            let to = part(self, 0);
            self.put(Inst::Store { to, from: RAX, size: 4 });
        }
        for (i, (o, wait)) in parts.iter().zip(waiting).enumerate() {
            let ty = self.p.operand_ty(self.f, o);
            let size = self.p.layout(&ty).0;
            let plus = offset(self, i);
            if is_bulky(&ty) {
                let from = self.bulk(o);
                let to = part(self, plus);
                self.copy(to, from, size);
            } else if words(&ty).len() == 2 {
                let (a, n) = self.pair(o);
                let to = part(self, plus);
                self.store_pair(to, [a, n].map(Source::Cell));
            } else if ty != Ty::Unit {
                let from = match wait {
                    Some(at) => self.held(Cell::Slot(at), RAX),
                    None => self.word_in(o, RAX),
                };
                let to = part(self, plus);
                self.put(Inst::Store { to, from, size: size as u8 });
            }
        }
        if !there {
            self.built(place, to, size);
        }
    }

    fn repeat(&mut self, place: &Place, ty: &Ty, x: &Operand) {
        let Ty::Array(of, _) = ty else { unreachable!() };
        let (one, size) = (self.p.layout(of).0, self.p.layout(ty).0);
        let bulky = is_bulky(of);
        let zero = matches!(x, Operand::Int(0, _) | Operand::Bool(false) | Operand::Float(0, _)) || one == 1 && !bulky && self.number(x) == Some(0);
        if !bulky && size > 0 && !zero {
            self.word(RAX, x);
        }
        let (to, there) = self.target(place, size, std::slice::from_ref(x));
        if size == 0 {
            return;
        }
        if zero {
            self.clear(to, size);
        } else if !bulky {
            self.repeated(to, one, size / one);
        } else {
            self.repeat_bulky(to, x, one, size);
        }
        if !there {
            self.built(place, to, size);
        }
    }
    fn repeat_bulky(&mut self, to: Source, x: &Operand, one: u64, size: u64) {
        let from = self.bulk(x);
        let again = self.label();
        // The copy needs `rcx` for itself if it is large.
        let small = one <= SMALL;
        let count = if small { RCX } else { RDX };
        if !small {
            self.address(RAX, from);
        }
        self.put(Inst::Set(count, 0));
        if small {
            self.bring(RDI, to);
        }
        self.out.items.push(Item::Label(again));
        if small {
            self.copy(Mem { index: Some((count, 1)), ..Mem::at(RDI, 0) }, from, one);
        } else {
            self.bring(RDI, to);
            self.put(Inst::Binary(Alu::Add, RDI, count, true));
            self.copy(Mem::at(RDI, 0), Mem::at(RAX, 0), one);
        }
        self.put(Inst::With(Alu::Add, count, one as i32, true));
        self.put(Inst::With(Alu::Compare, count, size as i32, true));
        self.out.items.push(Item::Branch(Cond::NotEqual, again));
    }

    /// Computes a word, and tells where it is then.
    fn binary(&mut self, place: &Place, op: BinOp, a: &Operand, b: &Operand) -> Reg {
        let t = match self.word_of(a) {
            Word::Int(t) => Some(t),
            _ => None,
        };
        match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let test = self.test(&Rvalue::Bin(op, a.clone(), b.clone()));
                let to = self.register_for(place, &[]);
                self.answer(test, to);
                to
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let to = self.register_for(place, &[b]);
                let t = t.expect("arithmetic is on integers");
                self.arithmetic(op, a, b, to, t.bits == 64);
                if t.signed || t.bits < 32 {
                    self.narrow(to, to, t);
                }
                to
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let to = self.register_for(place, &[b]);
                self.arithmetic(op, a, b, to, t.is_some_and(|t| t.signed || t.bits == 64));
                to
            }
            BinOp::Shl | BinOp::Shr => self.shift(place, op, a, b, t.expect("integers are shifted")),
            BinOp::Div | BinOp::Rem => self.divide(place, op, a, b, t.expect("integers are divided")),
            BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Join => unreachable!("{op:?} is not computed"),
        }
    }

    /// One instruction on two operands. The result still has to be narrowed.
    pub(super) fn arithmetic(&mut self, op: BinOp, a: &Operand, b: &Operand, to: Reg, wide: bool) {
        // A number is best as the second one, and what is there already as the first.
        let swap = op != BinOp::Sub && self.number(a).is_some() && self.number(b).is_none();
        let swap = swap && !self.uses(a, to);
        let (a, b) = if swap { (b, a) } else { (a, b) };
        let n = self.number(b).and_then(|n| small(n, wide));
        if let (BinOp::Mul, Some(n)) = (op, n) {
            let from = self.word_in(a, to);
            return self.put(Inst::MultiplyBy(to, from, n, wide));
        }
        self.word(to, a);
        let op = match op {
            BinOp::Add => Alu::Add,
            BinOp::Sub => Alu::Sub,
            BinOp::BitAnd => Alu::And,
            BinOp::BitOr => Alu::Or,
            BinOp::BitXor => Alu::Xor,
            _ => {
                let by = self.word_in(b, RCX);
                return self.put(Inst::Multiply(to, by, wide));
            }
        };
        if let Some(n) = n {
            return self.put(Inst::With(op, to, n, wide));
        }
        let by = self.word_in(b, RCX);
        self.put(Inst::Binary(op, to, by, wide));
    }

    fn shift(&mut self, place: &Place, op: BinOp, a: &Operand, b: &Operand, t: IntTy) -> Reg {
        let how = match op {
            BinOp::Shl => Shift::Left,
            _ if t.signed => Shift::SignedRight,
            _ => Shift::Right,
        };
        let to = self.register_for(place, &[b]);
        self.word(to, a);
        match self.number(b) {
            Some(n) => {
                if n & 63 != 0 {
                    self.put(Inst::ShiftBy(how, to, (n & 63) as u8));
                }
            }
            None => {
                self.word(RCX, b);
                self.put(Inst::Shift(how, to));
            }
        }
        if op == BinOp::Shl {
            self.narrow(to, to, t);
        }
        to
    }

    fn divide(&mut self, place: &Place, op: BinOp, a: &Operand, b: &Operand, t: IntTy) -> Reg {
        let (rest, wide) = (op == BinOp::Rem, t.bits == 64);
        if let Some(n) = self.number(b).filter(|n| !t.signed && n.is_power_of_two() && *n < 1 << 31) {
            let to = self.register_for(place, &[]);
            self.word(to, a);
            if rest {
                self.put(Inst::With(Alu::And, to, n as i32 - 1, wide));
            } else if n > 1 {
                self.put(Inst::ShiftBy(Shift::Right, to, n.trailing_zeros() as u8));
            }
            return to;
        }
        self.word(RAX, a);
        let by = self.word_in(b, RCX);
        self.put(if t.signed { Inst::Sign { wide } } else { Inst::Set(RDX, 0) });
        self.put(Inst::Divide { by, signed: t.signed, wide });
        let from = if rest { RDX } else { RAX };
        if t.signed || t.bits < 32 {
            self.narrow(from, from, t);
        }
        from
    }
}
