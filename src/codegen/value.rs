//! What statements compute.

use super::*;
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
                    self.rvalue(&(*l).into(), &Rvalue::Use(part));
                }
            }
            Stmt::Dead(_) | Stmt::Proof(..) => {}
        }
    }

    fn rvalue(&mut self, place: &Place, r: &Rvalue) {
        let ty = self.p.place_ty(self.f, place);
        match r {
            Rvalue::Use(o) if is_bulky(&ty) => {
                let to = self.at(place).0;
                return self.copy(to, o, self.p.layout(&ty).0);
            }
            Rvalue::Use(o) => match words(&ty).len() {
                0 => return,
                1 => self.word(RAX, o),
                _ => {
                    let (a, n) = self.pair(o);
                    self.fetch(RAX, a);
                    self.fetch(RDX, n);
                }
            },
            Rvalue::Bin(op, a, b) | Rvalue::Wrapping(op, a, b) => self.binary(*op, a, b),
            Rvalue::Fits(op, a, b) => self.fits(*op, a, b),
            Rvalue::Un(UnOp::Not, a) => {
                self.word(RAX, a);
                match self.word_of(a) {
                    Word::Int(t) => {
                        self.put(Inst::With(Alu::Xor, RAX, -1, true));
                        self.narrow(RAX, t);
                    }
                    _ => self.put(Inst::With(Alu::Xor, RAX, 1, true)),
                }
            }
            Rvalue::Un(..) => unreachable!("an operator that does not exist here"),
            Rvalue::Ref(_, p) => {
                let (m, length, _) = self.at(p);
                self.address(RAX, m);
                if let (Some(n), 2) = (length, words(&ty).len()) {
                    self.bring(RDX, n);
                }
            }
            Rvalue::Slice(_, p, from, to) => {
                let (m, _, of) = self.at(p);
                self.address(RAX, m);
                // Places use other registers.
                self.word(RCX, from);
                self.word(RDX, to);
                self.put(Inst::Binary(Alu::Sub, RDX, RCX, true));
                let of = self.p.project(&of, &Proj::Index(0));
                self.advance(RAX, RCX, &of);
            }
            Rvalue::Len(p) => {
                let length = self.at(p).1.expect("this has a length");
                self.bring(RAX, length);
            }
            Rvalue::Cast(a, to) => {
                self.word(RAX, a);
                self.narrow(RAX, *to);
            }
            Rvalue::Aggregate(id, variant, fields) => {
                let first = self.p.adts[*id as usize].is_enum.then_some(*variant);
                return self.build(place, &ty, fields, |x, i| x.p.offset(&ty, *variant, i as u32), first);
            }
            Rvalue::Array(of, items) => {
                let size = self.p.layout(of).0;
                return self.build(place, &ty, items, |_, i| i as u64 * size, None);
            }
            Rvalue::Repeat(x, _) => return self.repeat(place, &ty, x),
            Rvalue::Discr(p) => {
                let from = self.at(p).0;
                self.put(Inst::Load { to: RAX, from, size: 4, signed: true });
            }
            Rvalue::Bytes(b) => {
                self.out.constants.push(b.clone());
                self.out.items.push(Item::Constant(RAX, self.out.constants.len() - 1));
                self.put(Inst::Set(RDX, b.len() as u64));
            }
        }
        self.assign(place);
    }

    /// Fills the register from the lowest bits.
    fn narrow(&mut self, r: Reg, t: IntTy) {
        if t.bits < 64 {
            self.put(Inst::Extend { to: r, from: r, size: t.bytes() as u8, signed: t.signed });
        }
    }

    /// Where to put a bulky value together, and whether it is there already then.
    fn target(&mut self, place: &Place, size: u64, parts: &[Operand]) -> (Source, bool) {
        if builds_in_place(self.p, self.f, place, parts) {
            return (self.source_of(place.local), true);
        }
        (Source::Region(self.region(size)), false)
    }
    pub(super) fn fill(&mut self, to: Source, size: u64) {
        self.repeated(to, 1, size);
    }
    fn repeated(&mut self, to: Source, one: u64, count: u64) {
        self.bring(RDI, to);
        self.put(Inst::Set(RCX, count));
        self.put(Inst::Fill(one as u8));
    }
    /// Copies a finished value to its place.
    fn built(&mut self, place: &Place, from: Source, size: u64) {
        if size > 0 {
            let to = self.at(place).0;
            self.address(RDI, to);
            self.bring(RSI, from);
            self.put(Inst::Set(RCX, size));
            self.put(Inst::CopyBytes);
        }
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
        if size > 0 {
            self.put(Inst::Set(RAX, 0));
            self.fill(to, size);
        }
        let part = |g: &mut Self, plus: u64| match to {
            Source::Region(at) => slot(at + plus as i32),
            _ => {
                g.bring(COUNT, to);
                Mem::at(COUNT, plus as i32)
            }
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
                let to = part(self, plus);
                self.copy(to, o, size);
            } else if ty != Ty::Unit {
                match wait {
                    Some(at) => self.fetch(RAX, at),
                    None => self.word(RAX, o),
                }
                let to = part(self, plus);
                self.put(Inst::Store { to, from: RAX, size: size as u8 });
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
        if !bulky && size > 0 {
            self.word(RAX, x);
        }
        let (to, there) = self.target(place, size, std::slice::from_ref(x));
        if size == 0 {
            return;
        }
        if one == 1 && !bulky || matches!(x, Operand::Int(0, _) | Operand::Bool(false)) {
            self.fill(to, size);
        } else if !bulky {
            self.repeated(to, one, size / one);
        } else {
            self.bulk(RDX, x);
            self.bring(BASE, to);
            self.put(Inst::Set(COUNT, 0));
            let again = self.label();
            self.out.items.push(Item::Label(again));
            self.put(Inst::Move(RDI, BASE));
            self.put(Inst::Binary(Alu::Add, RDI, COUNT, true));
            self.put(Inst::Move(RSI, RDX));
            self.put(Inst::Set(RCX, one));
            self.put(Inst::CopyBytes);
            self.put(Inst::With(Alu::Add, COUNT, one as i32, true));
            self.put(Inst::With(Alu::Compare, COUNT, size as i32, true));
            self.out.items.push(Item::Branch(Cond::NotEqual, again));
        }
        if !there {
            self.built(place, to, size);
        }
    }

    fn flag(&mut self, c: Cond, to: Reg) {
        self.put(Inst::Flag(c, to));
        self.put(Inst::Extend { to, from: to, size: 1, signed: false });
    }

    /// Both operands, in `rax` and `rcx`.
    fn both(&mut self, a: &Operand, b: &Operand) {
        self.word(RAX, a);
        self.word(RCX, b);
    }

    fn binary(&mut self, op: BinOp, a: &Operand, b: &Operand) {
        self.both(a, b);
        let t = if let Word::Int(t) = self.word_of(a) { Some(t) } else { None };
        let signed = t.is_some_and(|t| t.signed);
        let pick = |s: Cond, u: Cond| if signed { s } else { u };
        let cond = match op {
            BinOp::Eq => Cond::Equal,
            BinOp::Ne => Cond::NotEqual,
            BinOp::Lt => pick(Cond::Less, Cond::Below),
            BinOp::Le => pick(Cond::LessEqual, Cond::BelowEqual),
            BinOp::Gt => pick(Cond::Greater, Cond::Above),
            BinOp::Ge => pick(Cond::GreaterEqual, Cond::AboveEqual),
            BinOp::Add => return self.wrapped(Inst::Binary(Alu::Add, RAX, RCX, true), t),
            BinOp::Sub => return self.wrapped(Inst::Binary(Alu::Sub, RAX, RCX, true), t),
            BinOp::Mul => return self.wrapped(Inst::Multiply(RAX, RCX, true), t),
            BinOp::BitAnd => return self.put(Inst::Binary(Alu::And, RAX, RCX, true)),
            BinOp::BitOr => return self.put(Inst::Binary(Alu::Or, RAX, RCX, true)),
            BinOp::BitXor => return self.put(Inst::Binary(Alu::Xor, RAX, RCX, true)),
            BinOp::Shl => return self.wrapped(Inst::Shift(Shift::Left, RAX), t),
            BinOp::Shr => return self.put(Inst::Shift(if signed { Shift::SignedRight } else { Shift::Right }, RAX)),
            BinOp::Div | BinOp::Rem => {
                let t = t.unwrap();
                let wide = t.bits == 64;
                self.put(if signed { Inst::Sign { wide } } else { Inst::Set(RDX, 0) });
                self.put(Inst::Divide { by: RCX, signed, wide });
                if op == BinOp::Rem {
                    self.put(Inst::Move(RAX, RDX));
                }
                return self.narrow(RAX, t);
            }
            BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Join => unreachable!("{op:?} is not computed"),
        };
        self.put(Inst::Binary(Alu::Compare, RAX, RCX, true));
        self.flag(cond, RAX);
    }
    fn wrapped(&mut self, i: Inst, t: Option<IntTy>) {
        self.put(i);
        self.narrow(RAX, t.expect("arithmetic is on integers"));
    }

    fn fits(&mut self, op: BinOp, a: &Operand, b: &Operand) {
        let Word::Int(t) = self.word_of(a) else { return self.put(Inst::Set(RAX, 1)) };
        self.both(a, b);
        let exact = match op {
            BinOp::Add => Inst::Binary(Alu::Add, RAX, RCX, true),
            BinOp::Sub => Inst::Binary(Alu::Sub, RAX, RCX, true),
            BinOp::Mul if t.bits == 64 && !t.signed => Inst::MultiplyWide(RCX),
            BinOp::Mul => Inst::Multiply(RAX, RCX, true),
            BinOp::Shl | BinOp::Shr => {
                self.put(Inst::With(Alu::Compare, RCX, t.bits as i32, true));
                return self.flag(Cond::Below, RAX);
            }
            BinOp::Div | BinOp::Rem => {
                self.put(Inst::With(Alu::Compare, RCX, 0, true));
                self.flag(Cond::NotEqual, RDX);
                if t.signed {
                    // The least number and -1 have no quotient.
                    self.put(Inst::With(Alu::Compare, RCX, -1, true));
                    self.flag(Cond::NotEqual, RCX);
                    self.put(Inst::Set(SIZE, t.min() as i64 as u64));
                    self.put(Inst::Binary(Alu::Compare, RAX, SIZE, true));
                    self.flag(Cond::NotEqual, RAX);
                    self.put(Inst::Binary(Alu::Or, RAX, RCX, true));
                    return self.put(Inst::Binary(Alu::And, RAX, RDX, true));
                }
                return self.put(Inst::Move(RAX, RDX));
            }
            _ => return self.put(Inst::Set(RAX, 1)),
        };
        self.put(exact);
        if t.bits == 64 {
            let carry = !t.signed && op != BinOp::Mul;
            return self.flag(if carry { Cond::AboveEqual } else { Cond::NoOverflow }, RAX);
        }
        self.put(Inst::Move(RDX, RAX));
        self.narrow(RDX, t);
        self.put(Inst::Binary(Alu::Compare, RDX, RAX, true));
        self.flag(Cond::Equal, RAX);
    }
}
