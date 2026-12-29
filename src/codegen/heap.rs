//! What moves values to and from the heap. The order of loads and stores is that of the
//! LLVM translation, which the check goes by.
//!
//! No argument is in a register that a call or a copy changes, see `allocate`.

use super::*;

impl Generator<'_> {
    pub(super) fn on_heap(&mut self, act: Act, args: &[Operand], to: &Place) {
        let ty = self.p.operand_ty(self.f, &args[0]);
        let nowhere = matches!(self.spots[to.local], Spot::Nothing | Spot::Fixed(_));
        match act {
            Act::Read => unreachable!("this has nothing to do with the heap"),
            Act::New => {
                self.put(Inst::Set(RDI, self.p.layout(&ty).0));
                self.out.items.push(Item::Call(Target::New));
                self.assign(to, RAX);
                self.put(Inst::Move(RDI, RAX));
                self.put_value(Mem::at(RDI, 0), &ty, &args[0]);
            }
            Act::Take => {
                let Ty::Box(of) = &ty else { unreachable!("this is a Box") };
                self.word(RSI, &args[0]);
                if !nowhere {
                    self.get_value(to, Mem::at(RSI, 0), of);
                }
                self.word(RDI, &args[0]);
                self.put(Inst::Set(RSI, self.p.layout(of).0));
                self.out.items.push(Item::Call(Target::Free));
            }
            Act::Push => {
                let of = self.element_ty(&ty);
                let size = self.p.layout(&of).0;
                self.word(RDI, &args[0]);
                self.put(Inst::Set(RSI, size));
                self.out.items.push(Item::Call(Target::Grow));
                let word = (!is_bulky(&of) && of != Ty::Unit).then(|| self.word_in(&args[1], RAX));
                self.word(RDI, &args[0]);
                self.put(Inst::Load { to: RCX, from: Mem::at(RDI, COUNT as i32), size: 8, signed: false });
                self.put(Inst::Load { to: RDX, from: Mem::at(RDI, 0), size: 8, signed: false });
                self.put(Inst::Address(RSI, Mem::at(RCX, 1)));
                self.put(Inst::Store { to: Mem::at(RDI, COUNT as i32), from: RSI, size: 8 });
                let place = self.scaled(size);
                if let Some(from) = word {
                    self.put(Inst::Store { to: place, from, size: size as u8 });
                } else if size > 0 {
                    self.address(RDI, place);
                    self.put_value(Mem::at(RDI, 0), &of, &args[1]);
                }
            }
            Act::Pop => {
                let of = self.element_ty(&ty);
                let vec = self.word_in(&args[0], RDI);
                self.put(Inst::Load { to: RCX, from: Mem::at(vec, COUNT as i32), size: 8, signed: false });
                self.put(Inst::With(Alu::Add, RCX, -1, true));
                self.put(Inst::Load { to: RDX, from: Mem::at(vec, 0), size: 8, signed: false });
                self.put(Inst::Store { to: Mem::at(vec, COUNT as i32), from: RCX, size: 8 });
                let size = self.p.layout(&of).0;
                if !nowhere && size > 0 {
                    let place = self.scaled(size);
                    self.address(RSI, place);
                    self.get_value(to, Mem::at(RSI, 0), &of);
                }
            }
            Act::Free => {
                let Ty::Vec(of) = &ty else { unreachable!("this is a Vec") };
                let Operand::Move(vec) = args[0] else { unreachable!("a Vec is not Copy") };
                let m = self.at(&vec.into(), RDX, RCX).0;
                self.put(Inst::Load { to: RAX, from: Mem { plus: m.plus + ROOM as i32, ..m }, size: 8, signed: false });
                self.put(Inst::Load { to: RDI, from: m, size: 8, signed: false });
                let size = self.further(0, self.p.layout(of).0);
                self.put(Inst::MultiplyBy(RSI, RAX, size, true));
                self.out.items.push(Item::Call(Target::Free));
            }
            Act::Join => {
                self.word(RDI, &args[0]);
                self.out.items.push(Item::Call(Target::Join));
                self.assign(to, RAX);
            }
            Act::Replace => {
                let of = ty.target().clone();
                if of == Ty::Unit {
                    return;
                }
                if is_bulky(&of) {
                    let place = Mem::at(self.word_in(&args[0], RDX), 0);
                    if !nowhere {
                        self.get_value(to, place, &of);
                    }
                    return self.put_value(place, &of, &args[1]);
                }
                let new = self.word_in(&args[1], RAX);
                let place = Mem::at(self.word_in(&args[0], RSI), 0);
                self.load(RDI, place, &of);
                self.assign(to, RDI);
                self.put(Inst::Store { to: place, from: new, size: self.p.layout(&of).0 as u8 });
            }
        }
    }

    fn element_ty(&self, vec: &Ty) -> Ty {
        let Ty::Vec(of) = vec.target() else { unreachable!("this is a Vec") };
        (**of).clone()
    }
    /// Element `rcx` of those at `rdx`. Might change `rcx`.
    fn scaled(&mut self, size: u64) -> Mem {
        let by = if [1, 2, 4, 8].contains(&size) {
            size as u8
        } else {
            let size = self.further(0, size);
            self.put(Inst::MultiplyBy(RCX, RCX, size, true));
            1
        };
        Mem { base: RDX, index: Some((RCX, by)), plus: 0 }
    }
    /// Copies a value from memory at `rsi` or a register that lasts.
    fn get_value(&mut self, to: &Place, from: Mem, ty: &Ty) {
        if is_bulky(ty) {
            let to = self.at(to, RDI, RCX).0;
            self.copy(to, from, self.p.layout(ty).0);
        } else if *ty != Ty::Unit {
            self.load(RAX, from, ty);
            self.assign(to, RAX);
        }
    }
    /// Copies a value to memory at `rdi` or a register that lasts.
    fn put_value(&mut self, to: Mem, ty: &Ty, o: &Operand) {
        if is_bulky(ty) {
            let from = self.bulk(o);
            self.copy(to, from, self.p.layout(ty).0);
        } else if *ty != Ty::Unit {
            let from = self.word_in(o, RAX);
            self.put(Inst::Store { to, from, size: self.p.layout(ty).0 as u8 });
        }
    }
}
