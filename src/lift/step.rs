//! What single instructions do.

use super::*;
use crate::float::{FloatOp, word};
use crate::llvm;
use crate::x64::{Cond, Mem, PRESERVED, RAX, RCX, RDI, RDX, RESULTS, RSI, Shift};

impl Lifter<'_> {
    fn var(&mut self, c: Cell, k: Kind) -> usize {
        let w = &mut self.w;
        *self.vars.entry((c, k)).or_insert_with(|| w.var(if k == Kind::Pointer { "ptr" } else { "i64" }))
    }
    fn set(&mut self, c: Cell, k: Kind, v: Value) {
        // What belongs to the caller has no value here. It can only be moved around.
        if !matches!(k, Kind::Before(_)) {
            let x = self.var(c, k);
            self.w.set(x, v);
        }
        self.now.cells.insert(c, k);
    }
    /// The result of an instruction. The frame stays where it is.
    fn write(&mut self, r: Reg, k: Kind, v: Value) -> Lift<()> {
        if r == RSP || r == RBP {
            return Err("the frame moves".into());
        }
        self.set(Cell::Register(r), k, v);
        Ok(())
    }
    /// What a cell holds now. Only until it is set again.
    fn read(&mut self, c: Cell) -> Lift<(Kind, Value)> {
        let Some(k) = self.now.cells.get(&c).copied() else { return Err(format!("nothing is known about {c:?}")) };
        if matches!(k, Kind::Before(_)) {
            return Ok((k, Value::Const("nothing".into())));
        }
        Ok((k, Value::Var(self.var(c, k))))
    }
    fn number_in(&mut self, c: Cell) -> Lift<Value> {
        match self.read(c)? {
            (Kind::Number, v) => Ok(v),
            // The machine does not tell them apart, and memory does not either.
            (Kind::Pointer, v) => Ok(code!(self.w, "ptrtoint ptr ", v, " to i64")),
            _ => Err(format!("{c:?} is not a number")),
        }
    }
    fn pointer_in(&mut self, c: Cell) -> Lift<Value> {
        match self.read(c)? {
            (Kind::Pointer, v) => Ok(v),
            (Kind::Number, v) => Ok(code!(self.w, "inttoptr i64 ", v, " to ptr")),
            _ => Err(format!("{c:?} is not a pointer")),
        }
    }
    fn number(&mut self, r: Reg) -> Lift<Value> {
        self.number_in(Cell::Register(r))
    }
    fn pointer(&mut self, r: Reg) -> Lift<Value> {
        self.pointer_in(Cell::Register(r))
    }

    fn plus(&mut self, p: Value, n: i64) -> Value {
        if n == 0 { p } else { code!(self.w, "getelementptr i8, ptr ", p, format!(", i64 {n}")) }
    }
    /// The address of memory, or the slot that it is.
    pub(super) fn place(&mut self, m: Mem) -> Lift<Result<Value, i32>> {
        let place = self.fixed(Mem { index: None, ..m })?;
        let Some((i, scale)) = m.index else { return Ok(place) };
        let Ok(p) = place else { return Err("an index into slots".into()) };
        let i = self.number(i)?;
        let by = code!(self.w, "mul i64 ", i, format!(", {scale}"));
        Ok(Ok(code!(self.w, "getelementptr i8, ptr ", p, ", i64 ", by)))
    }
    fn fixed(&mut self, m: Mem) -> Lift<Result<Value, i32>> {
        if m.base == RSP {
            return Err("memory below the frame".into());
        }
        if m.base != RBP {
            let p = self.pointer(m.base)?;
            return Ok(Ok(self.plus(p, i64::from(m.plus))));
        }
        let inside = |r: &Region| (i64::from(r.at)..i64::from(r.at) + r.size.max(1).next_multiple_of(8) as i64).contains(&i64::from(m.plus));
        if let Some(k) = self.e.regions[self.id].iter().position(inside) {
            let p = self.memory[k].clone();
            return Ok(Ok(self.plus(p, i64::from(m.plus - self.e.regions[self.id][k].at))));
        }
        // All regions begin and end at multiples of 8, so none is touched by a slot.
        if m.plus % 8 == 0 && (-self.frame..=-8).contains(&m.plus) { Ok(Err(m.plus)) } else { Err("memory outside of the frame".into()) }
    }

    fn extended(&mut self, v: Value, bits: u32, signed: bool) -> Value {
        if bits == 64 { v } else { code!(self.w, format!("{} i{bits} ", if signed { "sext" } else { "zext" }), v, " to i64") }
    }
    fn lowest(&mut self, v: Value, bits: u32) -> Value {
        if bits == 64 { v } else { code!(self.w, "trunc i64 ", v, format!(" to i{bits}")) }
    }

    /// Goes on only if this holds. Otherwise the result is undefined, so the comparison
    /// can only succeed if it always holds.
    fn insist(&mut self, c: Value) {
        let (good, bad) = (self.w.block(), self.w.block());
        self.w.branch(c, good, bad);
        self.w.cur = bad;
        self.w.unreachable();
        self.w.cur = good;
    }

    /// A word that arrives in a register. All 64 bits are set: whoever hands it over
    /// takes care of that.
    pub(super) fn receive(&mut self, c: Cell, word: Word, v: Value) {
        let (kind, v) = match word {
            Word::Address => (Kind::Pointer, v),
            Word::Length => (Kind::Number, v),
            Word::Bool => (Kind::Number, self.extended(v, 1, false)),
            Word::Int(t) => (Kind::Number, self.extended(v, t.bits, t.signed)),
        };
        self.set(c, kind, v);
    }
    /// The other direction, which makes sure that all bits are set.
    pub(super) fn hand_over(&mut self, c: Cell, word: Word) -> Lift<Value> {
        let (bits, signed) = match word {
            Word::Address => return self.pointer_in(c),
            Word::Length => return self.number_in(c),
            Word::Bool => (1, false),
            Word::Int(t) => (t.bits, t.signed),
        };
        let v = self.number_in(c)?;
        let low = self.lowest(v.clone(), bits);
        if bits < 64 {
            let all = self.extended(low.clone(), bits, signed);
            let same = code!(self.w, "icmp eq i64 ", all, ", ", v);
            self.insist(same);
        }
        Ok(low)
    }

    pub(super) fn give_back(&mut self) -> Lift<()> {
        let f = &self.p.functions[self.id];
        for r in preserved(f) {
            if self.now.cells.get(&Cell::Register(r)) != Some(&Kind::Before(r)) {
                return Err(format!("{r} is not given back as it was"));
            }
        }
        let gives = signature(f).1;
        let mut words = vec![];
        for (w, r) in gives.iter().zip(RESULTS) {
            words.push(self.hand_over(Cell::Register(r), *w)?);
        }
        let ty = llvm::result_type(&gives);
        let v = match words.as_slice() {
            [] => None,
            [v] => Some(v.clone()),
            [a, n, ..] => {
                let half = code!(self.w, "insertvalue { ptr, i64 } poison, ptr ", a, ", 0");
                Some(code!(self.w, "insertvalue { ptr, i64 } ", half, ", i64 ", n, ", 1"))
            }
        };
        self.w.ret(&ty, v);
        Ok(())
    }

    fn call(&mut self, to: u64) -> Lift<()> {
        if to == self.e.print {
            let (from, n) = (self.pointer(RDI)?, self.number(RSI)?);
            llvm::print(&mut self.w, from, n);
            self.forget(&PRESERVED);
            return Ok(());
        }
        if to == self.e.read {
            let (into, n) = (self.pointer(RDI)?, self.number(RSI)?);
            let v = llvm::read(&mut self.w, into, n);
            self.forget(&PRESERVED);
            return self.write(RAX, Kind::Number, v);
        }
        let [new, free, grow] = self.e.heap;
        if to == new {
            let size = self.number(RDI)?;
            let v = llvm::new(&mut self.w, size);
            self.forget(&PRESERVED);
            return self.write(RAX, Kind::Pointer, v);
        }
        if to == free || to == grow {
            let (at, size) = (self.pointer(RDI)?, self.number(RSI)?);
            if to == free { llvm::free(&mut self.w, at, size) } else { llvm::grow(&mut self.w, at, size) }
            self.forget(&PRESERVED);
            return Ok(());
        }
        if to == self.e.join {
            let thread = self.pointer(RDI)?;
            let v = llvm::join(&mut self.w, thread);
            self.forget(&PRESERVED);
            return self.write(RAX, Kind::Pointer, v);
        }
        // What starts a function in a thread does the same as the function, as far as anyone
        // can tell. But its result is something else, so one may not stand for the other.
        let started = self.e.threads.iter().position(|t| *t == Some(to));
        let id = started.or(self.e.functions.iter().position(|f| f.0 == to)).ok_or("a call to something that is no function")?;
        let callee = &self.p.functions[id];
        if callee.in_thread != started.is_some() {
            return Err("this function belongs in a thread".into());
        }
        let (takes, gives) = signature(callee);
        let kept: Vec<Reg> = preserved(callee).collect();
        let mut parts = vec![format!("call {} @{}(", llvm::result_type(&gives), Names::Numbered.of(self.p, id)).into()];
        for (i, (w, r)) in takes.iter().zip(ARGUMENTS).enumerate() {
            let v = self.hand_over(Cell::Register(r), *w)?;
            parts.push(format!("{}{} ", if i > 0 { ", " } else { "" }, w.llvm()).into());
            parts.push(v.into());
        }
        parts.push(")".into());
        if gives.is_empty() {
            self.w.effect(parts);
            self.forget(&kept);
            return Ok(());
        }
        let v = self.w.code(parts);
        self.forget(&kept);
        if let [w] = gives.as_slice() {
            self.receive(Cell::Register(RESULTS[0]), *w, v);
            return Ok(());
        }
        for (k, (w, r)) in gives.iter().zip(RESULTS).enumerate() {
            let part = code!(self.w, "extractvalue { ptr, i64 } ", &v, format!(", {k}"));
            self.receive(Cell::Register(r), *w, part);
        }
        Ok(())
    }
    /// A callee may change every register but these. It cannot change slots, as no pointer
    /// leads there. That it gives those registers and the frame back is checked for every
    /// function.
    fn forget(&mut self, kept: &[Reg]) {
        self.now.cells.retain(|c, _| match c {
            Cell::Slot(_) => true,
            Cell::Register(r) => kept.contains(r),
        });
        self.now.flags = None;
    }

    fn float(&mut self, op: FloatOp, wide: bool) -> Lift<()> {
        use FloatOp::*;
        // The operands as words of their size, which has to be all there is.
        let from = match op {
            FromSigned | FromUnsigned => 64,
            Convert => word(!wide).bits,
            _ => word(wide).bits,
        };
        let mut args = vec![];
        for r in [RAX, RCX].into_iter().take(op.operands()) {
            let v = self.number(r)?;
            args.push(self.lowest(v, from));
        }
        let v = llvm::float(&mut self.w, op, wide, &args);
        let bits = if let [Word::Int(t)] = llvm::words(&op.result(wide)).as_slice() { t.bits } else { 1 };
        let v = self.extended(v, bits, false);
        self.lose(RCX);
        self.lose(RDX);
        self.now.flags = None;
        self.write(RAX, Kind::Number, v)
    }

    fn lose(&mut self, r: Reg) {
        self.now.cells.remove(&Cell::Register(r));
    }

    fn compare(&mut self, how: Flags, wide: bool, a: Value, b: Value) {
        let [x, y] = self.flags;
        self.w.set(x, a);
        self.w.set(y, b);
        self.now.flags = Some((how, wide));
    }
    pub(super) fn condition(&mut self, c: Cond) -> Lift<Value> {
        let (how, wide) = self.now.flags.ok_or("the flags are not known")?;
        let bits = if wide { 64 } else { 32 };
        let [x, y] = self.flags.map(Value::Var).map(|v| self.lowest(v, bits));
        let name = match how {
            Flags::Add => "add",
            Flags::Sub => "sub",
            Flags::Multiply | Flags::MultiplyWide => "mul",
        };
        let over = |l: &mut Self, sign: &str| {
            let pair = code!(l.w, format!("call {{ i{bits}, i1 }} @llvm.{sign}{name}.with.overflow.i{bits}(i{bits} "), &x, format!(", i{bits} "), &y, ")");
            code!(l.w, format!("extractvalue {{ i{bits}, i1 }} "), pair, ", 1")
        };
        let test = match (c, how) {
            (Cond::Overflow | Cond::NoOverflow, _) | (Cond::Below | Cond::AboveEqual, Flags::Add) => {
                let carry = how == Flags::MultiplyWide || matches!(c, Cond::Below | Cond::AboveEqual);
                let v = over(self, if carry { "u" } else { "s" });
                let not = matches!(c, Cond::NoOverflow | Cond::AboveEqual);
                return Ok(if not { code!(self.w, "xor i1 ", v, ", true") } else { v });
            }
            (_, Flags::Sub) => match c {
                Cond::Below => "ult",
                Cond::AboveEqual => "uge",
                Cond::Equal => "eq",
                Cond::NotEqual => "ne",
                Cond::BelowEqual => "ule",
                Cond::Above => "ugt",
                Cond::Less => "slt",
                Cond::GreaterEqual => "sge",
                Cond::LessEqual => "sle",
                _ => "sgt",
            },
            _ => return Err("this flag is not followed after that instruction".into()),
        };
        Ok(code!(self.w, format!("icmp {test} i{bits} "), x, ", ", y))
    }

    fn binary(&mut self, op: Alu, to: Reg, other: (Kind, Value), wide: bool) -> Lift<()> {
        let (kind, a) = self.read(Cell::Register(to))?;
        let (own, b) = other;
        // Pointers only ever have numbers added to them.
        let moved = match (op, kind, own) {
            (Alu::Add, Kind::Pointer, Kind::Number) if wide => Some((a.clone(), b.clone())),
            (Alu::Add, Kind::Number, Kind::Pointer) if wide => Some((b.clone(), a.clone())),
            (_, Kind::Number, Kind::Number) => None,
            _ => return Err("this is not done with pointers".into()),
        };
        if let Some((p, n)) = moved {
            self.now.flags = None;
            let v = code!(self.w, "getelementptr i8, ptr ", p, ", i64 ", n);
            return self.write(to, Kind::Pointer, v);
        }
        let name = match op {
            Alu::Add => "add",
            Alu::Sub | Alu::Compare => "sub",
            Alu::And => "and",
            Alu::Or => "or",
            Alu::Xor => "xor",
        };
        match op {
            Alu::Add => self.compare(Flags::Add, wide, a.clone(), b.clone()),
            Alu::Sub | Alu::Compare => self.compare(Flags::Sub, wide, a.clone(), b.clone()),
            _ => self.now.flags = None,
        }
        if op == Alu::Compare {
            return Ok(());
        }
        self.compute(name, to, a, b, wide)
    }
    /// The lowest half counts if this is not `wide`, and the rest becomes zero.
    fn compute(&mut self, name: &str, to: Reg, a: Value, b: Value, wide: bool) -> Lift<()> {
        let bits = if wide { 64 } else { 32 };
        let (a, b) = (self.lowest(a, bits), self.lowest(b, bits));
        let v = code!(self.w, format!("{name} i{bits} "), a, ", ", b);
        let v = self.extended(v, bits, false);
        self.write(to, Kind::Number, v)
    }
    fn multiply(&mut self, to: Reg, a: Value, b: Value, wide: bool) -> Lift<()> {
        self.compare(Flags::Multiply, wide, a.clone(), b.clone());
        self.compute("mul", to, a, b, wide)
    }

    /// Any instruction but those that end a block.
    pub(super) fn step(&mut self, i: Inst, next: u64) -> Lift<()> {
        match i {
            Inst::Move(to, from) => {
                let (k, v) = self.read(Cell::Register(from))?;
                self.write(to, k, v)
            }
            Inst::Set(to, n) => self.write(to, Kind::Number, Value::from(i128::from(n as i64))),
            Inst::Load { to, from, size, signed } => match self.place(from)? {
                Ok(p) => {
                    let bits = u32::from(size) * 8;
                    let v = code!(self.w, format!("load i{bits}, ptr "), p, ", align 1");
                    let v = self.extended(v, bits, signed);
                    self.write(to, Kind::Number, v)
                }
                Err(slot) if size == 8 => {
                    let (k, v) = self.read(Cell::Slot(slot))?;
                    self.write(to, k, v)
                }
                Err(_) => Err("part of a slot".into()),
            },
            Inst::Store { to, from, size } => match self.place(to)? {
                Ok(p) => {
                    let bits = u32::from(size) * 8;
                    let v = self.number(from)?;
                    let v = self.lowest(v, bits);
                    effect!(self.w, format!("store i{bits} "), v, ", ptr ", p, ", align 1");
                    Ok(())
                }
                Err(slot) if size == 8 => {
                    let (k, v) = self.read(Cell::Register(from))?;
                    self.set(Cell::Slot(slot), k, v);
                    Ok(())
                }
                Err(_) => Err("part of a slot".into()),
            },
            Inst::Address(to, m) => match self.place(m)? {
                Ok(p) => self.write(to, Kind::Pointer, p),
                Err(_) => Err("a pointer to a slot".into()),
            },
            Inst::Here(to, n) => {
                let at = target(next, n);
                let k = self.e.constants[self.id].iter().position(|c| c.0 == at).ok_or("the address of something unknown")?;
                self.write(to, Kind::Pointer, Value::Const(format!("@bytes.{}.{k}", self.id)))
            }
            Inst::Binary(op, to, from, wide) => {
                let other = self.read(Cell::Register(from))?;
                self.binary(op, to, other, wide)
            }
            Inst::With(op, to, n, wide) => self.binary(op, to, (Kind::Number, Value::from(i128::from(n))), wide),
            Inst::Multiply(to, from, wide) => {
                let (a, b) = (self.number(to)?, self.number(from)?);
                self.multiply(to, a, b, wide)
            }
            Inst::MultiplyBy(to, from, n, wide) => {
                let a = self.number(from)?;
                self.multiply(to, a, Value::from(i128::from(n)), wide)
            }
            Inst::MultiplyWide(by) => {
                let (a, b) = (self.number(RAX)?, self.number(by)?);
                self.compare(Flags::MultiplyWide, true, a.clone(), b.clone());
                let v = code!(self.w, "mul i64 ", a, ", ", b);
                self.lose(RDX);
                self.write(RAX, Kind::Number, v)
            }
            Inst::Extend { to, from, size, signed } => {
                let v = match self.read(Cell::Register(from))? {
                    (Kind::Number, v) => v,
                    (Kind::Byte, v) if size == 1 => v,
                    _ => return Err(format!("{from} is not a number")),
                };
                let bits = u32::from(size) * 8;
                let low = self.lowest(v, bits);
                let v = self.extended(low, bits, signed);
                self.write(to, Kind::Number, v)
            }
            Inst::Shift(..) | Inst::ShiftBy(..) => {
                let (how, to, by) = match i {
                    Inst::Shift(how, to) => {
                        let by = self.number(RCX)?;
                        (how, to, code!(self.w, "and i64 ", by, ", 63"))
                    }
                    Inst::ShiftBy(how, to, n @ 1..=63) => (how, to, Value::from(i128::from(n))),
                    _ => return Err("a shift by this number".into()),
                };
                let v = self.number(to)?;
                let name = match how {
                    Shift::Left => "shl",
                    Shift::Right => "lshr",
                    Shift::SignedRight => "ashr",
                };
                let v = code!(self.w, format!("{name} i64 "), v, ", ", by);
                self.now.flags = None;
                self.write(to, Kind::Number, v)
            }
            Inst::Sign { wide } => {
                let bits = if wide { 64 } else { 32 };
                let v = self.number(RAX)?;
                let v = self.lowest(v, bits);
                let v = code!(self.w, format!("ashr i{bits} "), v, format!(", {}", bits - 1));
                let v = self.extended(v, bits, false);
                self.write(RDX, Kind::Number, v)
            }
            Inst::Divide { by, signed, wide } => self.divide(by, signed, if wide { 64 } else { 32 }),
            Inst::Flag(c, to) => {
                let c = self.condition(c)?;
                let v = self.extended(c, 1, false);
                self.write(to, Kind::Byte, v)
            }
            Inst::Call(n) => self.call(target(next, n)),
            Inst::CopyBytes => {
                let (to, from, n) = (self.pointer(RDI)?, self.pointer(RSI)?, self.number(RCX)?);
                llvm::copy(&mut self.w, &to, &from, &n);
                [RDI, RSI, RCX].iter().for_each(|r| self.lose(*r));
                Ok(())
            }
            Inst::Float(op, wide) => self.float(op, wide),
            Inst::Fill(size) => {
                let (to, v, n) = (self.pointer(RDI)?, self.number(RAX)?, self.number(RCX)?);
                let v = self.lowest(v, u32::from(size) * 8);
                if size == 1 {
                    llvm::fill(&mut self.w, &to, &v, &n);
                } else {
                    llvm::repeat(&mut self.w, &to, &v, u64::from(size), &n);
                }
                [RDI, RCX].iter().for_each(|r| self.lose(*r));
                Ok(())
            }
            _ => Err("this instruction has no place here".into()),
        }
    }

    /// The upper half of the dividend has to be the sign of the lower half, or zero.
    /// Then the processor faults just where the division is undefined in LLVM.
    fn divide(&mut self, by: Reg, signed: bool, bits: u32) -> Lift<()> {
        let (low, high, by) = (self.number(RAX)?, self.number(RDX)?, self.number(by)?);
        let [low, high, by] = [low, high, by].map(|v| self.lowest(v, bits));
        let upper = if signed { code!(self.w, format!("ashr i{bits} "), &low, format!(", {}", bits - 1)) } else { Value::from(0) };
        let same = code!(self.w, format!("icmp eq i{bits} "), high, ", ", upper);
        self.insist(same);
        let sign = if signed { "s" } else { "u" };
        let quotient = code!(self.w, format!("{sign}div i{bits} "), &low, ", ", &by);
        let rest = code!(self.w, format!("{sign}rem i{bits} "), low, ", ", by);
        let (quotient, rest) = (self.extended(quotient, bits, false), self.extended(rest, bits, false));
        self.now.flags = None;
        self.write(RAX, Kind::Number, quotient)?;
        self.write(RDX, Kind::Number, rest)
    }
}
