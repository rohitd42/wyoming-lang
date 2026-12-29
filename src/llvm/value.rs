//! What statements compute, and how blocks end.

use super::*;
use crate::layout::ROOM;
use crate::mir::Act;

impl Translator<'_> {
    /// What to assign to the place. `None` if it has been written there already.
    pub(super) fn rvalue(&mut self, place: &Place, r: &Rvalue) -> Option<Got> {
        let ty = self.p.place_ty(self.f, place);
        Some(match r {
            Rvalue::Use(o) => self.operand(o),
            Rvalue::Bin(op, a, b) | Rvalue::Wrapping(op, a, b) => Got::Word(self.binary(*op, a, b)),
            Rvalue::Fits(op, a, b) => Got::Word(self.fits(*op, a, b)),
            Rvalue::Un(UnOp::Not, a) => {
                let t = self.word_of(a);
                let a = self.word(a);
                let ones = if t == Word::Bool { "true" } else { "-1" };
                Got::Word(code!(self.w, format!("xor {} ", t.llvm()), a, format!(", {ones}")))
            }
            Rvalue::Un(..) => unreachable!("an operator that does not exist here"),
            Rvalue::Ref(_, p) => {
                let at = self.at(p);
                at.length.map_or(Got::Word(at.address.clone()), |n| Got::Pair(at.address, n))
            }
            Rvalue::Slice(_, p, from, to) => {
                let at = self.at(p);
                let (from, to) = (self.word(from), self.word(to));
                let of = self.p.project(&at.ty, &Proj::Index(0));
                let by = self.scaled(from.clone(), &of);
                let address = self.offset(at.address, by);
                Got::Pair(address, code!(self.w, "sub i64 ", to, ", ", from))
            }
            Rvalue::Len(p) => {
                let at = self.at(p);
                Got::Word(match (&at.ty, at.length) {
                    (Ty::Array(_, n), _) => number(*n),
                    (_, Some(n)) => n,
                    _ => unreachable!("this has no length"),
                })
            }
            Rvalue::Cast(a, to) => {
                let from = self.word_of(a);
                let a = self.word(a);
                Got::Word(self.resize(a, from, to.bits))
            }
            Rvalue::Float(op, wide, xs) => {
                let xs: Vec<Value> = xs.iter().map(|x| self.word(x)).collect();
                Got::Word(float(&mut self.w, *op, *wide, &xs))
            }
            Rvalue::Aggregate(_, variant, fields) => return self.build(place, &ty, fields, |x, i| x.offset(&ty, *variant, i as u32), Some(*variant)),
            Rvalue::Array(of, items) => {
                let size = self.p.layout(of).0;
                return self.build(place, &ty, items, |_, i| i as u64 * size, None);
            }
            Rvalue::Repeat(x, _) => return self.repeat(place, &ty, x),
            Rvalue::Discr(p) => {
                let at = self.at(p);
                Got::Word(code!(self.w, "load i32, ptr ", at.address, ", align 1"))
            }
            Rvalue::Empty(_) => {
                let address = self.at(place).address;
                fill(&mut self.w, &address, &number(0), &number(self.p.layout(&ty).0));
                return None;
            }
            Rvalue::Bytes(b) => {
                self.constants.push(b.to_vec());
                let name = format!("@bytes.{}.{}", self.id, self.constants.len() - 1);
                Got::Pair(Value::Const(name), number(b.len() as u64))
            }
        })
    }

    /// Puts the parts of a bulky value in place. They may come from the old value, so
    /// unless that is impossible it is put together elsewhere.
    fn build(&mut self, place: &Place, ty: &Ty, parts: &[Operand], at: impl Fn(&Program, usize) -> u64, variant: Option<u32>) -> Option<Got> {
        let size = self.p.layout(ty).0;
        let got: Vec<Got> = parts.iter().map(|o| self.operand(o)).collect();
        let to = self.target(place, size, parts);
        if size > 0 {
            // Gaps between fields hold zeros, so that a copy never reads nothing.
            fill(&mut self.w, &to, &number(0), &number(size));
        }
        if let (Ty::Adt(id), Some(v)) = (ty, variant) && self.p.adts[*id as usize].is_enum {
            effect!(self.w, format!("store i32 {v}, ptr "), &to, ", align 1");
        }
        for (i, (o, v)) in parts.iter().zip(got).enumerate() {
            let ty = self.p.operand_ty(self.f, o);
            let to = self.offset(to.clone(), number(at(self.p, i)));
            self.store(&to, &ty, v);
        }
        self.built(place, to)
    }
    /// Where to put a value together.
    fn target(&mut self, place: &Place, size: u64, parts: &[Operand]) -> Value {
        if builds_in_place(self.p, self.f, place, parts) && let Spot::Memory(m) = &self.spots[place.local] {
            return m.clone();
        }
        self.w.alloca(size)
    }
    fn built(&self, place: &Place, to: Value) -> Option<Got> {
        let there = matches!(&self.spots[place.local], Spot::Memory(m) if place.proj.is_empty() && *m == to);
        (!there).then_some(Got::At(to))
    }

    fn repeat(&mut self, place: &Place, ty: &Ty, x: &Operand) -> Option<Got> {
        let Ty::Array(of, _) = ty else { unreachable!() };
        let (one, size) = (self.p.layout(of).0, self.p.layout(ty).0);
        let v = self.operand(x);
        let to = self.target(place, size, std::slice::from_ref(x));
        match v {
            _ if size == 0 => {}
            Got::Word(v) if one == 1 => {
                let byte = if **of == Ty::Bool { code!(self.w, "zext i1 ", v, " to i8") } else { v };
                fill(&mut self.w, &to, &byte, &number(size));
            }
            _ if is_zero(x) => fill(&mut self.w, &to, &number(0), &number(size)),
            Got::Word(v) if self.w.is_piece => repeat(&mut self.w, &to, &v, one, &number(size / one)),
            v => {
                let i = self.w.var("i64");
                let (round, done) = (self.w.block(), self.w.block());
                self.w.set(i, number(0));
                self.w.goto(round);
                self.w.cur = round;
                let here = self.offset(to.clone(), Value::Var(i));
                self.store(&here, of, v);
                let next = code!(self.w, "add i64 ", Value::Var(i), ", ", number(one));
                self.w.set(i, next);
                let more = code!(self.w, "icmp ne i64 ", Value::Var(i), ", ", number(size));
                self.w.branch(more, round, done);
                self.w.cur = done;
            }
        }
        self.built(place, to)
    }

    fn word_of(&self, o: &Operand) -> Word {
        words(&self.p.operand_ty(self.f, o))[0]
    }
    fn resize(&mut self, v: Value, from: Word, bits: u32) -> Value {
        let (signed, have) = if let Word::Int(t) = from { (t.signed, t.bits) } else { (false, 1) };
        let how = match have.cmp(&bits) {
            std::cmp::Ordering::Less if signed => "sext",
            std::cmp::Ordering::Less => "zext",
            std::cmp::Ordering::Equal => return v,
            std::cmp::Ordering::Greater => "trunc",
        };
        code!(self.w, format!("{how} i{have} "), v, format!(" to i{bits}"))
    }

    /// Arithmetic that wraps, so there is a result for all numbers except zero divisors
    /// and the least number divided by -1.
    fn binary(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Value {
        let (t, u) = (self.word_of(a), self.word_of(b));
        let (x, y) = (self.word(a), self.word(b));
        let signed = matches!(t, Word::Int(t) if t.signed);
        let ty = t.llvm();
        let test = |s: &str| format!("icmp {}{s}", if signed { "s" } else { "u" });
        let name = match op {
            BinOp::Eq => "icmp eq".into(),
            BinOp::Ne => "icmp ne".into(),
            BinOp::Lt => test("lt"),
            BinOp::Le => test("le"),
            BinOp::Gt => test("gt"),
            BinOp::Ge => test("ge"),
            BinOp::Add => "add".into(),
            BinOp::Sub => "sub".into(),
            BinOp::Mul => "mul".into(),
            BinOp::BitAnd => "and".into(),
            BinOp::BitOr => "or".into(),
            BinOp::BitXor => "xor".into(),
            BinOp::Div | BinOp::Rem => {
                let Word::Int(n) = t else { unreachable!() };
                let name = match (op, signed) {
                    (BinOp::Div, true) => "sdiv",
                    (BinOp::Div, false) => "udiv",
                    (_, true) => "srem",
                    _ => "urem",
                };
                // Small numbers are divided as i32, so -128 / -1 is 128, which wraps.
                let bits = n.bits.max(32);
                let (x, y) = (self.resize(x, t, bits), self.resize(y, t, bits));
                let r = code!(self.w, format!("{name} i{bits} "), x, ", ", y);
                return self.resize(r, Word::Int(IntTy { bits, ..n }), n.bits);
            }
            BinOp::Shl | BinOp::Shr => {
                let Word::Int(n) = t else { unreachable!() };
                let (x, y) = (self.resize(x, t, 64), self.resize(y, u, 64));
                let y = code!(self.w, "and i64 ", y, ", 63");
                let name = if op == BinOp::Shl { "shl" } else if signed { "ashr" } else { "lshr" };
                let r = code!(self.w, format!("{name} i64 "), x, ", ", y);
                return self.resize(r, Word::Int(IntTy { bits: 64, ..n }), n.bits);
            }
            BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Join => unreachable!("{op:?} is not computed"),
        };
        code!(self.w, format!("{name} {ty} "), x, ", ", y)
    }

    fn fits(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Value {
        let (Word::Int(t), u) = (self.word_of(a), self.word_of(b)) else { return Value::Const("true".into()) };
        let (x, y) = (self.word(a), self.word(b));
        let ty = format!("i{}", t.bits);
        let name = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div | BinOp::Rem => {
                let zero = code!(self.w, format!("icmp ne {ty} "), &y, ", 0");
                if !t.signed {
                    return zero;
                }
                let least = code!(self.w, format!("icmp ne {ty} "), x, format!(", {}", t.min()));
                let minus = code!(self.w, format!("icmp ne {ty} "), y, ", -1");
                let either = code!(self.w, "or i1 ", least, ", ", minus);
                return code!(self.w, "and i1 ", zero, ", ", either);
            }
            BinOp::Shl | BinOp::Shr => {
                let y = self.resize(y, u, 64);
                return code!(self.w, "icmp ult i64 ", y, format!(", {}", t.bits));
            }
            _ => return Value::Const("true".into()),
        };
        let s = if t.signed { "s" } else { "u" };
        let pair = code!(self.w, format!("call {{ {ty}, i1 }} @llvm.{s}{name}.with.overflow.{ty}({ty} "), x, format!(", {ty} "), y, ")");
        let over = code!(self.w, format!("extractvalue {{ {ty}, i1 }} "), pair, ", 1");
        code!(self.w, "xor i1 ", over, ", true")
    }

    pub(super) fn end(&mut self, end: &End, blocks: &[usize]) {
        match end {
            End::Goto(b) => self.w.goto(blocks[*b]),
            End::If(c, yes, no) => {
                let c = self.word(c);
                self.w.branch(c, blocks[*yes], blocks[*no]);
            }
            End::Switch(x, cases, other) => {
                let ty = self.word_of(x).llvm();
                let x = self.word(x);
                for (n, b) in cases {
                    let c = code!(self.w, format!("icmp eq {ty} "), &x, format!(", {n}"));
                    let rest = self.w.block();
                    self.w.branch(c, blocks[*b], rest);
                    self.w.cur = rest;
                }
                self.w.goto(blocks[*other]);
            }
            End::Call { function, args, to, next } => {
                self.call(*function, args, *to);
                self.w.goto(blocks[*next]);
            }
            End::Print(x, next) => {
                let Got::Pair(address, n) = self.operand(x) else { unreachable!("a slice is printed") };
                print(&mut self.w, address, n);
                self.w.goto(blocks[*next]);
            }
            End::Act { act, args, to, next } => {
                self.act(*act, args, &(*to).into());
                self.w.goto(blocks[*next]);
            }
            End::Return => {
                let ty = self.f.locals[RESULT].ty.clone();
                match self.local(RESULT) {
                    Got::Nothing => self.w.ret("void", None),
                    Got::Word(v) => self.w.ret(&words(&ty)[0].llvm(), Some(v)),
                    Got::Pair(a, n) => {
                        let half = code!(self.w, "insertvalue { ptr, i64 } poison, ptr ", a, ", 0");
                        let both = code!(self.w, "insertvalue { ptr, i64 } ", half, ", i64 ", n, ", 1");
                        self.w.ret("{ ptr, i64 }", Some(both));
                    }
                    Got::At(from) => match self.out.clone() {
                        Some(out) => {
                            self.store(&out, &ty, Got::At(from));
                            self.w.ret("void", None);
                        }
                        // A number that was borrowed in between.
                        None => {
                            let Got::Word(v) = self.load(from, &ty) else { return self.w.ret("void", None) };
                            self.w.ret(&words(&ty)[0].llvm(), Some(v));
                        }
                    },
                }
            }
            End::Panic => panic(&mut self.w),
            End::Unreachable => self.w.unreachable(),
        }
    }

    fn call(&mut self, id: usize, args: &[Operand], to: Local) {
        let callee = &self.p.functions[id];
        let result = callee.locals[RESULT].ty.clone();
        let (takes, gives) = signature(callee);
        let mut given = vec![];
        if is_bulky(&result) {
            let Got::At(to) = self.local(to) else { unreachable!() };
            // The proof about this function does not know that the callee fills all of it.
            // So that no byte is ever undefined, it holds something before.
            let size = self.p.layout(&result).0;
            if size > 0 {
                fill(&mut self.w, &to, &number(0), &number(size));
            }
            given.push(to);
        }
        for a in args {
            match self.operand(a) {
                Got::Nothing => {}
                Got::Word(v) => given.push(v),
                Got::Pair(a, n) => given.extend([a, n]),
                Got::At(from) => given.push(match a {
                    // The callee may change it, and nothing else can see the old local.
                    Operand::Move(_) => from,
                    _ => {
                        let ty = self.p.operand_ty(self.f, a);
                        let m = self.w.alloca(self.p.layout(&ty).0);
                        self.store(&m, &ty, Got::At(from));
                        m
                    }
                }),
            }
        }
        let mut parts = vec![format!("call {} @{}(", result_type(&gives), self.names.of(self.p, id)).into()];
        for (i, (w, v)) in takes.iter().zip(given).enumerate() {
            parts.push(format!("{}{} ", if i > 0 { ", " } else { "" }, w.llvm()).into());
            parts.push(v.into());
        }
        parts.push(")".into());
        match gives.len() {
            0 => self.w.effect(parts),
            1 => {
                let v = self.w.code(parts);
                self.assign(&to.into(), Got::Word(v));
            }
            _ => {
                let both = self.w.code(parts);
                let a = code!(self.w, "extractvalue { ptr, i64 } ", &both, ", 0");
                let n = code!(self.w, "extractvalue { ptr, i64 } ", both, ", 1");
                self.assign(&to.into(), Got::Pair(a, n));
            }
        }
    }

    /// What the runtime does, or what is done around it. Values are read when they are
    /// needed: the runtime changes nothing that they could come from.
    fn act(&mut self, act: Act, args: &[Operand], to: &Place) {
        let of = self.p.operand_ty(self.f, &args[0]);
        match act {
            Act::Read => {
                let Got::Pair(a, n) = self.operand(&args[0]) else { unreachable!("a slice is a pair") };
                let v = read(&mut self.w, a, n);
                self.assign(to, Got::Word(v));
            }
            Act::New => {
                let address = new(&mut self.w, number(self.p.layout(&of).0));
                self.assign(to, Got::Word(address.clone()));
                let v = self.operand(&args[0]);
                self.store(&address, &of, v);
            }
            Act::Take => {
                let Ty::Box(of) = of else { unreachable!("this is a Box") };
                let address = self.word(&args[0]);
                let v = self.load(address.clone(), &of);
                self.assign(to, v);
                free(&mut self.w, address, number(self.p.layout(&of).0));
            }
            Act::Push => {
                let (vec, of) = self.vec(&args[0]);
                grow(&mut self.w, vec.clone(), number(self.p.layout(&of).0));
                let v = self.operand(&args[1]);
                let count = self.word_at(&vec, COUNT);
                let more = code!(self.w, "add i64 ", &count, ", 1");
                let place = self.element_of(&vec, &of, count, more);
                self.store(&place, &of, v);
            }
            Act::Pop => {
                let (vec, of) = self.vec(&args[0]);
                let count = self.word_at(&vec, COUNT);
                let last = code!(self.w, "sub i64 ", count, ", 1");
                let place = self.element_of(&vec, &of, last.clone(), last);
                let v = self.load(place, &of);
                self.assign(to, v);
            }
            Act::Free => {
                let Got::At(vec) = self.operand(&args[0]) else { unreachable!("a Vec is in memory") };
                let Ty::Vec(of) = of else { unreachable!("this is a Vec") };
                let address = code!(self.w, "load ptr, ptr ", &vec, ", align 1");
                let room = self.word_at(&vec, ROOM);
                let size = self.scaled(room, &of);
                free(&mut self.w, address, size);
            }
            Act::Join => {
                let thread = self.word(&args[0]);
                let v = join(&mut self.w, thread);
                self.assign(to, Got::Word(v));
            }
            Act::Replace => {
                let place = self.word(&args[0]);
                let new = self.operand(&args[1]);
                let old = self.load(place.clone(), of.target());
                self.assign(to, old);
                self.store(&place, of.target(), new);
            }
        }
    }
    /// The address of a `Vec` behind a reference, and the type of its elements.
    fn vec(&mut self, o: &Operand) -> (Value, Ty) {
        let Ty::Ref(_, ty) = self.p.operand_ty(self.f, o) else { unreachable!("this is a reference") };
        let Ty::Vec(of) = &*ty else { unreachable!("this is a Vec") };
        (self.word(o), (**of).clone())
    }
    /// Sets how many elements there are, and gives the address of one.
    fn element_of(&mut self, vec: &Value, of: &Ty, i: Value, count: Value) -> Value {
        let elements = code!(self.w, "load ptr, ptr ", vec, ", align 1");
        let at = self.offset(vec.clone(), number(COUNT));
        effect!(self.w, "store i64 ", count, ", ptr ", at, ", align 1");
        let by = self.scaled(i, of);
        self.offset(elements, by)
    }
}

fn is_zero(o: &Operand) -> bool {
    matches!(o, Operand::Int(0, _) | Operand::Bool(false) | Operand::Float(0, _))
}
