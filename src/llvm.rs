//! MIR as LLVM IR. The machine code is checked against this translation, so it is
//! trusted, and as direct as possible: each statement on its own, and no `undef` and no
//! `nsw`. Where MIR faults, this does something arbitrary instead.

#[cfg(test)]
mod tests;
mod value;

use crate::layout::{Home, builds_in_place, homes, is_bulky, symbol};
use crate::mir::{End, Function, IntTy, Local, Operand, Place, Program, Proj, RESULT, Rvalue, Stmt, Ty};
use crate::ssa::{Value, Writer};
use crate::syntax::{BinOp, UnOp};
use crate::{code, effect};
use std::fmt::Write;

/// How functions are called in the output.
#[derive(Clone, Copy, PartialEq)]
pub enum Names {
    /// Like in the source where that is possible, to compare with other languages.
    Source,
    /// With a number, so that no name means anything to LLVM or to the verifier.
    Numbered,
    /// Like `Numbered`, but the definition has another name than calls to it. So each
    /// function is looked at by itself, also when it calls itself.
    Alone,
}
impl Names {
    pub fn of(self, p: &Program, id: usize) -> String {
        match self {
            Names::Source => symbol(p, id),
            _ => format!("f{id}.{}", symbol(p, id)),
        }
    }
    fn definition(self, p: &Program, id: usize) -> String {
        if self == Names::Alone { ALONE.into() } else { self.of(p, id) }
    }
}
/// The name of a function that is looked at by itself.
pub const ALONE: &str = "this";

/// What stays in registers between two functions, one entry for each word.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Word {
    Int(IntTy),
    Bool,
    Address,
    Length,
}
impl Word {
    pub fn llvm(self) -> String {
        match self {
            Word::Int(t) => format!("i{}", t.bits),
            Word::Bool => "i1".into(),
            Word::Address => "ptr".into(),
            Word::Length => "i64".into(),
        }
    }
}

/// The words that hold a value of this type. Bulky ones are passed by their address.
pub fn words(ty: &Ty) -> Vec<Word> {
    match ty {
        Ty::Int(t) => vec![Word::Int(*t)],
        Ty::Bool => vec![Word::Bool],
        Ty::Unit => vec![],
        Ty::Ref(_, t) if matches!(**t, Ty::Slice(_)) => vec![Word::Address, Word::Length],
        Ty::Ref(..) | Ty::Adt(_) | Ty::Array(..) => vec![Word::Address],
        Ty::Slice(_) => panic!("a slice by itself"),
    }
}

/// What a function takes, and gives back in registers. A bulky result goes to memory of
/// the caller, whose address comes first.
pub fn signature(f: &Function) -> (Vec<Word>, Vec<Word>) {
    let result = &f.locals[RESULT].ty;
    let mut takes: Vec<Word> = f.param_locals().flat_map(|l| words(&f.locals[l].ty)).collect();
    if is_bulky(result) {
        takes.insert(0, Word::Address);
        return (takes, vec![]);
    }
    (takes, words(result))
}

/// The LLVM type of a result in registers.
pub fn result_type(gives: &[Word]) -> String {
    match gives {
        [] => "void".into(),
        [w] => w.llvm(),
        _ => "{ ptr, i64 }".into(),
    }
}

/// `declare` lines for functions, and what else both translations may call.
pub fn declarations(p: &Program, names: Names, which: impl Iterator<Item = usize>) -> String {
    let mut out = String::from(
        "@stdout = external global ptr\ndeclare i64 @fwrite(ptr, i64, i64, ptr)\ndeclare void @abort() noreturn\n\
         declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\ndeclare void @llvm.memset.p0.i64(ptr, i8, i64, i1)\n",
    );
    for name in ["sadd", "uadd", "ssub", "usub", "smul", "umul"] {
        for bits in [8, 16, 32, 64] {
            let _ = writeln!(out, "declare {{ i{bits}, i1 }} @llvm.{name}.with.overflow.i{bits}(i{bits}, i{bits})");
        }
    }
    for id in which {
        let (takes, gives) = signature(&p.functions[id]);
        let takes: Vec<String> = takes.iter().map(|w| w.llvm()).collect();
        let _ = writeln!(out, "declare {} @{}({})", result_type(&gives), names.of(p, id), takes.join(", "));
    }
    out
}

/// The first line of a definition. Parameters are `%a0`, `%a1` and so on.
pub fn header(p: &Program, id: usize, names: Names) -> String {
    let (takes, gives) = signature(&p.functions[id]);
    let takes: Vec<String> = takes.iter().enumerate().map(|(i, w)| format!("{} %a{i}", w.llvm())).collect();
    format!("{} @{}({})", result_type(&gives), names.definition(p, id), takes.join(", "))
}

/// A constant with these bytes.
pub fn constant(name: &str, bytes: &[u8]) -> String {
    let text: String = bytes.iter().map(|b| format!("\\{b:02X}")).collect();
    format!("@{name} = private constant [{} x i8] c\"{text}\"\n", bytes.len())
}

pub fn print(w: &mut Writer, address: Value, length: Value) {
    let to = code!(w, "load ptr, ptr @stdout");
    code!(w, "call i64 @fwrite(ptr ", address, ", i64 1, i64 ", length, ", ptr ", to, ")");
}
pub fn panic(w: &mut Writer) {
    effect!(w, "call void @abort() noreturn");
    w.unreachable();
}
/// Copies between two places that are the same or do not touch.
pub fn copy(w: &mut Writer, to: &Value, from: &Value, size: &Value) {
    effect!(w, "call void @llvm.memcpy.p0.p0.i64(ptr ", to, ", ptr ", from, ", i64 ", size, ", i1 false)");
}
pub fn fill(w: &mut Writer, to: &Value, byte: &Value, size: &Value) {
    effect!(w, "call void @llvm.memset.p0.i64(ptr ", to, ", i8 ", byte, ", i64 ", size, ", i1 false)");
}

/// The whole program.
pub fn program(p: &Program, names: Names) -> String {
    let mut out = declarations(p, names, std::iter::empty());
    for id in 0..p.functions.len() {
        let (text, constants) = function(p, id, names);
        for (k, bytes) in constants.iter().enumerate() {
            out += &constant(&format!("bytes.{id}.{k}"), bytes);
        }
        out += &text;
    }
    out
}

/// One function, and the constants it uses.
pub fn function(p: &Program, id: usize, names: Names) -> (String, Vec<Vec<u8>>) {
    let f = &p.functions[id];
    let mut w = Writer::new(header(p, id, names));
    let mut next = 0;
    let mut param = || {
        next += 1;
        Value::Const(format!("%a{}", next - 1))
    };
    let out = is_bulky(&f.locals[RESULT].ty).then(&mut param);
    let mut stores = vec![];
    let mut spots = vec![];
    for (l, (home, d)) in homes(p, f).into_iter().zip(&f.locals).enumerate() {
        let given = f.param_locals().contains(&l);
        spots.push(match home {
            Home::Nothing => Spot::Nothing,
            Home::Word => {
                let x = w.var(&words(&d.ty)[0].llvm());
                if given {
                    w.set(x, param());
                }
                Spot::Word(x)
            }
            Home::Pair => {
                let (x, n) = (w.var("ptr"), w.var("i64"));
                if given {
                    w.set(x, param());
                    w.set(n, param());
                }
                Spot::Pair(x, n)
            }
            Home::Memory(_) if given && is_bulky(&d.ty) => Spot::Memory(param()),
            Home::Memory(size) => {
                let m = w.alloca(size);
                if given {
                    stores.push((m.clone(), &d.ty, param()));
                }
                Spot::Memory(m)
            }
        });
    }
    let mut x = Translator { p, f, w, spots, constants: vec![], names, id, out };
    for (m, ty, v) in stores {
        x.store(&m, ty, Got::Word(v));
    }
    let blocks: Vec<usize> = f.blocks.iter().map(|_| x.w.block()).collect();
    x.w.goto(blocks[0]);
    for (b, block) in f.blocks.iter().enumerate() {
        x.w.cur = blocks[b];
        for (_, s) in &block.stmts {
            x.stmt(s);
        }
        x.end(&block.end.1, &blocks);
    }
    (x.w.write(), x.constants)
}

/// Where a local is.
#[derive(Clone, Debug)]
enum Spot {
    Nothing,
    Word(usize),
    Pair(usize, usize),
    Memory(Value),
}

/// The value of an operand.
#[derive(Clone, Debug)]
enum Got {
    Nothing,
    Word(Value),
    Pair(Value, Value),
    /// A bulky value at this address.
    At(Value),
}

/// A place in memory. Slices have a length.
struct At {
    address: Value,
    length: Option<Value>,
    ty: Ty,
}

struct Translator<'a> {
    p: &'a Program,
    f: &'a Function,
    w: Writer,
    spots: Vec<Spot>,
    constants: Vec<Vec<u8>>,
    names: Names,
    id: usize,
    /// Where a bulky result goes.
    out: Option<Value>,
}

fn number(n: u64) -> Value {
    Value::from(i128::from(n))
}

impl Translator<'_> {
    fn local(&self, l: Local) -> Got {
        match &self.spots[l] {
            Spot::Nothing => Got::Nothing,
            Spot::Word(x) => Got::Word(Value::Var(*x)),
            Spot::Pair(x, n) => Got::Pair(Value::Var(*x), Value::Var(*n)),
            Spot::Memory(m) => Got::At(m.clone()),
        }
    }

    fn offset(&mut self, address: Value, by: Value) -> Value {
        if by == number(0) {
            return address;
        }
        // Checked programs stay in bounds. Other compilers say so too, and some proofs
        // that two languages agree need it. The machine code is right without it.
        let promise = if self.names == Names::Source { "inbounds nuw " } else { "" };
        code!(self.w, format!("getelementptr {promise}i8, ptr "), address, ", i64 ", by)
    }

    /// The address of a place that is in memory.
    fn at(&mut self, place: &Place) -> At {
        let ty = self.f.locals[place.local].ty.clone();
        let mut steps = place.proj.as_slice();
        let mut at = match (steps.first(), self.local(place.local)) {
            (Some(Proj::Deref), got) => {
                steps = &steps[1..];
                let ty = self.p.project(&ty, &Proj::Deref);
                match got {
                    Got::Word(address) => At { address, length: None, ty },
                    Got::Pair(address, n) => At { address, length: Some(n), ty },
                    _ => unreachable!("a reference is in registers"),
                }
            }
            (_, Got::At(address)) => At { address, length: None, ty },
            _ => unreachable!("this local is not in memory"),
        };
        for step in steps {
            let ty = self.p.project(&at.ty, step);
            let by = match step {
                Proj::Field(v, i) => number(self.p.offset(&at.ty, *v, *i)),
                Proj::Index(i) => {
                    let Got::Word(i) = self.local(*i) else { unreachable!("an index is in a register") };
                    self.scaled(i, &ty)
                }
                Proj::Deref => unreachable!("references are not inside of anything"),
            };
            at = At { address: self.offset(at.address, by), length: None, ty };
        }
        at
    }
    /// The size of this many values.
    fn scaled(&mut self, n: Value, ty: &Ty) -> Value {
        let size = self.p.layout(ty).0;
        code!(self.w, "mul i64 ", n, ", ", number(size))
    }

    fn load(&mut self, address: Value, ty: &Ty) -> Got {
        match ty {
            Ty::Unit => Got::Nothing,
            Ty::Int(t) => Got::Word(code!(self.w, format!("load i{}, ptr ", t.bits), address, ", align 1")),
            Ty::Bool => {
                let byte = code!(self.w, "load i8, ptr ", address, ", align 1");
                Got::Word(code!(self.w, "trunc i8 ", byte, " to i1"))
            }
            _ => Got::At(address),
        }
    }
    fn store(&mut self, address: &Value, ty: &Ty, v: Got) {
        match (ty, v) {
            (_, Got::Nothing) => {}
            (Ty::Int(t), Got::Word(v)) => effect!(self.w, format!("store i{} ", t.bits), v, ", ptr ", address, ", align 1"),
            (Ty::Bool, Got::Word(v)) => {
                let byte = code!(self.w, "zext i1 ", v, " to i8");
                effect!(self.w, "store i8 ", byte, ", ptr ", address, ", align 1");
            }
            (_, Got::At(from)) => {
                let size = self.p.layout(ty).0;
                if size > 0 {
                    copy(&mut self.w, address, &from, &number(size));
                }
            }
            _ => unreachable!("references are not in memory"),
        }
    }

    fn operand(&mut self, o: &Operand) -> Got {
        match o {
            Operand::Copy(place) => self.read(place),
            Operand::Move(l) => self.read(&(*l).into()),
            Operand::Int(n, _) => Got::Word(Value::from(*n)),
            Operand::Bool(b) => Got::Word(Value::Const(b.to_string())),
            Operand::Unit => Got::Nothing,
        }
    }
    fn read(&mut self, place: &Place) -> Got {
        match self.local(place.local) {
            Got::At(_) => {}
            // Copying a reference out of another is refused earlier, so `*r` is a value.
            got if place.proj.is_empty() => return got,
            _ => {}
        }
        let at = self.at(place);
        self.load(at.address, &at.ty)
    }
    fn word(&mut self, o: &Operand) -> Value {
        match self.operand(o) {
            Got::Word(v) => v,
            _ => unreachable!("not a single word: {o:?}"),
        }
    }

    fn assign(&mut self, place: &Place, v: Got) {
        match (&self.spots[place.local], place.proj.is_empty()) {
            (Spot::Word(x), true) => {
                let Got::Word(v) = v else { unreachable!() };
                self.w.set(*x, v);
            }
            (Spot::Pair(x, n), true) => {
                let Got::Pair(a, b) = v else { unreachable!() };
                self.w.set(*x, a);
                self.w.set(*n, b);
            }
            (Spot::Nothing, true) => {}
            _ => {
                let at = self.at(place);
                self.store(&at.address, &at.ty, v);
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Assign(place, r) => {
                let v = self.rvalue(place, r);
                if let Some(v) = v {
                    self.assign(place, v);
                }
            }
            Stmt::Unpack(from, variant, to) => {
                for (i, l) in to {
                    let v = self.read(&Place::from(*from).then(Proj::Field(*variant, *i)));
                    self.assign(&(*l).into(), v);
                }
            }
            Stmt::Dead(_) | Stmt::Proof(..) => {}
        }
    }
}
