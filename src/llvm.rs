//! MIR as LLVM IR. The machine code is checked against this translation, so it is
//! trusted, and as direct as possible: each statement on its own, and no `undef` and no
//! `nsw`. Where MIR faults, this does something arbitrary instead.

#[cfg(test)]
mod tests;
mod value;

use crate::float::{self, FloatOp, word};
use crate::layout::{COUNT, Home, builds_in_place, homes, is_bulky, symbol};
use crate::mir::{End, Function, IntTy, Local, Operand, Place, Program, Proj, RESULT, Rvalue, Stmt, Ty};
use crate::pieces::{self, Pieces, What};
use crate::ssa::{Value, Writer};
use crate::syntax::{BinOp, UnOp};
use crate::{code, effect};
use std::collections::BTreeSet;
use std::fmt::Write;

/// How functions are called in the output.
#[derive(Clone, Copy, PartialEq)]
pub enum Names {
    /// Like in the source where that is possible, to compare with other languages.
    Source,
    /// With a number, so that no name means anything to LLVM or to the verifier.
    Numbered,
}
impl Names {
    pub fn of(self, p: &Program, id: usize) -> String {
        match self {
            Names::Source => symbol(p, id),
            _ => format!("f{id}.{}", symbol(p, id)),
        }
    }
}
/// The name of a piece that is looked at by itself.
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
        Ty::Float(wide) => vec![Word::Int(word(*wide))],
        Ty::Unit => vec![],
        Ty::Ref(_, t) if matches!(**t, Ty::Slice(_)) => vec![Word::Address, Word::Length],
        Ty::Ref(..) | Ty::Box(_) | Ty::Thread(_) | Ty::Adt(_) | Ty::Array(..) | Ty::Vec(_) => vec![Word::Address],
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
        "@stdout = external global ptr\ndeclare i64 @fwrite(ptr, i64, i64, ptr)\ndeclare void @abort() noreturn\ndeclare i64 @read(i32, ptr, i64)\n\
         declare ptr @heap.new(i64)\ndeclare void @heap.free(ptr, i64)\ndeclare void @heap.grow(ptr, i64)\n\
         declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\ndeclare void @llvm.memset.p0.i64(ptr, i8, i64, i1)\n",
    );
    for name in ["sadd", "uadd", "ssub", "usub", "smul", "umul"] {
        for bits in [8, 16, 32, 64] {
            let _ = writeln!(out, "declare {{ i{bits}, i1 }} @llvm.{name}.with.overflow.i{bits}(i{bits}, i{bits})");
        }
    }
    for (f, bits) in [("float", 32), ("double", 64)] {
        let _ = writeln!(out, "declare {f} @llvm.sqrt.f{bits}({f})");
    }
    out += "declare i64 @llvm.fptosi.sat.i64.f64(double)\ndeclare i64 @llvm.fptoui.sat.i64.f64(double)\n";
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
    format!("{} @{}({})", result_type(&gives), names.of(p, id), takes.join(", "))
}

/// A constant with these bytes.
pub fn constant(name: &str, bytes: &[u8]) -> String {
    let text: String = bytes.iter().map(|b| format!("\\{b:02X}")).collect();
    format!("@{name} = private constant [{} x i8] c\"{text}\"\n", bytes.len())
}

/// What an operation on floats is called when pieces are compared. LLVM leaves open which
/// NaN comes out, while contracts are about every bit. So there it is only known that the
/// same operands in the same order give the same.
pub fn float_name(op: FloatOp, wide: bool) -> String {
    format!("float.{op:?}.{}", word(wide).bits)
}
/// The type of the operands.
fn float_operand(op: FloatOp, wide: bool) -> &'static str {
    use FloatOp::*;
    match (op, wide) {
        (FromSigned | FromUnsigned, _) | (Convert, false) => "i64",
        (Convert, true) | (_, false) => "i32",
        _ => "i64",
    }
}
/// An operation on floats, which come as words with their bits. So does the result.
pub fn float(w: &mut Writer, op: FloatOp, wide: bool, args: &[Value]) -> Value {
    use FloatOp::*;
    if w.is_piece && !matches!(op, Bits | FromBits) {
        let ty = float_operand(op, wide);
        let call = format!("call {} @{}({ty} ", words(&op.result(wide))[0].llvm(), float_name(op, wide));
        return match args {
            [a, b] => code!(w, call, a, format!(", {ty} "), b, ")"),
            _ => code!(w, call, &args[0], ")"),
        };
    }
    let (int, f) = if wide { ("i64", "double") } else { ("i32", "float") };
    let (other_int, other) = if wide { ("i32", "float") } else { ("i64", "double") };
    let from = |w: &mut Writer, int: &str, f: &str, a: &Value| code!(w, format!("bitcast {int} "), a, format!(" to {f}"));
    let two = |w: &mut Writer, how: &str| {
        let (a, b) = (from(w, int, f, &args[0]), from(w, int, f, &args[1]));
        code!(w, format!("{how} {f} "), a, ", ", b)
    };
    let made = match op {
        Less => return two(w, "fcmp olt"),
        AtMost => return two(w, "fcmp ole"),
        Equal => return two(w, "fcmp oeq"),
        Bits | FromBits => return args[0].clone(),
        ToSigned | ToUnsigned => {
            let a = from(w, int, f, &args[0]);
            return code!(w, format!("call i64 @llvm.fpto{}i.sat.i64.f64(double ", if op == ToSigned { 's' } else { 'u' }), a, ")");
        }
        Add => two(w, "fadd"),
        Sub => two(w, "fsub"),
        Mul => two(w, "fmul"),
        Div => two(w, "fdiv"),
        Sqrt => {
            let a = from(w, int, f, &args[0]);
            code!(w, format!("call {f} @llvm.sqrt.f{}({f} ", word(wide).bits), a, ")")
        }
        Convert => {
            let a = from(w, other_int, other, &args[0]);
            code!(w, format!("{} {other} ", if wide { "fpext" } else { "fptrunc" }), a, format!(" to {f}"))
        }
        FromSigned => code!(w, "sitofp i64 ", &args[0], format!(" to {f}")),
        FromUnsigned => code!(w, "uitofp i64 ", &args[0], format!(" to {f}")),
    };
    code!(w, format!("bitcast {f} "), made, format!(" to {int}"))
}

pub fn print(w: &mut Writer, address: Value, length: Value) {
    let to = code!(w, "load ptr, ptr @stdout");
    code!(w, "call i64 @fwrite(ptr ", address, ", i64 1, i64 ", length, ", ptr ", to, ")");
}
/// Gives how many bytes were read. The runtime ends the process if that fails.
pub fn read(w: &mut Writer, address: Value, length: Value) -> Value {
    code!(w, "call i64 @read(i32 0, ptr ", address, ", i64 ", length, ")")
}
/// Waits for a thread. Starting it was a call, so in whole programs its result is there.
pub fn join(w: &mut Writer, thread: Value) -> Value {
    if w.is_piece { code!(w, "call ptr @thread.join(ptr ", thread, ")") } else { thread }
}
/// What the runtime does with memory. It keeps the size of nothing, so whoever frees
/// something has to know it. Without any memory left, it ends the process.
pub fn new(w: &mut Writer, size: Value) -> Value {
    code!(w, "call ptr @heap.new(i64 ", size, ")")
}
pub fn free(w: &mut Writer, address: Value, size: Value) {
    effect!(w, "call void @heap.free(ptr ", address, ", i64 ", size, ")");
}
/// Makes sure that there is room for one more element of this size in a `Vec`.
pub fn grow(w: &mut Writer, vec: Value, size: Value) {
    effect!(w, "call void @heap.grow(ptr ", vec, ", i64 ", size, ")");
}
/// The same with what other systems have, for whole programs in LLVM.
const HEAP: &str = include_str!("llvm/heap.ll");

pub fn panic(w: &mut Writer) {
    effect!(w, "call void @abort() noreturn");
    w.unreachable();
}
/// From this size on, copies and fills are only known by name.
const LARGE: u64 = 256;
/// Changes finished copies and fills of this size to calls by name.
pub fn name_large(text: String) -> String {
    let (name, rest) = if let Some(rest) = text.strip_prefix("call void @llvm.memcpy.p0.p0.i64(") {
        (LARGE_COPY, rest)
    } else if let Some(rest) = text.strip_prefix("call void @llvm.memset.p0.i64(") {
        (LARGE_FILL, rest)
    } else {
        return text;
    };
    let rest = rest.strip_suffix(", i1 false)").expect("this is how `copy` and `fill` end");
    let size = rest.rsplit(' ').next().and_then(|n| n.parse::<u64>().ok());
    if size.is_some_and(|n| n >= LARGE) { format!("call void @{name}({rest})") } else { text }
}
/// What pieces call for this, and what they may assume: it does the same on both sides.
pub const LARGE_COPY: &str = "large.copy";
pub const LARGE_FILL: &str = "large.fill";
pub fn repeat_name(size: u64) -> String {
    format!("repeat.{size}")
}

/// Copies between two places that are the same or do not touch.
pub fn copy(w: &mut Writer, to: &Value, from: &Value, size: &Value) {
    effect!(w, "call void @llvm.memcpy.p0.p0.i64(ptr ", to, ", ptr ", from, ", i64 ", size, ", i1 false)");
}
pub fn fill(w: &mut Writer, to: &Value, byte: &Value, size: &Value) {
    effect!(w, "call void @llvm.memset.p0.i64(ptr ", to, ", i8 ", byte, ", i64 ", size, ", i1 false)");
}
/// Stores the lowest `size` bytes of a number this many times in a row. Only in pieces.
pub fn repeat(w: &mut Writer, to: &Value, v: &Value, size: u64, count: &Value) {
    effect!(w, format!("call void @{}(ptr ", repeat_name(size)), to, format!(", i{} ", size * 8), v, ", i64 ", count, ")");
}

/// Ends a piece by calling the one at a cut.
pub fn hand_on(w: &mut Writer, cut: usize, takes: &[(What, Word)], values: Vec<Value>, gives: &[Word]) {
    let ty = result_type(gives);
    let mut parts = vec![format!("call {ty} @{}(", pieces::name(cut)).into()];
    for (i, ((_, word), v)) in takes.iter().zip(values).enumerate() {
        parts.push(format!("{}{} ", if i > 0 { ", " } else { "" }, word.llvm()).into());
        parts.push(v.into());
    }
    parts.push(")".into());
    if gives.is_empty() {
        w.effect(parts);
        return w.ret("void", None);
    }
    let v = w.code(parts);
    w.ret(&ty, Some(v));
}
pub fn float_declarations() -> String {
    let all = float::ALL.into_iter().flat_map(|op| [(op, false), (op, true)]);
    let line = |(op, wide): (FloatOp, bool)| {
        let takes = vec![float_operand(op, wide); op.operands()].join(", ");
        format!("declare {} @{}({takes}) nounwind willreturn memory(none)\n", words(&op.result(wide))[0].llvm(), float_name(op, wide))
    };
    all.map(line).collect()
}
/// `declare` lines for everything that pieces may call.
pub fn piece_declarations(p: &Program, f: &Function, pieces: &Pieces) -> String {
    let mut out = declarations(p, Names::Numbered, 0..p.functions.len());
    let _ = writeln!(out, "declare void @{LARGE_COPY}(ptr, ptr, i64)\ndeclare void @{LARGE_FILL}(ptr, i8, i64)");
    for size in [2, 4, 8] {
        let _ = writeln!(out, "declare void @{}(ptr, i{}, i64)", repeat_name(size), size * 8);
    }
    out += &float_declarations();
    out += "declare ptr @thread.join(ptr)\n";
    let gives = result_type(&signature(f).1);
    for cut in &pieces.cuts {
        let takes: Vec<String> = pieces.takes(f, Some(*cut)).iter().map(|t| t.1.llvm()).collect();
        let _ = writeln!(out, "declare {gives} @{}({})", pieces::name(*cut), takes.join(", "));
    }
    out
}
/// The first line of a piece.
pub fn piece_header(f: &Function, takes: &[(What, Word)]) -> String {
    let takes: Vec<String> = takes.iter().enumerate().map(|(i, t)| format!("{} %a{i}", t.1.llvm())).collect();
    format!("{} @{ALONE}({})", result_type(&signature(f).1), takes.join(", "))
}

/// The piece that starts at a cut, or the first one, and the constants it uses.
pub fn piece(p: &Program, id: usize, pieces: &Pieces, start: Option<usize>) -> Result<(String, Vec<Vec<u8>>), String> {
    let f = &p.functions[id];
    let takes = pieces.takes(f, start);
    let mut w = Writer::new(piece_header(f, &takes));
    w.is_piece = true;
    let given = |what: What| takes.iter().position(|t| t.0 == what).map(|i| Value::Const(format!("%a{i}")));
    let mut stores = vec![];
    let mut spots = vec![];
    for (l, (home, d)) in pieces.homes.iter().zip(&f.locals).enumerate() {
        let word = |w: &mut Writer, k: usize, ty: &str| {
            let x = w.var(ty);
            if let Some(v) = given(What::Word(l, k)) {
                w.set(x, v);
            }
            x
        };
        spots.push(match home {
            Home::Nothing => Spot::Nothing,
            Home::Word => Spot::Word(word(&mut w, 0, &words(&d.ty)[0].llvm())),
            Home::Pair => Spot::Pair(word(&mut w, 0, "ptr"), word(&mut w, 1, "i64")),
            Home::Memory(_) => {
                // Without an address there is nothing by this name, so it cannot be used.
                let m = given(What::Memory(l)).unwrap_or(Value::Const(format!("%missing.{l}")));
                if let Some(v) = given(What::Word(l, 0)) {
                    stores.push((m.clone(), &d.ty, v));
                }
                Spot::Memory(m)
            }
        });
    }
    let mut x = Translator { p, f, w, spots, constants: vec![], names: Names::Numbered, id, out: given(What::Result) };
    for (m, ty, v) in stores {
        x.store(&m, ty, Got::Word(v));
    }
    let blocks: Vec<usize> = f.blocks.iter().map(|_| x.w.block()).collect();
    let mut todo = vec![0];
    match start {
        Some(b) => x.block(b, &blocks),
        None => x.w.goto(blocks[0]),
    }
    if let Some(b) = start {
        todo = f.blocks[b].end.1.successors();
    }
    let mut seen = BTreeSet::new();
    while let Some(b) = todo.pop() {
        if !seen.insert(b) {
            continue;
        }
        x.w.cur = blocks[b];
        if pieces.cuts.contains(&b) {
            let next = pieces.takes(f, Some(b));
            let values = next.iter().map(|t| x.carried(t.0)).collect();
            hand_on(&mut x.w, b, &next, values, &signature(f).1);
        } else {
            x.block(b, &blocks);
            todo.extend(f.blocks[b].end.1.successors());
        }
    }
    if x.w.reads_unset() { Err("a variable may be used before it is set".into()) } else { Ok((x.w.write(), x.constants)) }
}

/// The whole program.
pub fn program(p: &Program, names: Names) -> String {
    let mut out = declarations(p, names, std::iter::empty());
    let own = |line: &&str| !line.contains("@heap.");
    out = out.lines().filter(own).fold(String::new(), |out, line| out + line + "\n") + HEAP;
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
    for b in 0..f.blocks.len() {
        x.w.cur = blocks[b];
        x.block(b, &blocks);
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
    /// Writes a block of MIR to the current block.
    fn block(&mut self, b: usize, blocks: &[usize]) {
        let f = self.f;
        for (_, s) in &f.blocks[b].stmts {
            self.stmt(s);
        }
        self.end(&f.blocks[b].end.1, blocks);
    }
    /// What the next piece takes.
    fn carried(&self, what: What) -> Value {
        match what {
            What::Result => self.out.clone().expect("a bulky result has an address"),
            What::Word(l, k) => match (self.local(l), k) {
                (Got::Word(v), 0) | (Got::Pair(v, _), 0) | (Got::Pair(_, v), 1) => v,
                got => unreachable!("word {k} of {got:?}"),
            },
            What::Memory(l) => match self.local(l) {
                Got::At(m) => m,
                got => unreachable!("the address of {got:?}"),
            },
        }
    }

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
            (Some(Proj::Open), Got::Word(address)) => {
                steps = &steps[1..];
                At { address, length: None, ty: self.p.project(&ty, &Proj::Open) }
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
                Proj::Open => {
                    let to = code!(self.w, "load ptr, ptr ", &at.address, ", align 1");
                    let length = matches!(at.ty, Ty::Vec(_)).then(|| self.word_at(&at.address, COUNT));
                    at = At { address: to, length, ty };
                    continue;
                }
                Proj::Deref => unreachable!("this is only the first step"),
            };
            at = At { address: self.offset(at.address, by), length: None, ty };
        }
        at
    }
    /// The number this far behind an address.
    fn word_at(&mut self, address: &Value, by: u64) -> Value {
        let at = self.offset(address.clone(), number(by));
        code!(self.w, "load i64, ptr ", at, ", align 1")
    }
    /// The size of this many values.
    fn scaled(&mut self, n: Value, ty: &Ty) -> Value {
        let size = self.p.layout(ty).0;
        code!(self.w, "mul i64 ", n, ", ", number(size))
    }

    fn load(&mut self, address: Value, ty: &Ty) -> Got {
        match ty {
            Ty::Unit => Got::Nothing,
            Ty::Int(IntTy { bits, .. }) => Got::Word(code!(self.w, format!("load i{bits}, ptr "), address, ", align 1")),
            Ty::Float(wide) => Got::Word(code!(self.w, format!("load i{}, ptr ", word(*wide).bits), address, ", align 1")),
            Ty::Bool => {
                let byte = code!(self.w, "load i8, ptr ", address, ", align 1");
                Got::Word(code!(self.w, "trunc i8 ", byte, " to i1"))
            }
            Ty::Ref(..) | Ty::Box(_) | Ty::Thread(_) => {
                let to = code!(self.w, "load ptr, ptr ", &address, ", align 1");
                if words(ty).len() == 1 {
                    return Got::Word(to);
                }
                let length = self.offset(address, number(8));
                Got::Pair(to, code!(self.w, "load i64, ptr ", length, ", align 1"))
            }
            _ => Got::At(address),
        }
    }
    fn store(&mut self, address: &Value, ty: &Ty, v: Got) {
        match (ty, v) {
            (_, Got::Nothing) => {}
            (Ty::Float(wide), Got::Word(v)) => effect!(self.w, format!("store i{} ", word(*wide).bits), v, ", ptr ", address, ", align 1"),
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
            (_, Got::Word(to)) => effect!(self.w, "store ptr ", to, ", ptr ", address, ", align 1"),
            (_, Got::Pair(to, n)) => {
                effect!(self.w, "store ptr ", to, ", ptr ", address, ", align 1");
                let length = self.offset(address.clone(), number(8));
                effect!(self.w, "store i64 ", n, ", ptr ", length, ", align 1");
            }
        }
    }

    fn operand(&mut self, o: &Operand) -> Got {
        match o {
            Operand::Copy(place) => self.read(place),
            Operand::Move(l) => self.read(&(*l).into()),
            Operand::Int(n, _) => Got::Word(Value::from(*n)),
            Operand::Bool(b) => Got::Word(Value::Const(b.to_string())),
            Operand::Float(b, _) => Got::Word(Value::from(i128::from(*b))),
            Operand::Unit => Got::Nothing,
        }
    }
    fn read(&mut self, place: &Place) -> Got {
        match self.local(place.local) {
            Got::At(_) => {}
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
