//! The few x86-64 instructions this compiler uses, each with exactly one encoding.
//! The encoding is trusted, and tested against another disassembler.

#[cfg(test)]
mod tests;
pub mod float;
mod show;

use crate::float::FloatOp;
use crate::llvm::signature;
use crate::mir::Function;
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Reg(pub u8);

pub const RAX: Reg = Reg(0);
pub const RCX: Reg = Reg(1);
pub const RDX: Reg = Reg(2);
pub const RSP: Reg = Reg(4);
pub const RBP: Reg = Reg(5);
pub const RSI: Reg = Reg(6);
pub const RDI: Reg = Reg(7);

/// Where the words of a call go, in this order.
pub const ARGUMENTS: [Reg; 12] = [RDI, RSI, RDX, RCX, Reg(8), Reg(9), Reg(10), Reg(11), Reg(3), Reg(12), Reg(13), Reg(14)];
pub const RESULTS: [Reg; 2] = [RAX, RDX];
/// Functions leave these as they were, unless a parameter arrives there.
pub const PRESERVED: [Reg; 5] = [Reg(3), Reg(12), Reg(13), Reg(14), Reg(15)];
pub fn preserved(f: &Function) -> impl Iterator<Item = Reg> + use<> {
    let takes = signature(f).0.len();
    PRESERVED.into_iter().filter(move |r| !ARGUMENTS.iter().take(takes).any(|a| a == r))
}

/// Memory at a register plus a number, and maybe plus 1, 2, 4 or 8 times another
/// register.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Mem {
    pub base: Reg,
    pub index: Option<(Reg, u8)>,
    pub plus: i32,
}
impl Mem {
    pub const fn at(base: Reg, plus: i32) -> Mem {
        Mem { base, index: None, plus }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alu {
    Add,
    Or,
    And,
    Sub,
    Xor,
    /// Subtracts, but only sets the flags.
    Compare,
}
const ALU: [(Alu, u8, &str); 6] =
    [(Alu::Add, 0, "add"), (Alu::Or, 1, "or"), (Alu::And, 4, "and"), (Alu::Sub, 5, "sub"), (Alu::Xor, 6, "xor"), (Alu::Compare, 7, "cmp")];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shift {
    Left,
    Right,
    /// Keeps the sign.
    SignedRight,
}
const SHIFTS: [(Shift, u8, &str); 3] = [(Shift::Left, 4, "shl"), (Shift::Right, 5, "shr"), (Shift::SignedRight, 7, "sar")];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    Overflow,
    NoOverflow,
    /// Unsigned less, which is also a carry.
    Below,
    AboveEqual,
    Equal,
    NotEqual,
    BelowEqual,
    Above,
    Less,
    GreaterEqual,
    LessEqual,
    Greater,
}
impl Cond {
    /// Holds just when the other one does not.
    pub fn opposite(self) -> Cond {
        CONDS[CONDS.iter().position(|c| c.0 == self).unwrap() ^ 1].0
    }
}
const CONDS: [(Cond, u8, &str); 12] = [
    (Cond::Overflow, 0, "o"),
    (Cond::NoOverflow, 1, "no"),
    (Cond::Below, 2, "b"),
    (Cond::AboveEqual, 3, "ae"),
    (Cond::Equal, 4, "e"),
    (Cond::NotEqual, 5, "ne"),
    (Cond::BelowEqual, 6, "be"),
    (Cond::Above, 7, "a"),
    (Cond::Less, 12, "l"),
    (Cond::GreaterEqual, 13, "ge"),
    (Cond::LessEqual, 14, "le"),
    (Cond::Greater, 15, "g"),
];
impl Cond {
    fn code(self) -> u8 {
        CONDS.iter().find(|c| c.0 == self).unwrap().1
    }
}

/// Registers are 64 bits wide where nothing else is said. Sizes are in bytes. Jumps
/// count from the end of the instruction.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Inst {
    Move(Reg, Reg),
    Set(Reg, u64),
    /// Fills the rest of the register with zeros or with the sign.
    Load { to: Reg, from: Mem, size: u8, signed: bool },
    Store { to: Mem, from: Reg, size: u8 },
    Address(Reg, Mem),
    /// Swaps eight bytes with memory, at once for all threads.
    Swap(Mem, Reg),
    /// Calls the function at this address.
    CallAt(Reg),
    /// The address of something in the file.
    Here(Reg, i32),
    /// The last part of this and the next ones tells whether they are about 64 bits.
    /// If not, they use the lowest 32, and clear the rest of the result.
    Binary(Alu, Reg, Reg, bool),
    With(Alu, Reg, i32, bool),
    /// Sets the overflow flag if the signed result does not fit.
    Multiply(Reg, Reg, bool),
    /// Puts the product of a register and a number into the first one.
    MultiplyBy(Reg, Reg, i32, bool),
    /// Of `rax`, unsigned, to `rdx:rax`. Sets the overflow flag if `rdx` is not zero.
    MultiplyWide(Reg),
    /// Keeps the lowest bytes, like `Load`.
    Extend { to: Reg, from: Reg, size: u8, signed: bool },
    /// By `cl`, of which only the lowest six bits count.
    Shift(Shift, Reg),
    /// All 64 bits by a fixed number, from 1 to 63.
    ShiftBy(Shift, Reg, u8),
    /// Fills `rdx` (or `edx`) with the sign of `rax`.
    Sign { wide: bool },
    /// `rdx:rax` (or `edx:eax`) by a register, to `rax`, with the remainder in `rdx`.
    Divide { by: Reg, signed: bool, wide: bool },
    /// Sets the lowest byte to 0 or 1.
    Flag(Cond, Reg),
    Jump(i32),
    Branch(Cond, i32),
    Call(i32),
    Return,
    Push(Reg),
    Pop(Reg),
    /// `rcx` bytes from `rsi` to `rdi`, one after the other.
    CopyBytes,
    /// `rcx` times the lowest bytes of `rax` to `rdi`, one after the other.
    Fill(u8),
    Syscall,
    Trap,
    /// Several real ones that belong together, see `float`.
    Float(FloatOp, bool),
}

/// REX prefix for registers in the `reg` and `rm` positions, if one is needed.
fn rex(wide: bool, reg: Reg, rm: Reg, bytes: &[Reg]) -> Option<u8> {
    let r = 0x40 | u8::from(wide) << 3 | (reg.0 >> 3) << 2 | rm.0 >> 3;
    // Without a prefix, 4 to 7 would be the second bytes of the first registers.
    (r != 0x40 || bytes.iter().any(|b| b.0 >= 4)).then_some(r)
}

/// An instruction on two registers. `bytes` are those of which only a byte is used.
fn direct(wide: bool, code: &[u8], reg: Reg, rm: Reg, bytes: &[Reg]) -> Vec<u8> {
    let mut out: Vec<u8> = rex(wide, reg, rm, bytes).into_iter().collect();
    out.extend(code);
    out.push(0xc0 | (reg.0 & 7) << 3 | rm.0 & 7);
    out
}

/// An instruction on a register and memory.
fn memory(wide: bool, code: &[u8], reg: Reg, m: Mem, bytes: &[Reg]) -> Vec<u8> {
    let mut out: Vec<u8> = rex(wide, reg, m.base, bytes).into_iter().collect();
    if let Some((i, _)) = m.index && i.0 >= 8 {
        // The bit for the index is in the prefix.
        if rex(wide, reg, m.base, bytes).is_some() {
            out[0] |= 2;
        } else {
            out.insert(0, 0x42);
        }
    }
    out.extend(code);
    // The shortest form for the number. Without one, `rbp` would mean something else.
    let short = i8::try_from(m.plus);
    let size = if m.plus == 0 && m.base.0 & 7 != 5 { 0 } else if short.is_ok() { 1 } else { 2 };
    let sib = m.index.is_some() || m.base.0 & 7 == 4;
    out.push(size << 6 | (reg.0 & 7) << 3 | if sib { 4 } else { m.base.0 & 7 });
    if sib {
        let (i, scale) = m.index.unwrap_or((RSP, 1));
        out.push((scale.trailing_zeros() as u8) << 6 | (i.0 & 7) << 3 | m.base.0 & 7);
    }
    match (size, short) {
        (0, _) => {}
        (1, Ok(n)) => out.push(n as u8),
        _ => out.extend(m.plus.to_le_bytes()),
    }
    out
}

fn long(code: &[u8], n: i32) -> Vec<u8> {
    [code, &n.to_le_bytes()].concat()
}

impl Inst {
    pub fn encode(&self) -> Vec<u8> {
        match *self {
            Inst::Move(to, from) => direct(true, &[0x89], from, to, &[]),
            Inst::Set(to, n) => match u32::try_from(n) {
                Ok(n) => [rex(false, Reg(0), to, &[]).into_iter().collect(), vec![0xb8 | to.0 & 7], n.to_le_bytes().to_vec()].concat(),
                Err(_) => [vec![0x48 | to.0 >> 3, 0xb8 | to.0 & 7], n.to_le_bytes().to_vec()].concat(),
            },
            Inst::Load { to, from, size, signed } => {
                let (wide, code) = extending(size, signed);
                memory(wide, code, to, from, &[])
            }
            Inst::Extend { to, from, size, signed } => {
                let (wide, code) = extending(size, signed);
                direct(wide, code, to, from, if size == 1 { std::slice::from_ref(&from) } else { &[] })
            }
            Inst::Store { to, from, size } => match size {
                1 => memory(false, &[0x88], from, to, &[from]),
                2 => [vec![0x66], memory(false, &[0x89], from, to, &[])].concat(),
                _ => memory(size == 8, &[0x89], from, to, &[]),
            },
            Inst::Address(to, m) => memory(true, &[0x8d], to, m, &[]),
            Inst::Here(to, n) => long(&[0x48 | (to.0 >> 3) << 2, 0x8d, (to.0 & 7) << 3 | 5], n),
            Inst::Binary(op, to, from, wide) => direct(wide, &[number(op) << 3 | 1], from, to, &[]),
            Inst::With(op, to, n, wide) => with_number(wide, 0x81, Reg(number(op)), to, n),
            Inst::Multiply(to, from, wide) => direct(wide, &[0x0f, 0xaf], to, from, &[]),
            Inst::MultiplyBy(to, from, n, wide) => with_number(wide, 0x69, to, from, n),
            Inst::MultiplyWide(by) => direct(true, &[0xf7], Reg(4), by, &[]),
            Inst::Shift(how, to) => direct(true, &[0xd3], Reg(SHIFTS.iter().find(|s| s.0 == how).unwrap().1), to, &[]),
            Inst::ShiftBy(how, to, n) => [direct(true, &[0xc1], Reg(SHIFTS.iter().find(|s| s.0 == how).unwrap().1), to, &[]), vec![n]].concat(),
            Inst::Sign { wide } => if wide { vec![0x48, 0x99] } else { vec![0x99] },
            Inst::Divide { by, signed, wide } => direct(wide, &[0xf7], Reg(6 + u8::from(signed)), by, &[]),
            Inst::Flag(c, to) => direct(false, &[0x0f, 0x90 | c.code()], Reg(0), to, &[to]),
            Inst::Jump(n) => long(&[0xe9], n),
            Inst::Branch(c, n) => long(&[0x0f, 0x80 | c.code()], n),
            Inst::Call(n) => long(&[0xe8], n),
            Inst::Return => vec![0xc3],
            Inst::Swap(m, r) => memory(true, &[0x87], r, m, &[]),
            Inst::CallAt(r) => [rex(false, Reg(0), r, &[]).into_iter().collect(), vec![0xff, 0xd0 | r.0 & 7]].concat(),
            Inst::Push(r) => [rex(false, Reg(0), r, &[]).into_iter().collect(), vec![0x50 | r.0 & 7]].concat(),
            Inst::Pop(r) => [rex(false, Reg(0), r, &[]).into_iter().collect(), vec![0x58 | r.0 & 7]].concat(),
            Inst::CopyBytes => vec![0xf3, 0xa4],
            Inst::Fill(size) => match size {
                1 => vec![0xf3, 0xaa],
                2 => vec![0x66, 0xf3, 0xab],
                4 => vec![0xf3, 0xab],
                _ => vec![0xf3, 0x48, 0xab],
            },
            Inst::Syscall => vec![0x0f, 0x05],
            Inst::Trap => vec![0x0f, 0x0b],
            Inst::Float(op, wide) => float::encode(op, wide).expect("an operation with something to do"),
        }
    }

    /// The instruction that these bytes begin with, and its length. `None` unless they
    /// are just what `encode` gives, so this cannot misread anything.
    pub fn decode(bytes: &[u8]) -> Option<(Inst, usize)> {
        let i = read_float(bytes).or_else(|| read(bytes))?;
        let own = i.encode();
        bytes.starts_with(&own).then_some((i, own.len()))
    }
}

/// An instruction with a number at the end, which takes one byte if it can.
fn with_number(wide: bool, code: u8, reg: Reg, rm: Reg, n: i32) -> Vec<u8> {
    match i8::try_from(n) {
        Ok(n) => [direct(wide, &[code | 2], reg, rm, &[]), vec![n as u8]].concat(),
        Err(_) => [direct(wide, &[code], reg, rm, &[]), n.to_le_bytes().to_vec()].concat(),
    }
}

fn number(op: Alu) -> u8 {
    ALU.iter().find(|a| a.0 == op).unwrap().1
}

/// Instructions that load a register from something smaller. Writing half a register
/// clears the other half.
fn extending(size: u8, signed: bool) -> (bool, &'static [u8]) {
    match (size, signed) {
        (1, false) => (false, &[0x0f, 0xb6]),
        (2, false) => (false, &[0x0f, 0xb7]),
        (4, false) => (false, &[0x8b]),
        (1, true) => (true, &[0x0f, 0xbe]),
        (2, true) => (true, &[0x0f, 0xbf]),
        (4, true) => (true, &[0x63]),
        _ => (true, &[0x8b]),
    }
}

/// None of these begins like another one, or like an instruction that is used alone.
fn read_float(bytes: &[u8]) -> Option<Inst> {
    let all = crate::float::ALL.into_iter().flat_map(|op| [(op, false), (op, true)]);
    let mut fitting = all.filter(|(op, wide)| float::encode(*op, *wide).is_some_and(|own| bytes.starts_with(&own)));
    fitting.next().map(|(op, wide)| Inst::Float(op, wide))
}

/// A guess at the instruction, which `decode` checks.
fn read(bytes: &[u8]) -> Option<Inst> {
    let half = bytes.first() == Some(&0x66);
    let at = usize::from(half);
    let prefix = bytes.get(at).copied().filter(|b| b & 0xf0 == 0x40);
    let b = &bytes[at + usize::from(prefix.is_some())..];
    let prefix = prefix.unwrap_or(0);
    let wide = prefix & 8 != 0;
    let long = |at: usize| Some(i32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?));
    // The two operands, where the second is a register or memory.
    let operands = |at: usize| {
        let m = *b.get(at)?;
        let (reg, rm) = (Reg(m >> 3 & 7 | (prefix & 4) << 1), Reg(m & 7 | (prefix & 1) << 3));
        if m >> 6 == 3 {
            return Some((m, reg, rm, None));
        }
        let (mut base, mut index, mut next) = (rm, None, at + 1);
        if m & 7 == 4 {
            let s = *b.get(next)?;
            next += 1;
            base = Reg(s & 7 | (prefix & 1) << 3);
            let i = Reg(s >> 3 & 7 | (prefix & 2) << 2);
            index = (i != RSP).then_some((i, 1 << (s >> 6)));
        }
        let plus = match m >> 6 {
            0 => 0,
            1 => i32::from(*b.get(next)? as i8),
            _ => long(next)?,
        };
        Some((m, reg, rm, Some(Mem { base, index, plus })))
    };
    // A number of one or four bytes, after two operands that are registers.
    let small = |code: u8, at: usize| if code & 2 != 0 { Some(i32::from(*b.get(at)? as i8)) } else { long(at) };
    let own = |low: u8| Reg(low & 7 | (prefix & 1) << 3);
    let extend = |at: usize, size: u8, signed: bool| {
        let (_, to, from, m) = operands(at)?;
        Some(match m {
            Some(from) => Inst::Load { to, from, size, signed },
            None => Inst::Extend { to, from, size, signed },
        })
    };
    let first = *b.first()?;
    Some(match first {
        0x0f => {
            let second = *b.get(1)?;
            let cond = CONDS.iter().find(|c| c.1 == second & 15).map(|c| c.0);
            match second {
                0x05 => Inst::Syscall,
                0x0b => Inst::Trap,
                0x80..=0x8f => Inst::Branch(cond?, long(2)?),
                0x90..=0x9f => Inst::Flag(cond?, operands(2)?.2),
                0xaf => {
                    let (_, to, from, _) = operands(2)?;
                    Inst::Multiply(to, from, wide)
                }
                0xb6 | 0xb7 | 0xbe | 0xbf => extend(2, 1 + (second & 1), second >= 0xbe)?,
                _ => return None,
            }
        }
        0x63 => extend(1, 4, true)?,
        0x8b => extend(1, if wide { 8 } else { 4 }, false)?,
        0x88 | 0x89 => match operands(1)? {
            (_, from, _, Some(to)) => Inst::Store { to, from, size: if first == 0x88 { 1 } else if half { 2 } else if wide { 8 } else { 4 } },
            (_, from, to, None) => Inst::Move(to, from),
        },
        // Without a register, this counts from the next instruction.
        0x8d if b.get(1)? & 0xc7 == 5 => Inst::Here(operands(1)?.1, long(2)?),
        0x8d => match operands(1)? {
            (_, to, _, Some(m)) => Inst::Address(to, m),
            _ => return None,
        },
        0xb8..=0xbf if wide => Inst::Set(own(first), u64::from_le_bytes(b.get(1..9)?.try_into().ok()?)),
        0xb8..=0xbf => Inst::Set(own(first), u64::from(long(1)? as u32)),
        0x81 | 0x83 => {
            let (m, _, to, _) = operands(1)?;
            Inst::With(ALU.iter().find(|a| a.1 == m >> 3 & 7)?.0, to, small(first, 2)?, wide)
        }
        0x69 | 0x6b => {
            let (_, to, from, _) = operands(1)?;
            Inst::MultiplyBy(to, from, small(first, 2)?, wide)
        }
        0xc1 => {
            let (m, _, to, _) = operands(1)?;
            Inst::ShiftBy(SHIFTS.iter().find(|s| s.1 == m >> 3 & 7)?.0, to, *b.get(2)?)
        }
        0xf7 => {
            let (m, _, by, _) = operands(1)?;
            match m >> 3 & 7 {
                4 => Inst::MultiplyWide(by),
                n @ (6 | 7) => Inst::Divide { by, signed: n == 7, wide },
                _ => return None,
            }
        }
        0xd3 => {
            let (m, _, to, _) = operands(1)?;
            Inst::Shift(SHIFTS.iter().find(|s| s.1 == m >> 3 & 7)?.0, to)
        }
        0x87 => match operands(1)? {
            (_, r, _, Some(m)) => Inst::Swap(m, r),
            _ => return None,
        },
        0xff => Inst::CallAt(operands(1)?.2),
        0x99 => Inst::Sign { wide },
        0xe9 => Inst::Jump(long(1)?),
        0xe8 => Inst::Call(long(1)?),
        0xc3 => Inst::Return,
        0x50..=0x57 => Inst::Push(own(first)),
        0x58..=0x5f => Inst::Pop(own(first)),
        0xf3 => match (*b.get(1)?, half) {
            (0xa4, _) => Inst::CopyBytes,
            (0xaa, _) => Inst::Fill(1),
            (0x48, _) => Inst::Fill(8),
            (_, true) => Inst::Fill(2),
            _ => Inst::Fill(4),
        },
        _ if first < 0x40 && first & 7 == 1 => {
            let (_, from, to, _) = operands(1)?;
            Inst::Binary(ALU.iter().find(|a| a.1 == first >> 3)?.0, to, from, wide)
        }
        _ => return None,
    })
}
