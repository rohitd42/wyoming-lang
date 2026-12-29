//! Numbers with a point: IEEE 754 in 32 and 64 bits, rounded to the nearest.
//!
//! Everywhere outside of an operation, a float is a word with its bits. What an operation
//! gives is what x86-64 gives, down to the bits of a NaN. Proofs know nothing about that:
//! to them, an operation is some function of its operands.

use crate::mir::{I64, IntTy, Ty, U32, U64};

/// The type in `Float(op, wide)` has 64 bits if `wide`. It is that of the operands, or for
/// numbers made from integers, bits or the other type of float, that of the result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    /// These three are false for a NaN.
    Less,
    AtMost,
    Equal,
    Sqrt,
    /// From the other type of float.
    Convert,
    /// From an `i64` or a `u64`, rounded once.
    FromSigned,
    FromUnsigned,
    /// Only from 64 bits, to an `i64` or a `u64`. Cuts off what is behind the point, gives
    /// the closest number that fits, and 0 for a NaN.
    ToSigned,
    ToUnsigned,
    /// To an integer with the same bits, and back.
    Bits,
    FromBits,
}
use FloatOp::*;

pub const ALL: [FloatOp; 15] = [Add, Sub, Mul, Div, Less, AtMost, Equal, Sqrt, Convert, FromSigned, FromUnsigned, ToSigned, ToUnsigned, Bits, FromBits];

/// The integer with the same bits.
pub fn word(wide: bool) -> IntTy {
    if wide { U64 } else { U32 }
}
pub fn sign(wide: bool) -> i128 {
    if wide { 1 << 63 } else { 1 << 31 }
}

impl FloatOp {
    pub fn operands(self) -> usize {
        if matches!(self, Add | Sub | Mul | Div | Less | AtMost | Equal) { 2 } else { 1 }
    }
    pub fn result(self, wide: bool) -> Ty {
        match self {
            Less | AtMost | Equal => Ty::Bool,
            ToSigned => Ty::Int(I64),
            ToUnsigned => Ty::Int(U64),
            Bits => Ty::Int(word(wide)),
            _ => Ty::Float(wide),
        }
    }

    /// What it gives for words, with a truth as 0 or 1.
    pub fn run(self, wide: bool, a: u64, b: u64) -> u64 {
        match self {
            Bits | FromBits => a,
            Convert if wide => widen(a as u32),
            Convert => u64::from(narrow(a)),
            FromSigned if wide => (a as i64 as f64).to_bits(),
            FromSigned => u64::from((a as i64 as f32).to_bits()),
            FromUnsigned if wide => (a as f64).to_bits(),
            FromUnsigned => u64::from((a as f32).to_bits()),
            ToSigned => f64::from_bits(a) as i64 as u64,
            ToUnsigned => f64::from_bits(a) as u64,
            _ if wide => self.run_64(a, b),
            _ => u64::from(self.run_32(a as u32, b as u32)),
        }
    }
    fn run_64(self, a: u64, b: u64) -> u64 {
        let (x, y) = (f64::from_bits(a), f64::from_bits(b));
        let out = match self {
            Less => return u64::from(x < y),
            AtMost => return u64::from(x <= y),
            Equal => return u64::from(x == y),
            // The first NaN stays, but is a quiet one from now on.
            _ if x.is_nan() => return a | 1 << 51,
            Sqrt => x.sqrt(),
            _ if y.is_nan() => return b | 1 << 51,
            Add => x + y,
            Sub => x - y,
            Mul => x * y,
            _ => x / y,
        };
        if out.is_nan() { 0xfff8 << 48 } else { out.to_bits() }
    }
    fn run_32(self, a: u32, b: u32) -> u32 {
        let (x, y) = (f32::from_bits(a), f32::from_bits(b));
        let out = match self {
            Less => return u32::from(x < y),
            AtMost => return u32::from(x <= y),
            Equal => return u32::from(x == y),
            _ if x.is_nan() => return a | 1 << 22,
            Sqrt => x.sqrt(),
            _ if y.is_nan() => return b | 1 << 22,
            Add => x + y,
            Sub => x - y,
            Mul => x * y,
            _ => x / y,
        };
        if out.is_nan() { 0xffc0 << 16 } else { out.to_bits() }
    }
}

fn widen(a: u32) -> u64 {
    if f32::from_bits(a).is_nan() {
        return u64::from(a >> 31) << 63 | 0xfff << 51 | u64::from(a & 0x3f_ffff) << 29;
    }
    f64::from(f32::from_bits(a)).to_bits()
}
fn narrow(a: u64) -> u32 {
    if f64::from_bits(a).is_nan() {
        return ((a >> 63) as u32) << 31 | 0x1ff << 22 | (a >> 29) as u32 & 0x3f_ffff;
    }
    (f64::from_bits(a) as f32).to_bits()
}

/// Reads a number as it is written in a program, rounded once.
pub fn parse(text: &str, wide: bool) -> Option<u64> {
    let bits = if wide { text.parse::<f64>().ok()?.to_bits() } else { u64::from(text.parse::<f32>().ok()?.to_bits()) };
    Some(bits)
}

/// Often one where rounding, signs or limits matter.
#[cfg(test)]
pub fn some(r: &mut crate::random::Random, wide: bool) -> u64 {
    const EDGES: [f64; 22] = [
        0.0, 1.0, 0.5, 1.5, 0.1, 127.5, 128.0, 255.9, 256.0, 2147483647.5, 4294967295.0, 4294967296.0, 16777217.0, 9007199254740993.0,
        9223372036854774784.0, 9223372036854775808.0, 18446744073709549568.0, 18446744073709551616.0, f64::MAX, f64::MIN_POSITIVE, 5e-324, f64::INFINITY,
    ];
    let v = match r.below(4) {
        0 => EDGES[r.below(EDGES.len())],
        1 => r.below(1000) as f64 / 8.0,
        // A NaN, quiet or not, or anything else.
        2 => return if wide { 0x7ff << 52 | r.number() >> r.below(20) } else { 0xff << 23 | r.number() >> (32 + r.below(9)) },
        _ => return if wide { r.number() } else { r.number() >> 32 },
    };
    let v = if r.below(2) == 0 { -v } else { v };
    if wide { v.to_bits() } else { u64::from((v as f32).to_bits()) }
}
