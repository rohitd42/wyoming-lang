//! Operations on floats. Each is a fixed row of instructions that takes its operands from
//! `rax` and `rcx`, and leaves the result in `rax`. Nothing is in a float register before or
//! after that, so nothing else has to know about those. May change `rcx`, `rdx` and flags.

use crate::float::FloatOp::{self, *};

/// `movq xmm0, rax`, or `movd xmm0, eax`, and so on.
fn first(wide: bool) -> &'static [u8] {
    if wide { &[0x66, 0x48, 0x0f, 0x6e, 0xc0] } else { &[0x66, 0x0f, 0x6e, 0xc0] }
}
fn second(wide: bool) -> &'static [u8] {
    if wide { &[0x66, 0x48, 0x0f, 0x6e, 0xc9] } else { &[0x66, 0x0f, 0x6e, 0xc9] }
}
fn back(wide: bool) -> &'static [u8] {
    if wide { &[0x66, 0x48, 0x0f, 0x7e, 0xc0] } else { &[0x66, 0x0f, 0x7e, 0xc0] }
}
/// The prefix of instructions on one float of this size.
fn one(wide: bool) -> u8 {
    if wide { 0xf2 } else { 0xf3 }
}

/// `None` if there is nothing to do.
pub fn encode(op: FloatOp, wide: bool) -> Option<Vec<u8>> {
    let p = one(wide);
    let both = |code: &[u8], end: &[u8]| Some([first(wide), second(wide), &[p, 0x0f], code, back(wide), end].concat());
    // and eax, 1
    let truth = [0x83, 0xe0, 1];
    match op {
        Add => both(&[0x58, 0xc1], &[]),
        Mul => both(&[0x59, 0xc1], &[]),
        Sub => both(&[0x5c, 0xc1], &[]),
        Div => both(&[0x5e, 0xc1], &[]),
        // cmpsd gives all ones or all zeros.
        Equal => both(&[0xc2, 0xc1, 0], &truth),
        Less => both(&[0xc2, 0xc1, 1], &truth),
        AtMost => both(&[0xc2, 0xc1, 2], &truth),
        Sqrt => Some([first(wide), &[p, 0x0f, 0x51, 0xc0], back(wide)].concat()),
        Convert => Some([first(!wide), &[one(!wide), 0x0f, 0x5a, 0xc0], back(wide)].concat()),
        FromSigned => Some([&[p, 0x48, 0x0f, 0x2a, 0xc0], back(wide)].concat()),
        FromUnsigned => Some(from_unsigned(wide)),
        ToSigned => wide.then(to_signed),
        ToUnsigned => wide.then(to_unsigned),
        Bits | FromBits => None,
    }
}

/// Instructions, short jumps, and where they go.
enum Bit<'a> {
    Do(&'a [u8]),
    Jump(u8, usize),
    Label(usize),
}
use Bit::*;

const JUMP: u8 = 0xeb;
const IF_NOT_BELOW: u8 = 0x73;
const IF_EQUAL: u8 = 0x74;
const IF_NOT_EQUAL: u8 = 0x75;
/// Also if one side is a NaN.
const IF_NOT_ABOVE: u8 = 0x76;
const IF_SIGN: u8 = 0x78;
const IF_NAN: u8 = 0x7a;

/// `cvttsd2si rax, xmm0`, which gives the least number if the result does not fit.
const CUT: &[u8] = &[0xf2, 0x48, 0x0f, 0x2c, 0xc0];
/// `mov rcx, 1 << 63`
const LEAST: &[u8] = &[0x48, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0x80];
/// `xorps xmm1, xmm1` and `ucomisd xmm0, xmm1`
const WITH_ZERO: &[u8] = &[0x0f, 0x57, 0xc9, 0x66, 0x0f, 0x2e, 0xc1];
/// `cmp rax, rcx`
const COMPARE: &[u8] = &[0x48, 0x39, 0xc8];
/// `xor eax, eax`
const CLEAR: &[u8] = &[0x31, 0xc0];

fn assemble(bits: &[Bit]) -> Vec<u8> {
    let (mut places, mut at) = ([0; 4], 0);
    for b in bits {
        match b {
            Do(b) => at += b.len(),
            Jump(..) => at += 2,
            Label(l) => places[*l] = at,
        }
    }
    let mut out = vec![];
    for b in bits {
        match b {
            Do(b) => out.extend(*b),
            // All of them go forwards.
            Jump(how, to) => out.extend([*how, i8::try_from(places[*to] - out.len() - 2).expect("this is short") as u8]),
            Label(_) => {}
        }
    }
    out
}

fn from_unsigned(wide: bool) -> Vec<u8> {
    let convert = [one(wide), 0x48, 0x0f, 0x2a, 0xc0];
    let (large, end) = (0, 1);
    assemble(&[
        // test rax, rax
        Do(&[0x48, 0x85, 0xc0]),
        Jump(IF_SIGN, large),
        Do(&convert),
        Jump(JUMP, end),
        Label(large),
        // Half of it, where the last bit stands for all that is lost: that is enough to
        // round the right way. mov rcx, rax; shr rax, 1; and ecx, 1; or rax, rcx
        Do(&[0x48, 0x89, 0xc1, 0x48, 0xd1, 0xe8, 0x83, 0xe1, 1, 0x48, 0x09, 0xc8]),
        Do(&convert),
        // addsd xmm0, xmm0
        Do(&[one(wide), 0x0f, 0x58, 0xc0]),
        Label(end),
        Do(back(wide)),
    ])
}

fn to_signed() -> Vec<u8> {
    let (nothing, end) = (0, 1);
    assemble(&[
        Do(first(true)),
        Do(CUT),
        Do(LEAST),
        Do(COMPARE),
        Jump(IF_NOT_EQUAL, end),
        // It is a NaN, too large, too small, or just the least number.
        Do(WITH_ZERO),
        Jump(IF_NAN, nothing),
        Jump(IF_NOT_ABOVE, end),
        // The one below the least is the greatest. dec rax
        Do(&[0x48, 0xff, 0xc8]),
        Jump(JUMP, end),
        Label(nothing),
        Do(CLEAR),
        Label(end),
    ])
}

fn to_unsigned() -> Vec<u8> {
    let (nothing, large, most, end) = (0, 1, 2, 3);
    assemble(&[
        Do(first(true)),
        Do(WITH_ZERO),
        Jump(IF_NOT_ABOVE, nothing),
        // mov rcx, (the float 1 << 63); movq xmm1, rcx; ucomisd xmm0, xmm1
        Do(&[0x48, 0xb9, 0, 0, 0, 0, 0, 0, 0xe0, 0x43]),
        Do(second(true)),
        Do(&[0x66, 0x0f, 0x2e, 0xc1]),
        Jump(IF_NOT_BELOW, large),
        Do(CUT),
        Jump(JUMP, end),
        Label(large),
        // subsd xmm0, xmm1
        Do(&[0xf2, 0x0f, 0x5c, 0xc1]),
        Do(CUT),
        Do(LEAST),
        Do(COMPARE),
        Jump(IF_EQUAL, most),
        // xor rax, rcx
        Do(&[0x48, 0x31, 0xc8]),
        Jump(JUMP, end),
        Label(most),
        // or rax, -1
        Do(&[0x48, 0x83, 0xc8, 0xff]),
        Jump(JUMP, end),
        Label(nothing),
        Do(CLEAR),
        Label(end),
    ])
}
