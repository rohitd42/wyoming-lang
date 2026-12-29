//! Memory while a program runs. Trusted, like the rest of the runtime.
//!
//! Small blocks have a size that is a power of two. Those of one size that are free form
//! a list, in which each starts with the address of the next one. New ones are cut from
//! large pieces that Linux gives. Large blocks come from Linux one by one and go back to
//! it. Whoever frees a block says how large it was, so blocks have no headers.
//!
//! Nothing that is handed out overlaps anything else in use: a block is only in a list
//! after it was freed, which the language lets happen once, and pieces from Linux are new.

use super::*;

/// Where the runtime keeps what it knows, far behind the program.
pub const STATE: u64 = 0x7000_0000;
/// Where the rest of the current piece starts and ends, then one list for each size.
const NEXT: Mem = Mem::at(R9, 0);
const END: Mem = Mem::at(R9, 8);
const LISTS: i32 = 16;
pub const STATE_SIZE: u64 = 16 + 8 * 16;

const SMALLEST: u64 = 16;
/// Larger blocks come from Linux.
const LARGE: i32 = 1 << 17;
const PIECE: u64 = 1 << 20;

const R8: Reg = Reg(8);
const R9: Reg = Reg(9);
const R10: Reg = Reg(10);

fn load(to: Reg, from: Mem) -> Item {
    Inst::Load { to, from, size: 8, signed: false }.into()
}
fn store(to: Mem, from: Reg) -> Item {
    Inst::Store { to, from, size: 8 }.into()
}
fn compare(a: Reg, b: i32) -> Item {
    Inst::With(Alu::Compare, a, b, true).into()
}

/// Without memory the process ends, unlike in a program that could go on.
fn no_memory() -> Vec<Item> {
    let mut out: Vec<Item> = vec![Inst::Set(RDI, 2).into(), Item::Constant(RSI, 1)];
    out.extend([Inst::Set(RDX, MEMORY_TEXT.len() as u64), Inst::Set(RAX, 1), Inst::Syscall].map(Item::from));
    out.extend(exit(NO_MEMORY));
    out
}

/// Gives `rsi` new bytes at `rax`, or goes to `fail`.
fn from_linux(fail: usize) -> Vec<Item> {
    // mmap of private memory that can be read and written.
    let mut out: Vec<Item> = [Inst::Set(RDI, 0), Inst::Set(RDX, 3), Inst::Set(R10, 0x22), Inst::Set(R8, u64::MAX), Inst::Set(R9, 0)].map(Item::from).to_vec();
    out.extend([Inst::Set(RAX, 9).into(), Inst::Syscall.into(), compare(RAX, 0), Item::Branch(Cond::Less, fail)]);
    out
}

/// For a small size in `size`, puts the size of its blocks into `rcx` and the place of
/// their list into `rdx`. Uses two labels from this one on.
fn class(size: Reg, label: usize) -> Vec<Item> {
    let (again, done) = (label, label + 1);
    let mut out: Vec<Item> = vec![Inst::Set(R9, STATE).into(), Inst::Set(RCX, SMALLEST).into(), Inst::Address(RDX, Mem::at(R9, LISTS)).into()];
    out.extend([Item::Label(again), Inst::Binary(Alu::Compare, RCX, size, true).into(), Item::Branch(Cond::AboveEqual, done)]);
    out.extend([Inst::Binary(Alu::Add, RCX, RCX, true).into(), Inst::With(Alu::Add, RDX, 8, true).into(), Item::Jump(again), Item::Label(done)]);
    out
}

/// Gives `rdi` bytes at `rax`. For none, that is no address.
pub fn new() -> Vec<Item> {
    let (nothing, large, cut, more, fail, classes) = (0, 1, 2, 3, 4, 5);
    let mut out = vec![compare(RDI, 0), Item::Branch(Cond::Equal, nothing), compare(RDI, LARGE), Item::Branch(Cond::Above, large)];
    out.extend(class(RDI, classes));
    // The first one in the list, if there is one.
    out.extend([load(RAX, Mem::at(RDX, 0)), compare(RAX, 0), Item::Branch(Cond::Equal, cut)]);
    out.extend([load(R8, Mem::at(RAX, 0)), store(Mem::at(RDX, 0), R8), Inst::Return.into()]);
    out.extend([Item::Label(cut), load(RAX, NEXT), Inst::Address(R8, Mem { base: RAX, index: Some((RCX, 1)), plus: 0 }).into()]);
    out.extend([load(R10, END), Inst::Binary(Alu::Compare, R8, R10, true).into(), Item::Branch(Cond::Above, more)]);
    out.extend([store(NEXT, R8), Inst::Return.into()]);
    out.extend([Item::Label(more), Inst::Push(RCX).into(), Inst::Set(RSI, PIECE).into()]);
    out.extend(from_linux(fail));
    out.extend([Inst::Set(R9, STATE).into(), store(NEXT, RAX), Inst::Address(R8, Mem::at(RAX, PIECE as i32)).into(), store(END, R8)]);
    out.extend([Inst::Pop(RCX).into(), Item::Jump(cut)]);
    out.extend([Item::Label(large), Inst::Move(RSI, RDI).into()]);
    out.extend(from_linux(fail));
    out.extend([Inst::Return.into(), Item::Label(nothing), Inst::Set(RAX, 0).into(), Inst::Return.into(), Item::Label(fail)]);
    out.extend(no_memory());
    out
}

/// Takes back the `rsi` bytes at `rdi`.
pub fn free() -> Vec<Item> {
    let (nothing, large, classes) = (0, 1, 2);
    let mut out = vec![compare(RSI, 0), Item::Branch(Cond::Equal, nothing), compare(RSI, LARGE), Item::Branch(Cond::Above, large)];
    out.extend(class(RSI, classes));
    out.extend([load(RAX, Mem::at(RDX, 0)), store(Mem::at(RDI, 0), RAX), store(Mem::at(RDX, 0), RDI), Item::Label(nothing), Inst::Return.into()]);
    // munmap
    out.extend([Item::Label(large), Inst::Set(RAX, 11).into(), Inst::Syscall.into(), Inst::Return.into()]);
    out
}

/// Makes room for one more element of `rsi` bytes in the `Vec` at `rdi`.
pub fn grow() -> Vec<Item> {
    let (done, fail, some) = (0, 1, 2);
    let (address, room, count) = (Mem::at(RDI, 0), Mem::at(RDI, ROOM as i32), Mem::at(RDI, COUNT as i32));
    let mut out = vec![load(RAX, count), load(RCX, room), Inst::Binary(Alu::Compare, RAX, RCX, true).into(), Item::Branch(Cond::Below, done)];
    out.extend([Inst::Set(RDX, MAX_ELEMENTS).into(), Inst::Binary(Alu::Compare, RAX, RDX, true).into(), Item::Branch(Cond::AboveEqual, fail)]);
    // Elements without contents need no room.
    out.extend([compare(RSI, 0), Item::Branch(Cond::Equal, done)]);
    // Twice as much as before, but at least four.
    out.extend([Inst::Binary(Alu::Add, RCX, RCX, true).into(), compare(RCX, 0), Item::Branch(Cond::NotEqual, some), Inst::Set(RCX, 4).into(), Item::Label(some)]);
    out.extend([Inst::Push(RDI).into(), Inst::Push(RSI).into(), Inst::Push(RCX).into()]);
    out.extend([Inst::Move(RDI, RCX).into(), Inst::Multiply(RDI, RSI, true).into(), Item::Branch(Cond::Overflow, fail)]);
    out.extend([Item::Call(Target::New), Inst::Pop(RCX).into(), Inst::Pop(R8).into(), Inst::Pop(RDI).into()]);
    // The old elements move, and their memory is free then. No more is in use than there
    // is room for, so all of the old room was in use.
    out.extend([load(RSI, address), load(RDX, room), store(address, RAX), store(room, RCX)]);
    out.extend([Inst::Move(RCX, RDX).into(), Inst::Multiply(RCX, R8, true).into(), Inst::Move(RDI, RAX).into()]);
    out.extend([Inst::Push(RSI).into(), Inst::Push(RCX).into(), Inst::CopyBytes.into()]);
    out.extend([Inst::Pop(RSI).into(), Inst::Pop(RDI).into(), Item::Call(Target::Free), Item::Label(done), Inst::Return.into(), Item::Label(fail)]);
    out.extend(no_memory());
    out
}
