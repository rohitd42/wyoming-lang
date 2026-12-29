//! Threads while a program runs. Trusted, like the rest of the runtime.
//!
//! A thread runs one function, which takes one word and gives one word. The function does
//! no input or output, always ends, and leads nowhere that something else does as well. So
//! it does not matter when it runs, and starting it can be treated like calling it.
//!
//! Each thread has its own piece of memory from Linux:
//!
//! | from the start | |
//! |---|---|
//! | `GUARD` bytes | may not be touched, so running out of stack ends the process |
//! | `STACK` bytes | the stack, which starts below its last four words |
//!
//! Those four words are the function, its argument, its result, and a number that Linux
//! sets to 0 when the thread has ended. The address of the first one stands for the thread.

use super::*;
use crate::x64::RSP;

/// No frame is larger than half of this, see `MAX_FRAME`.
const GUARD: u64 = 1 << 20;
const STACK: u64 = 8 << 20;
const WORDS: u64 = STACK - 32;
const ARGUMENT: i32 = 8;
const RESULT: i32 = 16;
const RUNS: i32 = 24;

/// CLONE_VM, FS, FILES, SIGHAND, THREAD, SYSVSEM, PARENT_SETTID and CHILD_CLEARTID.
const FLAGS: u64 = 0x100 | 0x200 | 0x400 | 0x800 | 0x1_0000 | 0x4_0000 | 0x10_0000 | 0x20_0000;

const R8: Reg = Reg(8);
const R10: Reg = Reg(10);

fn system(call: u64) -> [Item; 2] {
    [Inst::Set(RAX, call).into(), Inst::Syscall.into()]
}
fn zero_or_less(cond: Cond, to: usize) -> [Item; 2] {
    [Inst::With(Alu::Compare, RAX, 0, true).into(), Item::Branch(cond, to)]
}
fn load(to: Reg, from: Mem) -> Item {
    Inst::Load { to, from, size: 8, signed: false }.into()
}
fn store(to: Mem, from: Reg) -> Item {
    Inst::Store { to, from, size: 8 }.into()
}

/// What programs call to start this function with the word in `rdi`.
pub fn start(function: usize) -> Vec<Item> {
    vec![Item::Function(RAX, function), Item::Call(Target::Spawn), Inst::Return.into()]
}

/// Starts the function at `rax` with the word in `rdi`, and gives the address of the four
/// words. If Linux has no thread to give, the function runs right here.
pub fn spawn() -> Vec<Item> {
    let (fail, child, here) = (0, 1, 2);
    let mut out: Vec<Item> = vec![Inst::Push(RDI).into(), Inst::Push(RAX).into()];
    // mmap of memory that cannot be touched: private, without a file, and not counted.
    out.extend([Inst::Set(RDI, 0), Inst::Set(RSI, GUARD + STACK), Inst::Set(RDX, 0), Inst::Set(R10, 0x4022), Inst::Set(R8, u64::MAX), Inst::Set(Reg(9), 0)].map(Item::from));
    out.extend(system(9));
    out.extend(zero_or_less(Cond::Less, fail));
    // mprotect, to read and write what is behind the guard.
    out.extend([Inst::Address(RDI, Mem::at(RAX, GUARD as i32)), Inst::Set(RSI, STACK), Inst::Set(RDX, 3)].map(Item::from));
    out.extend(system(10));
    out.extend(zero_or_less(Cond::Less, fail));
    out.push(Inst::Address(RSI, Mem::at(RDI, WORDS as i32)).into());
    out.extend([Inst::Pop(RAX).into(), store(Mem::at(RSI, 0), RAX), Inst::Pop(RAX).into(), store(Mem::at(RSI, ARGUMENT), RAX)]);
    // clone, where Linux writes the number before either side goes on.
    out.extend([Inst::Set(RDI, FLAGS), Inst::Address(RDX, Mem::at(RSI, RUNS)), Inst::Move(R10, RDX), Inst::Set(R8, 0)].map(Item::from));
    out.extend(system(56));
    out.extend(zero_or_less(Cond::Equal, child));
    out.extend([Item::Branch(Cond::Less, here), Inst::Move(RAX, RSI).into(), Inst::Return.into()]);

    // The new thread. Its stack starts at the four words, and takes the first two off.
    out.extend([Item::Label(child), Inst::Pop(RAX).into(), Inst::Pop(RDI).into(), Inst::CallAt(RAX).into()]);
    out.extend([store(Mem::at(RSP, 0), RAX), Inst::Set(RDI, 0).into()]);
    out.extend(system(60));
    out.push(Inst::Trap.into());

    out.extend([Item::Label(here), Inst::Push(RSI).into(), load(RDI, Mem::at(RSI, ARGUMENT)), load(RAX, Mem::at(RSI, 0))]);
    out.extend([Inst::CallAt(RAX).into(), Inst::Pop(RSI).into(), store(Mem::at(RSI, RESULT), RAX), Inst::Set(RAX, 0).into(), store(Mem::at(RSI, RUNS), RAX)]);
    out.extend([Inst::Move(RAX, RSI).into(), Inst::Return.into(), Item::Label(fail)]);
    out.extend(no_memory());
    out
}

/// Waits for the thread with its four words at `rdi`, and gives its result.
pub fn join() -> Vec<Item> {
    let (again, done) = (0, 1);
    let mut out = vec![Item::Label(again), Inst::Load { to: RDX, from: Mem::at(RDI, RUNS), size: 4, signed: false }.into()];
    out.extend([Inst::With(Alu::Compare, RDX, 0, true).into(), Item::Branch(Cond::Equal, done)]);
    // futex, which waits unless the number has changed already.
    out.extend([Inst::Push(RDI), Inst::Address(RDI, Mem::at(RDI, RUNS)), Inst::Set(RSI, 0), Inst::Set(R10, 0)].map(Item::from));
    out.extend(system(202));
    out.extend([Inst::Pop(RDI).into(), Item::Jump(again), Item::Label(done)]);
    // munmap
    out.extend([load(RAX, Mem::at(RDI, RESULT)), Inst::Push(RAX).into()]);
    out.extend([Inst::Address(RDI, Mem::at(RDI, -((GUARD + WORDS) as i32))), Inst::Set(RSI, GUARD + STACK)].map(Item::from));
    out.extend(system(11));
    out.extend([Inst::Pop(RAX), Inst::Return].map(Item::from));
    out
}
