//! Puts the functions together into a static Linux executable.
//!
//! The runtime at its start is trusted: it calls `main`, writes output and ends the
//! process. So is the header, by which Linux finds the code.

mod heap;
mod thread;
#[cfg(test)]
pub mod tests;

use crate::codegen::{Code, Item, Region, Target};
use crate::lift::Cut;
use crate::layout::{COUNT, ROOM};
use crate::mir::{Local, MAX_ELEMENTS, Program};
use crate::x64::{Alu, Cond, Inst, Mem, RAX, RCX, RDI, RDX, RSI, Reg};
use std::collections::HashMap;

/// Where the file starts in memory.
const BASE: u64 = 0x40_0000;
const PAGE: u64 = 0x1000;
const HEADERS: usize = 64 + 4 * 56;

const PANIC_TEXT: &[u8] = b"the program panicked\n";
const MEMORY_TEXT: &[u8] = b"there is no memory left\n";
/// Exit codes, the first one as in Rust.
pub const PANICKED: u64 = 101;
pub const NO_MEMORY: u64 = 71;
pub const NO_IO: u64 = 74;

/// What Linux returns when a signal came first.
const INTERRUPTED: i32 = -4;

pub struct Executable {
    pub file: Vec<u8>,
    /// Where each function starts, and where the next one does.
    pub functions: Vec<(u64, u64)>,
    pub print: u64,
    pub read: u64,
    pub panic: u64,
    /// What gives memory, takes it back, and makes room in a `Vec`.
    pub heap: [u64; 3],
    /// What waits for a thread, and for each function what starts it in one.
    pub join: u64,
    pub threads: Vec<Option<u64>>,
    /// For each function, where its constants are and their lengths.
    pub constants: Vec<Vec<(u64, u64)>>,
    pub regions: Vec<Vec<Region>>,
    pub owners: Vec<Vec<(Local, usize)>>,
    pub cuts: Vec<Vec<Cut>>,
}

/// Turns labels into distances. `find` gives the address of what is outside.
fn assemble(items: &[Item], start: u64, find: &dyn Fn(&Item) -> u64) -> (Vec<u8>, HashMap<usize, u64>) {
    let inst = |i: &Item, by: i32| match *i {
        Item::Inst(i) => Some(i),
        Item::Label(_) => None,
        Item::Jump(_) => Some(Inst::Jump(by)),
        Item::Branch(c, _) => Some(Inst::Branch(c, by)),
        Item::Call(_) => Some(Inst::Call(by)),
        Item::Constant(r, _) | Item::Function(r, _) => Some(Inst::Here(r, by)),
    };
    // The length does not depend on the distance.
    let mut labels = HashMap::new();
    let mut at = start;
    for i in items {
        if let Item::Label(l) = i {
            labels.insert(*l, at);
        }
        at += inst(i, 0).map_or(0, |i| i.encode().len() as u64);
    }
    let mut out = vec![];
    for i in items {
        let end = start + out.len() as u64 + inst(i, 0).map_or(0, |i| i.encode().len() as u64);
        let to = match i {
            Item::Jump(l) | Item::Branch(_, l) => labels[l],
            Item::Call(_) | Item::Constant(..) | Item::Function(..) => find(i),
            _ => end,
        };
        let by = i32::try_from(to as i64 - end as i64).expect("the executable is too large");
        out.extend(inst(i, by).map(|i| i.encode()).unwrap_or_default());
    }
    (out, labels)
}

/// Without memory the process ends, unlike in a program that could go on.
fn no_memory() -> Vec<Item> {
    let mut out: Vec<Item> = vec![Inst::Set(RDI, 2).into(), Item::Constant(RSI, 1)];
    out.extend([Inst::Set(RDX, MEMORY_TEXT.len() as u64), Inst::Set(RAX, 1), Inst::Syscall].map(Item::from));
    out.extend(exit(NO_MEMORY));
    out
}

/// Calls `main` and ends the process.
fn start(main: usize) -> Vec<Item> {
    let mut out = vec![Item::Call(Target::Function(main))];
    out.extend(exit(0));
    out
}
fn exit(code: u64) -> Vec<Item> {
    // exit_group
    [Inst::Set(RDI, code), Inst::Set(RAX, 231), Inst::Syscall, Inst::Trap].map(Item::from).to_vec()
}
fn panic() -> Vec<Item> {
    let mut out: Vec<Item> = vec![Inst::Set(RDI, 2).into(), Item::Constant(RSI, 0)];
    out.extend([Inst::Set(RDX, PANIC_TEXT.len() as u64), Inst::Set(RAX, 1), Inst::Syscall].map(Item::from));
    out.extend(exit(PANICKED));
    out
}
/// Writes `rsi` bytes from `rdi` to the standard output. The kernel may take fewer than
/// asked, or be interrupted. If it does not take them at all, the process ends.
fn print() -> Vec<Item> {
    let (from, left) = (Reg(8), Reg(9));
    let (again, done, fail) = (0, 1, 2);
    let mut out: Vec<Item> = vec![Inst::Move(from, RDI).into(), Inst::Move(left, RSI).into(), Item::Label(again)];
    out.extend([Inst::With(Alu::Compare, left, 0, true).into(), Item::Branch(Cond::Equal, done)]);
    out.extend([Inst::Set(RDI, 1), Inst::Move(RSI, from), Inst::Move(RDX, left), Inst::Set(RAX, 1), Inst::Syscall].map(Item::from));
    out.extend([Inst::With(Alu::Compare, RAX, INTERRUPTED, true).into(), Item::Branch(Cond::Equal, again)]);
    out.extend([Inst::With(Alu::Compare, RAX, 0, true).into(), Item::Branch(Cond::LessEqual, fail)]);
    out.extend([Inst::Binary(Alu::Add, from, RAX, true).into(), Inst::Binary(Alu::Sub, left, RAX, true).into(), Item::Jump(again)]);
    out.extend([Item::Label(done), Inst::Return.into(), Item::Label(fail)]);
    out.extend(exit(NO_IO));
    out
}

/// Reads at most `rsi` bytes to `rdi`, and gives how many in `rax`. If that fails, the
/// process ends.
fn read() -> Vec<Item> {
    let (to, room) = (Reg(8), Reg(9));
    let (again, fail) = (0, 1);
    let mut out: Vec<Item> = vec![Inst::Move(to, RDI).into(), Inst::Move(room, RSI).into(), Item::Label(again)];
    out.extend([Inst::Set(RDI, 0), Inst::Move(RSI, to), Inst::Move(RDX, room), Inst::Set(RAX, 0), Inst::Syscall].map(Item::from));
    out.extend([Inst::With(Alu::Compare, RAX, INTERRUPTED, true).into(), Item::Branch(Cond::Equal, again)]);
    out.extend([Inst::With(Alu::Compare, RAX, 0, true).into(), Item::Branch(Cond::Less, fail), Inst::Return.into(), Item::Label(fail)]);
    out.extend(exit(NO_IO));
    out
}

pub fn executable(p: &Program, codes: &[Code], main: usize) -> Executable {
    let in_thread: Vec<usize> = (0..codes.len()).filter(|f| p.functions[*f].in_thread).collect();
    let length = |items: &[Item]| assemble(items, 0, &|_| 0).0.len() as u64;
    let shared = !in_thread.is_empty();
    let mut runtime = vec![start(main), panic(), print(), read(), heap::new(shared), heap::free(shared), heap::grow()];
    if shared {
        runtime.extend([thread::spawn(), thread::join()]);
        runtime.extend(in_thread.iter().map(|f| thread::start(*f)));
    }
    let mut starts = vec![];
    let mut at = BASE + PAGE;
    for items in runtime.iter().chain(codes.iter().map(|c| &c.items)) {
        starts.push(at);
        at += length(items);
    }
    let text_end = at;
    // Another page, as this one is not to be run.
    let data = text_end.next_multiple_of(PAGE);
    let mut bytes = [PANIC_TEXT, MEMORY_TEXT].concat();
    let mut constants = vec![];
    for c in codes {
        let mut own = vec![];
        for b in &c.constants {
            own.push((data + bytes.len() as u64, b.len() as u64));
            bytes.extend_from_slice(b);
            if b.is_empty() {
                // So that no two constants start at the same address.
                bytes.push(0);
            }
        }
        constants.push(own);
    }

    let (panic, print, read, functions) = (starts[1], starts[2], starts[3], &starts[runtime.len()..]);
    let heap = [starts[4], starts[5], starts[6]];
    // An address that nothing has, if there are no threads.
    let [spawn, join] = if shared { [starts[7], starts[8]] } else { [0, 0] };
    let mut threads = vec![None; codes.len()];
    in_thread.iter().zip(&starts[runtime.len() - in_thread.len()..]).for_each(|(f, at)| threads[*f] = Some(*at));
    let mut text = vec![];
    let mut cuts = vec![];
    for (k, items) in runtime.iter().chain(codes.iter().map(|c| &c.items)).enumerate() {
        let find = |i: &Item| match i {
            Item::Call(Target::Function(f)) => threads[*f].unwrap_or(functions[*f]),
            Item::Function(_, f) => functions[*f],
            Item::Call(Target::Spawn) => spawn,
            Item::Call(Target::Join) => join,
            Item::Call(Target::Print) => print,
            Item::Call(Target::Read) => read,
            Item::Call(Target::Panic) => panic,
            Item::Call(Target::New) => heap[0],
            Item::Call(Target::Free) => heap[1],
            Item::Call(Target::Grow) => heap[2],
            Item::Constant(_, n) => if k < runtime.len() { data + if *n == 0 { 0 } else { PANIC_TEXT.len() as u64 } } else { constants[k - runtime.len()][*n].0 },
            _ => unreachable!(),
        };
        let (bytes, labels) = assemble(items, starts[k], &find);
        text.extend(bytes);
        if k >= runtime.len() {
            cuts.push(codes[k - runtime.len()].cuts.iter().map(|c| Cut { address: labels[&c.block], ..c.clone() }).collect());
        }
    }

    let mut file = header(starts[0], text.len() as u64, data, bytes.len() as u64);
    file.resize(PAGE as usize, 0);
    file.extend(&text);
    file.resize((data - BASE) as usize, 0);
    file.extend(&bytes);
    let ends = functions[1..].iter().copied().chain([text_end]);
    Executable { file, functions: functions.iter().copied().zip(ends).collect(), print, read, panic, heap, join, threads, constants, regions: codes.iter().map(|c| c.regions.clone()).collect(), owners: codes.iter().map(|c| c.owners.clone()).collect(), cuts }
}

fn header(entry: u64, text: u64, data: u64, size: u64) -> Vec<u8> {
    const LOAD: u32 = 1;
    const STACK: u32 = 0x6474_e551;
    let (execute, write, read) = (1, 2, 4);
    let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let half = |out: &mut Vec<u8>, n: u16| out.extend(n.to_le_bytes());
    let word = |out: &mut Vec<u8>, n: u32| out.extend(n.to_le_bytes());
    let long = |out: &mut Vec<u8>, n: u64| out.extend(n.to_le_bytes());
    half(&mut out, 2); // Runs at a fixed address.
    half(&mut out, 62); // x86-64
    word(&mut out, 1);
    long(&mut out, entry);
    long(&mut out, 64); // Segments follow this header.
    long(&mut out, 0);
    word(&mut out, 0);
    for n in [64, 56, 4, 64, 0, 0] {
        half(&mut out, n);
    }
    let mut segment = |kind: u32, flags: u32, address: u64, size: u64, memory: u64| {
        word(&mut out, kind);
        word(&mut out, flags);
        long(&mut out, if size > 0 { address - BASE } else { 0 });
        long(&mut out, address);
        long(&mut out, address);
        long(&mut out, size);
        long(&mut out, memory);
        long(&mut out, if kind == LOAD { PAGE } else { 16 });
    };
    segment(LOAD, read | execute, BASE + PAGE, text, text);
    segment(LOAD, read, data, size, size);
    assert!(data + size < heap::STATE, "the executable is too large");
    // Not in the file, so Linux fills it with zeros.
    segment(LOAD, read | write, heap::STATE, 0, heap::STATE_SIZE);
    segment(STACK, read | write, 0, 0, 0);
    debug_assert_eq!(out.len(), HEADERS);
    out
}

/// The bytes that Linux puts at an address, by the header of the file. `code` tells
/// whether they can be run. Nothing in these files can be written.
pub fn contents(file: &[u8], address: u64, code: bool) -> Option<&[u8]> {
    let long = |at: usize| Some(u64::from_le_bytes(file.get(at..at + 8)?.try_into().ok()?));
    let count = u16::from_le_bytes(file.get(56..58)?.try_into().ok()?) as usize;
    (0..count).find_map(|k| {
        let h = 64 + k * 56;
        let kind = long(h)?;
        let flags = kind >> 32;
        let (offset, start, size) = (long(h + 8)?, long(h + 16)?, long(h + 32)?);
        let fits = kind as u32 == 1 && flags & 2 == 0 && (flags & 1 == 1) == code && (start..start + size).contains(&address);
        if !fits {
            return None;
        }
        file.get((offset + (address - start)) as usize..(offset + size) as usize)
    })
}
