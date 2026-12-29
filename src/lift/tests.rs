use super::*;
use crate::codegen::{self, Code, Item, Target};
use crate::driver::module;
use crate::elf::executable;
use crate::x64::{Cond, Mem, RAX, RCX, RDI, RDX};

const SOURCE: &str = "fn f(x: u64) -> u64 { x } fn main() {}";
const SLOT: Mem = Mem::at(RBP, -8);

/// Lifts this code in the place of `f`, with a frame of 32 bytes.
fn lift(body: &[Item], regions: &[Region]) -> Lift<String> {
    let start = [Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, 32, true)].map(Item::Inst);
    let end = [Inst::Move(RSP, RBP), Inst::Pop(RBP), Inst::Return].map(Item::Inst);
    lift_all([&start, body, &end].concat(), regions)
}
fn lift_all(items: Vec<Item>, regions: &[Region]) -> Lift<String> {
    let m = module(SOURCE).unwrap();
    let id = |name: &str| m.program.functions.iter().position(|f| f.name == name).unwrap();
    let mut codes: Vec<Code> = (0..m.program.functions.len()).map(|i| codegen::function(&m.program, i).unwrap()).collect();
    codes[id("f")] = Code { items, regions: regions.to_vec(), ..Code::default() };
    let f = &m.program.functions[id("f")];
    piece(&m.program, &executable(&codes, id("main")), id("f"), &Pieces::new(&m.program, f, BTreeSet::new()), None)
}
fn insts(i: &[Inst]) -> Vec<Item> {
    i.iter().copied().map(Item::Inst).collect()
}
#[track_caller]
fn refuses(result: Lift<String>, why: &str) {
    let e = result.expect_err("this was accepted");
    assert!(e.contains(why), "{e}");
}
#[track_caller]
fn refuses_body(body: &[Inst], why: &str) {
    refuses(lift(&insts(body), &[]), why);
}

#[test]
fn slots_carry_values() {
    let body = [Inst::Store { to: SLOT, from: RDI, size: 8 }, Inst::Load { to: RAX, from: SLOT, size: 8, signed: false }];
    let text = lift(&insts(&body), &[]).unwrap();
    assert!(text.contains("ret i64 %a0"), "{text}");
}

#[test]
fn only_known_values_are_read() {
    refuses_body(&[], "nothing is known");
    refuses_body(&[Inst::Move(RAX, RCX)], "nothing is known");
    refuses_body(&[Inst::Load { to: RAX, from: SLOT, size: 8, signed: false }], "nothing is known");
    // A call may change any register.
    let mut body = insts(&[Inst::Move(RAX, RDI), Inst::Move(RCX, RDI)]);
    body.extend([Item::Call(Target::Function(0)), Item::Inst(Inst::Move(RAX, RCX))]);
    refuses(lift(&body, &[]), "nothing is known");
    // Known on one of two ways only.
    let one = [
        Item::Inst(Inst::With(Alu::Compare, RDI, 0, true)),
        Item::Branch(Cond::Equal, 0),
        Item::Inst(Inst::Move(RAX, RDI)),
        Item::Label(0),
    ];
    refuses(lift(&one, &[]), "nothing is known");
}

#[test]
fn flags_come_from_a_known_instruction() {
    refuses_body(&[Inst::Flag(Cond::Equal, RAX)], "flags are not known");
    refuses_body(&[Inst::With(Alu::Compare, RDI, 0, true), Inst::With(Alu::And, RDI, 1, true), Inst::Flag(Cond::Equal, RAX)], "flags are not known");
    refuses_body(&[Inst::With(Alu::Add, RDI, 1, true), Inst::Flag(Cond::Less, RAX)], "not followed");
    // Only the lowest byte is set, the rest is old.
    refuses_body(&[Inst::With(Alu::Compare, RDI, 0, true), Inst::Flag(Cond::Equal, RAX)], "not a number");
}

#[test]
fn the_frame_stays() {
    refuses_body(&[Inst::With(Alu::Sub, RSP, 8, true)], "nothing is known");
    refuses_body(&[Inst::Move(RBP, RDI)], "the frame moves");
    refuses_body(&[Inst::Push(RDI)], "no place here");
    refuses_body(&[Inst::Return], "no place here");
    refuses_body(&[Inst::Syscall], "no place here");
    refuses(lift_all(insts(&[Inst::Move(RAX, RDI), Inst::Return, Inst::Return]), &[]), "does not start");
    for n in [-8, MAX_FRAME as i32 + 8] {
        refuses(lift_all(insts(&[Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, n, true), Inst::Trap]), &[]), "does not start");
    }
    // Leaving without giving back what was in rbp.
    refuses(lift_all(insts(&[Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, 0, true), Inst::Move(RAX, RDI), Inst::Move(RSP, RBP), Inst::Return]), &[]), "unknown way");
}

#[test]
fn memory_is_inside_of_the_frame() {
    let store = |base, plus, size| Inst::Store { to: Mem::at(base, plus), from: RDI, size };
    refuses_body(&[store(RBP, 0, 8)], "outside of the frame");
    refuses_body(&[store(RBP, 8, 8)], "outside of the frame");
    refuses_body(&[store(RBP, -40, 8)], "outside of the frame");
    refuses_body(&[store(RBP, -12, 8)], "outside of the frame");
    refuses_body(&[store(RBP, -8, 4)], "part of a slot");
    refuses_body(&[store(RSP, 0, 8)], "below the frame");
    refuses_body(&[store(RDI, 0, 8)], "not a pointer");
    refuses_body(&[Inst::Address(RAX, SLOT)], "a pointer to a slot");
}

#[test]
fn hints_are_checked() {
    let body = insts(&[Inst::Move(RAX, RDI)]);
    let with = |r: &[(i32, u64)]| lift(&body, &r.iter().map(|(at, size)| Region { at: *at, size: *size }).collect::<Vec<_>>());
    assert!(with(&[(-32, 16), (-16, 9)]).is_ok());
    refuses(with(&[(-32, 17), (-16, 8)]), "overlap");
    refuses(with(&[(-16, 8), (-16, 0)]), "overlap");
    refuses(with(&[(-40, 8)]), "outside");
    refuses(with(&[(-8, 9)]), "outside");
    refuses(with(&[(0, 0)]), "outside");
    refuses(with(&[(-12, 4)]), "outside");
    refuses(with(&[(-8, u64::MAX)]), "too large");
}

#[test]
fn jumps_and_calls_go_where_they_may() {
    // Back to the start of the function, and into it.
    for by in [-16, -13] {
        refuses_body(&[Inst::Jump(by)], "leaves the function");
    }
    refuses_body(&[Inst::Jump(100_000)], "there is no code");
    refuses_body(&[Inst::Call(1)], "no function");
    refuses_body(&[Inst::Here(RDX, 1)], "something unknown");
    // Into the middle of an instruction: other bytes, so another meaning.
    refuses_body(&[Inst::Jump(3), Inst::Set(RAX, 0xffff_ffff_ffff_ffff)], "unknown instruction");
    // The code does not end.
    refuses(lift_all(insts(&[Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, 0, true), Inst::Move(RAX, RDI)]), &[]), "into the next function");
}
