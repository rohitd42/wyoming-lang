use super::*;
use crate::codegen::{self, Code, Item, Target};
use crate::driver::module;
use crate::elf::{executable, tests::{compile, run}};
use crate::random::Random;
use crate::x64::{Alu, Cond, Inst, Mem, RBP, RSP, Reg, Shift};

#[test]
fn every_feature_is_validated() {
    let m = module(include_str!("../../tests/features.wyo")).unwrap();
    let doubts = validate(&m.program, &compile(&m.program), Duration::from_secs(5), 8);
    assert!(doubts.is_empty(), "{doubts:#?}");
}

/// Changes one instruction, in a way that could be a mistake in the compiler.
fn mistake(r: &mut Random, items: &mut [Item]) -> Option<String> {
    let k = r.below(items.len());
    let old = items[k].clone();
    let other = |r: &mut Random, x: Reg| Reg((x.0 + 1 + r.below(10) as u8) % 11);
    let near = |r: &mut Random, m: Mem| Mem { plus: m.plus + [-8, -4, -1, 1, 4, 8][r.below(6)], ..m };
    items[k] = match old {
        Item::Call(Target::Function(f)) => Item::Call(if f > 0 { Target::Function(f - 1) } else { Target::Print }),
        Item::Call(Target::Panic) => Item::Call(Target::Print),
        Item::Branch(c, l) => Item::Branch(if c == Cond::Equal { Cond::NotEqual } else { Cond::Equal }, l),
        Item::Inst(i) => Item::Inst(match i {
            Inst::Move(a, b) if a != RSP && a != RBP => Inst::Move(a, other(r, b)),
            Inst::Set(a, n) => Inst::Set(a, if r.below(2) == 0 { n.wrapping_add(1) } else { n ^ 1 << 40 }),
            Inst::Load { to, from, size, signed } => match r.below(3) {
                0 if size < 8 => Inst::Load { to, from, size, signed: !signed },
                1 if size > 1 => Inst::Load { to, from, size: size / 2, signed },
                _ => Inst::Load { to, from: near(r, from), size, signed },
            },
            Inst::Store { to, from, size } => match r.below(3) {
                0 if size > 1 => Inst::Store { to, from, size: size / 2 },
                1 => Inst::Store { to, from: other(r, from), size },
                _ => Inst::Store { to: near(r, to), from, size },
            },
            Inst::Address(a, m) => Inst::Address(a, near(r, m)),
            Inst::Binary(op, a, b) => Inst::Binary(if op == Alu::Sub { Alu::Add } else { Alu::Sub }, a, b),
            Inst::With(op, a, n) if a != RSP => Inst::With(op, a, n + 1),
            Inst::Multiply(a, b) => Inst::Binary(Alu::Add, a, b),
            Inst::Extend { to, from, size, signed } => Inst::Extend { to, from, size, signed: !signed },
            Inst::Shift(how, a) => Inst::Shift(if how == Shift::Left { Shift::Right } else { Shift::Left }, a),
            Inst::Sign { wide } => Inst::Sign { wide: !wide },
            Inst::Divide { by, signed, wide } => if r.below(2) == 0 { Inst::Divide { by, signed: !signed, wide } } else { Inst::Divide { by, signed, wide: !wide } },
            Inst::Flag(c, a) => Inst::Flag(if c == Cond::Below { Cond::Less } else { Cond::Below }, a),
            Inst::CopyBytes => Inst::FillBytes,
            _ => return None,
        }),
        _ => return None,
    };
    Some(format!("{old:?} became {:?}", items[k]))
}

/// No mistake may pass that makes the program print something else.
fn mistakes_are_found(seed: u64) {
    let mut r = Random::new(seed);
    let m = module(include_str!("../../tests/features.wyo")).unwrap();
    let p = &m.program;
    let main = p.functions.iter().position(|f| f.name == "main").unwrap();
    let codes: Vec<Code> = (0..p.functions.len()).map(|i| codegen::function(p, i).unwrap()).collect();
    let (mut found, mut same) = (0, 0);
    while found + same < 40 {
        let id = r.below(codes.len());
        let mut codes = codes.clone();
        let regions = codes[id].regions.len();
        let what = if regions > 0 && r.below(6) == 0 {
            // Wrong about where the parts of the frame are.
            let region = &mut codes[id].regions[r.below(regions)];
            let old = *region;
            match r.below(3) {
                0 => region.at += 8,
                1 => region.size += 8,
                _ => region.size = region.size.saturating_sub(1),
            }
            Some(format!("{old:?} became {region:?}"))
        } else {
            mistake(&mut r, &mut codes[id].items)
        };
        let Some(what) = what.filter(|_| id != main) else { continue };
        let e = executable(&codes, main);
        let result = both(p, &e, id).and_then(|t| judge(&t, &fine(p), Duration::from_secs(2)));
        if result.is_err() {
            found += 1;
            continue;
        }
        same += 1;
        let (printed, _) = run(&format!("mistake{seed}"), &e.file);
        assert_eq!(String::from_utf8_lossy(&printed), include_str!("../../tests/features.txt"), "{}: {what}", p.functions[id].name);
        eprintln!("harmless in {}: {what}", p.functions[id].name);
    }
    eprintln!("{found} found, {same} harmless");
    assert!(found >= 30);
}
#[test]
fn mistakes_are_found_1() {
    mistakes_are_found(1);
}
#[test]
fn mistakes_are_found_2() {
    mistakes_are_found(2);
}
#[test]
fn mistakes_are_found_3() {
    mistakes_are_found(3);
}
