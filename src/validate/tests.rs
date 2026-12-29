use super::*;
use crate::codegen::{self, Code, Item, Target};
use crate::driver::module;
use crate::elf::{executable, tests::{compile, run}};
use crate::mir::{Act, End, Function, Rvalue, Stmt};
use crate::random::Random;
use crate::lift::Cell;
use crate::x64::{Alu, Cond, Inst, Mem, RBP, RSP, Reg, Shift};

#[test]
fn every_feature_is_validated() {
    let m = module(include_str!("../../tests/features.wyo")).unwrap();
    let doubts = validate(&m.program, &compile(&m.program), Duration::from_secs(5), 8);
    assert!(doubts.is_empty(), "{doubts:#?}");
}

/// The solver has to refuse this as well, not just the direct comparison.
#[test]
fn a_number_is_no_way_into_memory() {
    let define = |body: &str| format!("define void @this(i64 %a0) {{\nb0:\n{body}  ret void\n}}\n");
    let texts = [define(""), define("  %t1 = inttoptr i64 %a0 to ptr\n  store i64 1, ptr %t1, align 1\n")];
    assert!(!same(&texts[0], &texts[1]));
    assert!(judge(&texts, &[], Duration::from_secs(5)).is_err());
    let texts = [define(""), define("  %t1 = inttoptr i64 %a0 to ptr\n  %t2 = load i64, ptr %t1, align 1\n")];
    assert!(judge(&texts, &[], Duration::from_secs(5)).is_err());
}

/// Which NaN comes out depends on the order, and contracts are about every bit.
#[test]
fn the_order_of_operands_matters_for_floats() {
    use crate::float::{ALL, FloatOp};
    use crate::ssa::{Value, Writer};
    let define = |op: FloatOp, wide: bool, args: [usize; 2]| {
        let mut w = Writer::new(format!("i64 @{ALONE}(i64 %a0, i64 %a1)"));
        w.is_piece = true;
        let args: Vec<Value> = args.iter().take(op.operands()).map(|n| Value::Const(format!("%a{n}"))).collect();
        let v = llvm::float(&mut w, op, wide, &args);
        let v = if op.operands() == 2 && op.result(wide) == crate::mir::Ty::Bool { crate::code!(w, "zext i1 ", v, " to i64") } else { v };
        w.ret("i64", Some(v));
        format!("{}{}", llvm::float_declarations(), w.write())
    };
    let fine = fine(&module("fn main() {}").unwrap().program);
    for op in ALL.into_iter().filter(|op| !matches!(op, FloatOp::Bits | FloatOp::FromBits | FloatOp::Convert)) {
        let own = define(op, true, [0, 1]);
        let ask = |other: String| judge(&[own.clone(), other], &fine, Duration::from_secs(5));
        assert_eq!(compare(&[own.clone(), own.clone()], Duration::from_secs(5)).unwrap().verdict, Verdict::Proved, "{op:?}");
        assert_eq!(ask(own.clone()), Ok(()));
        // Even adding, and even though it only matters for a NaN.
        for args in [[1, 0], [1, 1]] {
            assert!(ask(define(op, true, args)).is_err(), "{op:?} {args:?}");
        }
    }
}

/// Changes one instruction, in a way that could be a mistake in the compiler.
fn mistake(r: &mut Random, items: &mut [Item]) -> Option<String> {
    let k = r.below(items.len());
    let old = items[k].clone();
    let other = |r: &mut Random, x: Reg| Reg((x.0 + 1 + r.below(10) as u8) % 11);
    let near = |r: &mut Random, m: Mem| match m.index {
        Some((i, scale)) if r.below(2) == 0 => Mem { index: Some((other(r, i), scale)), ..m },
        Some((i, scale)) if r.below(2) == 0 => Mem { index: Some((i, if scale == 1 { 2 } else { scale / 2 })), ..m },
        _ => Mem { plus: m.plus + [-8, -4, -1, 1, 4, 8][r.below(6)], ..m },
    };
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
            Inst::Binary(op, a, b, wide) => match r.below(3) {
                0 => Inst::Binary(if op == Alu::Sub { Alu::Add } else { Alu::Sub }, a, b, wide),
                1 => Inst::Binary(op, a, other(r, b), wide),
                _ => Inst::Binary(op, a, b, !wide),
            },
            Inst::With(op, a, n, wide) if a != RSP => match r.below(3) {
                0 => Inst::With(op, a, n, !wide),
                1 => Inst::With(op, other(r, a), n, wide),
                _ => Inst::With(op, a, n + 1, wide),
            },
            Inst::Multiply(a, b, wide) => if r.below(2) == 0 { Inst::Multiply(a, b, !wide) } else { Inst::Binary(Alu::Add, a, b, wide) },
            Inst::MultiplyBy(a, b, n, wide) => if r.below(2) == 0 { Inst::MultiplyBy(a, b, n, !wide) } else { Inst::MultiplyBy(a, b, n - 1, wide) },
            Inst::ShiftBy(how, a, n) => Inst::ShiftBy(how, a, n % 63 + 1),
            Inst::Extend { to, from, size, signed } => Inst::Extend { to, from, size, signed: !signed },
            Inst::Shift(how, a) => Inst::Shift(if how == Shift::Left { Shift::Right } else { Shift::Left }, a),
            Inst::Sign { wide } => Inst::Sign { wide: !wide },
            Inst::Divide { by, signed, wide } => if r.below(2) == 0 { Inst::Divide { by, signed: !signed, wide } } else { Inst::Divide { by, signed, wide: !wide } },
            Inst::Flag(c, a) => Inst::Flag(if c == Cond::Below { Cond::Less } else { Cond::Below }, a),
            Inst::Float(op, wide) => {
                let all = crate::float::ALL.map(|o| Inst::Float(o, if op.operands() == 1 { wide } else { r.below(4) > 0 }));
                let works = |i: &Inst| *i != Inst::Float(op, wide) && matches!(i, Inst::Float(o, w) if crate::x64::float::encode(*o, *w).is_some());
                *all.iter().cycle().skip(r.below(15)).find(|i| works(i))?
            }
            Inst::CopyBytes => Inst::Fill(1),
            _ => return None,
        }),
        _ => return None,
    };
    Some(format!("{old:?} became {:?}", items[k]))
}

/// Changes something that the check is only told. It must not make a mistake pass.
fn wrong_hint(r: &mut Random, code: &mut Code) -> Option<String> {
    let cuts = code.cuts.len();
    let (k, l) = (r.below(cuts.max(1)), r.below(cuts.max(1)));
    Some(match r.below(6) {
        0 if cuts > 0 => format!("no cut at {:?}", code.cuts.remove(k).block),
        1 if k != l => {
            let block = code.cuts[k].block;
            code.cuts[k].block = code.cuts[l].block;
            code.cuts[l].block = block;
            format!("cuts {k} and {l} swapped")
        }
        2 if cuts > 0 && !code.cuts[k].words.is_empty() => {
            let words = &mut code.cuts[k].words;
            let (i, j) = (r.below(words.len()), r.below(words.len()));
            words[i].1 = if i == j { Cell::Register(Reg(r.below(16) as u8)) } else { words[j].1 };
            format!("word {i} at cut {k} is in {:?}", words[i].1)
        }
        3 if cuts > 0 && !code.cuts[k].before.is_empty() => {
            let before = &mut code.cuts[k].before;
            let i = r.below(before.len());
            before[i].1 = before[r.below(before.len())].1;
            format!("register {i} of the caller at cut {k} is in {:?}", before[i].1)
        }
        4 if code.owners.len() > 1 => {
            let (i, j) = (r.below(code.owners.len()), r.below(code.owners.len()));
            code.owners[i].1 = code.owners[j].1;
            format!("{i} owns the region of {j}")
        }
        5 if !code.owners.is_empty() => format!("{:?} is gone", code.owners.pop()),
        _ => return None,
    })
}

fn uses_heap(f: &Function) -> bool {
    f.blocks.iter().any(|b| matches!(b.end.1, End::Act { act, .. } if act != Act::Read))
}

fn uses_floats(f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.stmts).any(|s| matches!(&s.1, Stmt::Assign(_, Rvalue::Float(..))))
}

/// No mistake may pass that makes the program print something else.
fn mistakes_are_found(seed: u64, hints: bool) {
    mistakes_in(seed, hints, |_| true);
}
/// The same in some of the functions.
fn mistakes_in(seed: u64, hints: bool, which: fn(&Function) -> bool) {
    let mut r = Random::new(seed);
    let m = module(include_str!("../../tests/features.wyo")).unwrap();
    let p = &m.program;
    let main = p.functions.iter().position(|f| f.name == "main").unwrap();
    let codes: Vec<Code> = (0..p.functions.len()).map(|i| codegen::function(p, i).unwrap()).collect();
    let mut cases = vec![];
    while cases.len() < 40 {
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
        let Some(mut what) = what.filter(|_| id != main && which(&p.functions[id])) else { continue };
        if hints {
            let Some(hint) = wrong_hint(&mut r, &mut codes[id]) else { continue };
            what = format!("{what}, and {hint}");
        }
        let e = executable(p, &codes, main);
        cases.push((p.functions[id].name.clone(), pieces(p, &e, id), e.file, what));
    }
    let fine = fine(p);
    // Whether the check finds it. If not, the program still has to do the same.
    let is_found = |k: usize| {
        let (name, texts, file, what) = &cases[k];
        if !texts.as_ref().is_ok_and(|all| all.iter().all(|t| judge(t, &fine, Duration::from_secs(2)).is_ok())) {
            return true;
        }
        let (printed, _) = run(&format!("mistake{seed}.{k}"), file);
        assert_eq!(String::from_utf8_lossy(&printed), include_str!("../../tests/features.txt"), "{name}: {what}");
        eprintln!("harmless in {name}: {what}");
        false
    };
    let found: usize = std::thread::scope(|s| {
        let part = |n: usize| (n..cases.len()).step_by(4).filter(|k| is_found(*k)).count();
        let parts: Vec<_> = (0..4).map(|n| s.spawn(move || part(n))).collect();
        parts.into_iter().map(|t| t.join().unwrap()).sum()
    });
    let same = cases.len() - found;
    eprintln!("{found} found, {same} harmless");
    assert!(found >= 30);
}
#[test]
fn mistakes_are_found_1() {
    mistakes_are_found(1, false);
}
#[test]
fn mistakes_are_found_2() {
    mistakes_are_found(2, false);
}
#[test]
fn mistakes_are_found_3() {
    mistakes_are_found(3, false);
}
#[test]
fn mistakes_with_the_heap_are_found() {
    mistakes_in(6, false, uses_heap);
}
#[test]
fn wrong_hints_about_the_heap() {
    mistakes_in(7, true, uses_heap);
}
#[test]
fn mistakes_with_floats_are_found() {
    mistakes_in(8, false, uses_floats);
}
#[test]
fn wrong_hints_hide_no_mistakes_1() {
    mistakes_are_found(4, true);
}
#[test]
fn wrong_hints_hide_no_mistakes_2() {
    mistakes_are_found(5, true);
}

#[track_caller]
fn valid(text: &str) {
    let m = module(text).unwrap();
    let doubts = validate(&m.program, &compile(&m.program), Duration::from_secs(5), 8);
    assert!(doubts.is_empty(), "{doubts:#?}");
}

#[test]
fn loops_inside_of_loops() {
    valid("#![dialect(Rust)]
        fn collatz(limit: u64) -> u64 {
            let mut best = 0u64; let mut i = 1u64;
            while i < limit {
                let mut n = i; let mut steps = 0u64;
                while n != 1 { if n % 2 == 0 { n = n / 2; } else { n = n * 3 + 1; } steps += 1; }
                if steps > best { best = steps; }
                i += 1;
            }
            best
        }
        fn table(s: &mut [u32], w: usize) { for i in 0..w { for j in 0..w { for k in 0..w { s[i * w + j] = (k as u32) ^ s[j]; } } } }
        fn main() {}");
}
#[test]
fn values_from_the_heap_outlive_their_memory() {
    valid("fn f(b: Box<Box<u64>>) -> u64 { let c = *b; let n = *c; drop(c); n } fn main() { f(Box::new(Box::new(5))); }");
}
#[test]
fn large_arrays() {
    valid("#![dialect(Rust)]
        struct S { a: [u8; 20000], n: u32 } impl Copy for S {}
        fn sieve() -> u32 {
            let mut c = [0u8; 20000]; let mut total = 0u32; let mut i = 2usize;
            while i < 20000 { if c[i] == 0 { total += 1; let mut j = i * 2; while j < 20000 { c[j] = 1; j += i; } } i += 1; }
            total
        }
        fn copies(s: &S) -> S { let mut t = *s; t.n = 7; t }
        fn main() { let a = [7u64; 9000]; let b = S { a: [1; 20000], n: 2 }; let c = copies(&b); let d = [b; 2]; }");
}
#[test]
#[ignore = "shows how long each piece takes"]
fn times() {
    let file = std::env::var("WYO").unwrap_or("tests/features.wyo".into());
    let m = module(&std::fs::read_to_string(file).unwrap()).unwrap();
    let e = compile(&m.program);
    for id in 0..m.program.functions.len() {
        for (k, t) in pieces(&m.program, &e, id).unwrap().iter().enumerate() {
            let start = std::time::Instant::now();
            let r = judge_safely(t, &fine(&m.program), Duration::from_secs(3));
            println!("{:>8.1?} {} {k} {r:?}", start.elapsed(), m.program.functions[id].name);
            if r.is_err() && std::env::var("SHOW").is_ok() {
                t.iter().for_each(|t| println!("{}", &t[t.find("define").unwrap()..]));
            }
        }
    }
}
