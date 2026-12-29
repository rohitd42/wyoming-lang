use super::*;
use crate::random::Random;
use std::process::Command;

/// Every instruction with every register, and various numbers.
fn all() -> Vec<Inst> {
    let mut r = Random::new(1);
    let mut out = vec![Inst::Return, Inst::CopyBytes, Inst::Fill(1), Inst::Fill(2), Inst::Fill(4), Inst::Fill(8), Inst::Syscall, Inst::Trap, Inst::Sign { wide: false }, Inst::Sign { wide: true }];
    for n in 0..16 {
        let a = Reg(n);
        for m in 0..16 {
            let b = Reg(m);
            let plus = [0, 1, -1, 127, -128, 0x1234, i32::MIN, i32::MAX][r.below(8)];
            let i = Reg(r.below(16) as u8);
            let index = (i != RSP && r.below(2) == 0).then_some((i, [1, 2, 4, 8][r.below(4)]));
            let at = Mem { base: b, index, plus };
            for size in [1, 2, 4, 8] {
                for signed in [false, true] {
                    if size < 8 {
                        out.push(Inst::Extend { to: a, from: b, size, signed });
                    }
                    if size < 8 || !signed {
                        out.push(Inst::Load { to: a, from: at, size, signed });
                    }
                }
                out.push(Inst::Store { to: at, from: a, size });
            }
            out.extend([Inst::Move(a, b), Inst::Address(a, at), Inst::Swap(at, a)]);
            for wide in [false, true] {
                out.extend([Inst::Multiply(a, b, wide), Inst::MultiplyBy(a, b, 10, wide), Inst::MultiplyBy(a, b, -1000, wide)]);
                out.extend(ALU.iter().map(|op| Inst::Binary(op.0, a, b, wide)));
            }
        }
        let number = r.number() as i32;
        out.extend([Inst::Set(a, r.number()), Inst::Set(a, 7), Inst::Set(a, u64::from(u32::MAX)), Inst::Set(a, 1 << 32), Inst::Here(a, number | 1)]);
        for n in [number, 1, -1, 127, 128, -128, -129] {
            out.extend(ALU.iter().flat_map(|op| [Inst::With(op.0, a, n, false), Inst::With(op.0, a, n, true)]));
        }
        out.extend(SHIFTS.iter().map(|s| Inst::ShiftBy(s.0, a, 1 + r.below(63) as u8)));
        out.extend(SHIFTS.iter().map(|s| Inst::Shift(s.0, a)));
        out.extend(CONDS.iter().map(|c| Inst::Flag(c.0, a)));
        out.extend([Inst::MultiplyWide(a), Inst::Push(a), Inst::Pop(a), Inst::CallAt(a)]);
        for (signed, wide) in [(false, false), (false, true), (true, false), (true, true)] {
            out.push(Inst::Divide { by: a, signed, wide });
        }
    }
    out.extend([Inst::Jump(0x100), Inst::Jump(-5), Inst::Call(0x1000)]);
    out.extend(CONDS.iter().map(|c| Inst::Branch(c.0, 0x20)));
    out
}

#[test]
fn decoding_undoes_encoding() {
    for i in all() {
        let mut bytes = i.encode();
        let n = bytes.len();
        bytes.extend([0x90; 3]);
        assert_eq!(Inst::decode(&bytes), Some((i, n)), "{bytes:x?}");
        assert_eq!(Inst::decode(&bytes[..n - 1]).filter(|d| d.0 == i), None);
    }
}

#[test]
fn nothing_unknown_is_decoded() {
    let mut r = Random::new(2);
    for _ in 0..200_000 {
        let mut bytes = r.number().to_le_bytes().to_vec();
        bytes.extend(r.number().to_le_bytes());
        if let Some((i, n)) = Inst::decode(&bytes) {
            assert_eq!(i.encode(), bytes[..n]);
        }
    }
    // A longer encoding of something known, and an instruction that is not used.
    assert_eq!(Inst::decode(&[0x48, 0x8b, 0x85, 0xf8, 0xff, 0xff, 0xff, 0]), None);
    assert_eq!(Inst::decode(&[0x90, 0x90]), None);
}

#[test]
fn another_disassembler_agrees() {
    let all = all();
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/tests");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("all.bin");
    std::fs::write(&file, all.iter().flat_map(Inst::encode).collect::<Vec<u8>>()).unwrap();
    let out = Command::new("objdump").args(["-D", "-w", "-b", "binary", "-m", "i386:x86-64", "-M", "intel"]).arg(&file).output().expect("objdump is needed for this test");
    let text = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = text.lines().filter(|l| l.contains(":\t")).collect();
    assert_eq!(lines.len(), all.len());
    let mut end = 0;
    for (line, i) in lines.iter().zip(&all) {
        end += i.encode().len() as i64;
        let theirs = line.split('\t').nth(2).unwrap().split('#').next().unwrap();
        let theirs = theirs.split_whitespace().collect::<Vec<_>>().join(" ").replace("es:", "").replace("ds:", "");
        // They show where a jump leads.
        let ours = match *i {
            Inst::Jump(n) | Inst::Call(n) | Inst::Branch(_, n) => {
                let text = i.to_string();
                format!("{} {:#x}", text.split(' ').next().unwrap(), end + i64::from(n))
            }
            _ => i.to_string(),
        };
        assert_eq!(ours, theirs, "{line}");
    }
}

/// Another disassembler has to see just these instructions in what stands for one operation.
#[test]
fn rows_for_floats_are_what_they_seem() {
    use crate::float::{ALL, FloatOp::*};
    let all: Vec<(Inst, Vec<u8>)> = ALL.into_iter().flat_map(|op| [(op, true), (op, false)]).filter_map(|(op, wide)| Some((Inst::Float(op, wide), float::encode(op, wide)?))).collect();
    assert_eq!(all.len(), 24);
    for (i, bytes) in &all {
        assert_eq!(Inst::decode(bytes), Some((*i, bytes.len())));
        // So the order in which they are looked for does not matter.
        assert!(all.iter().all(|(j, other)| i == j || !bytes.starts_with(other)), "{i:?}");
        for n in 0..bytes.len() {
            assert_eq!(Inst::decode(&bytes[..n]).filter(|d| d.0 == *i), None);
        }
    }
    let shown = |op, wide: bool| {
        let file = format!("{}/target/tests/float{op:?}{wide}", env!("CARGO_MANIFEST_DIR"));
        std::fs::create_dir_all(format!("{}/target/tests", env!("CARGO_MANIFEST_DIR"))).unwrap();
        std::fs::write(&file, float::encode(op, wide).unwrap()).unwrap();
        let out = Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn", &file]).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let lines = text.lines().filter_map(|l| l.split_once(":\t")).map(|(at, what)| format!("{}: {}", at.trim(), what.split_whitespace().collect::<Vec<_>>().join(" ")));
        lines.collect::<Vec<_>>().join("; ")
    };
    assert_eq!(shown(Sub, true), "0: movq xmm0,rax; 5: movq xmm1,rcx; a: subsd xmm0,xmm1; e: movq rax,xmm0");
    assert_eq!(shown(Div, false), "0: movd xmm0,eax; 4: movd xmm1,ecx; 8: divss xmm0,xmm1; c: movd eax,xmm0");
    assert_eq!(shown(AtMost, true), "0: movq xmm0,rax; 5: movq xmm1,rcx; a: cmplesd xmm0,xmm1; f: movq rax,xmm0; 14: and eax,0x1");
    assert_eq!(shown(Less, false), "0: movd xmm0,eax; 4: movd xmm1,ecx; 8: cmpltss xmm0,xmm1; d: movd eax,xmm0; 11: and eax,0x1");
    assert_eq!(shown(Convert, true), "0: movd xmm0,eax; 4: cvtss2sd xmm0,xmm0; 8: movq rax,xmm0");
    assert_eq!(shown(Convert, false), "0: movq xmm0,rax; 5: cvtsd2ss xmm0,xmm0; 9: movd eax,xmm0");
    assert_eq!(
        shown(FromUnsigned, true),
        "0: test rax,rax; 3: js 0xc; 5: cvtsi2sd xmm0,rax; a: jmp 0x21; c: mov rcx,rax; f: shr rax,1; 12: and ecx,0x1; 15: or rax,rcx; 18: cvtsi2sd xmm0,rax; 1d: addsd xmm0,xmm0; 21: movq rax,xmm0"
    );
}
