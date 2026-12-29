use super::*;
use crate::codegen;
use crate::driver::module;
use crate::interp::{Machine, Stop, tests::expression};
use crate::mir::Program;
use crate::random::Random;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

pub fn compile(p: &Program) -> Executable {
    let codes: Vec<Code> = (0..p.functions.len()).map(|i| codegen::function(p, i).unwrap()).collect();
    executable(&codes, p.functions.iter().position(|f| f.name == "main").unwrap())
}

/// Runs a finished file. Gives what it printed and its exit code.
pub fn run(name: &str, file: &[u8]) -> (Vec<u8>, Option<i32>) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/tests").join(name);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, file).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    // Another thread that starts a program right now may still hold the file open.
    let out = loop {
        match Command::new(&path).output() {
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
            r => break r.unwrap(),
        }
    };
    (out.stdout, out.status.code())
}

/// Runs `main` in the interpreter and as machine code.
pub fn agrees(name: &str, text: &str) -> Vec<u8> {
    let m = module(text).unwrap();
    let main = m.program.functions.iter().position(|f| f.name == "main").unwrap();
    let mut machine = Machine::new(&m.program, 10_000_000);
    let code = match machine.call(main, vec![]) {
        Ok(_) => 0,
        Err(Stop::Panic) => PANICKED as i32,
        Err(e) => panic!("{e:?}"),
    };
    let (printed, ended) = run(name, &compile(&m.program).file);
    assert_eq!((String::from_utf8_lossy(&printed), ended), (String::from_utf8_lossy(&machine.output), Some(code)));
    printed
}

#[test]
fn executables_run_like_the_interpreter() {
    assert_eq!(agrees("native", include_str!("../../tests/features.wyo")), include_bytes!("../../tests/features.txt"));
}

#[test]
fn contents_follow_the_header() {
    let m = module("#[io] fn main() { print!(\"hello\\n\"); }").unwrap();
    let e = compile(&m.program);
    let (at, n) = e.constants[0][0];
    assert_eq!(&contents(&e.file, at, false).unwrap()[..n as usize], b"hello\n");
    assert!(contents(&e.file, at, true).is_none());
    assert!(contents(&e.file, e.functions[0].0, true).is_some() && contents(&e.file, e.functions[0].0, false).is_none());
    assert!(contents(&e.file, BASE, true).is_none());
}

/// Random arithmetic of every width, on small and extreme numbers.
#[test]
fn random_programs_run_like_the_interpreter() {
    let shared = include_str!("../../tests/features.wyo");
    let show = &shared[shared.find("#[io]\nfn digits").unwrap()..shared.find("fn swap").unwrap()];
    let mut r = Random::new(21);
    for round in 0..12 {
        let mut text = format!("#![dialect(Rust)]\n{show}");
        let mut calls = String::new();
        for k in 0..12 {
            let ty = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"][r.below(8)];
            let t = crate::mir::IntTy::named(ty).unwrap();
            let e = expression(&mut r, 3, &["a", "b", "c"]);
            let wrap = ["wrapping_add", "wrapping_sub", "wrapping_mul"][r.below(3)];
            text += &format!("fn f{k}(a: {ty}, b: {ty}) -> {ty} {{ let c: {ty} = a.{wrap}(b); let d: {ty} = {e}; d }}\n");
            let mut number = || match r.below(3) {
                0 => t.min() + r.below(3) as i128,
                1 => t.max() - r.below(3) as i128,
                _ => r.below(20) as i128,
            };
            for _ in 0..3 {
                calls += &format!("    show(f{k}({}, {}) as i64);\n", number(), number());
            }
        }
        // Most of these would end at the first overflow, so each call is tried by itself.
        let tried = calls.lines().filter(|c| {
            let m = module(&format!("{text}#[io] fn main() {{ {c} }}")).unwrap();
            let main = m.program.functions.iter().position(|f| f.name == "main").unwrap();
            Machine::new(&m.program, 100_000).call(main, vec![]).is_ok()
        });
        let tried: Vec<&str> = tried.collect();
        assert!(tried.len() >= 3, "round {round}");
        agrees(&format!("random{round}"), &format!("{text}#[io]\nfn main() {{\n{}\n}}\n", tried.join("\n")));
        // And one that panics, if there is one.
        if let Some(c) = calls.lines().find(|c| !tried.contains(c)) {
            agrees(&format!("panics{round}"), &format!("{text}#[io]\nfn main() {{ print!(\"x\"); {c} }}\n"));
        }
    }
}

/// Blocks of many sizes that come and go. If two of them overlapped, or lost something when
/// they grew, the sums would differ.
#[test]
fn memory_is_not_shared() {
    let features = include_str!("../../tests/features.wyo");
    let show = &features[features.find("#[io]\nfn digits").unwrap()..features.find("fn swap").unwrap()];
    for (k, (of, one, sum)) in [
        ("u8", "n as u8", "x as u64"),
        ("[u16; 3]", "[n as u16; 3]", "(x[0] as u64) + (x[2] as u64)"),
        ("[u64; 25]", "[n; 25]", "x[0] ^ x[13] ^ x[24]"),
    ].into_iter().enumerate() {
        agrees(&format!("memory{k}"), &format!("#![dialect(Rust)]
            {show}
            fn next(seed: &mut u64) -> u64 {{ *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *seed >> 33 }}
            fn sum(all: &[Vec<{of}>]) -> u64 {{
                let mut total = 0u64;
                for i in 0..all.len() {{ for j in 0..all[i].len() {{ let x = all[i][j]; total = total.wrapping_mul(31).wrapping_add({sum}); }} }}
                total
            }}
            #[io]
            fn main() {{
                let mut seed = {k}u64;
                let mut all: Vec<Vec<{of}>> = Vec::new();
                let mut boxes: Vec<Box<{of}>> = Vec::new();
                for round in 0..400u32 {{
                    let what = next(&mut seed) % 5;
                    let n = next(&mut seed);
                    if what < 2 || all.len() == 0 {{
                        all.push(Vec::new());
                    }} else if what == 2 {{
                        drop(all.remove_last());
                    }} else {{
                        let i = (n as usize) % all.len();
                        let many = next(&mut seed) % 60;
                        for m in 0..many {{ let n = n ^ m; all[i].push({one}); }}
                        if n % 7 == 0 {{ let old = replace(&mut all[i], Vec::new()); drop(old); }}
                    }}
                    if what % 2 == 0 {{ boxes.push(Box::new({one})); }} else if boxes.len() > 0 {{ let x = *boxes.remove_last(); seed ^= {sum}; }}
                    if round % 40 == 0 {{ show((sum(&all) >> 1) as i64); }}
                }}
                while all.len() > 0 {{ drop(all.remove_last()); }}
                while boxes.len() > 0 {{ drop(boxes.remove_last()); }}
                drop(all); drop(boxes);
                show((seed >> 1) as i64);
            }}"));
    }
}

/// Runs with little memory.
fn run_small(name: &str, text: &str) -> (String, Option<i32>) {
    let m = module(text).unwrap();
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/tests").join(name);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, compile(&m.program).file).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    let out = Command::new("sh").args(["-c", "ulimit -v 40000; exec \"$0\""]).arg(&path).output().unwrap();
    (String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr), out.status.code())
}
#[test]
fn memory_is_used_again() {
    // Hundreds of megabytes in total, from small and from large blocks.
    let text = "#![dialect(Rust)]
        #[io]
        fn main() {
            for i in 0..100000u32 { let b = Box::new([i; 300]); drop(b); }
            for i in 0..40u32 { let mut v: Vec<u64> = Vec::new(); for k in 0..600000u64 { v.push(k); } drop(v); }
            print!(\"done\");
        }";
    assert_eq!(run_small("again", text), ("done".into(), Some(0)));
}
#[test]
fn no_memory_ends_the_program() {
    for (k, one) in ["[1u8; 100]", "[1u64; 20000]"].iter().enumerate() {
        let of = if k == 0 { "[u8; 100]" } else { "[u64; 20000]" };
        let text = format!("#![dialect(Rust)] #[io] fn main() {{ print!(\"go \"); let mut v: Vec<Box<{of}>> = Vec::new(); while v.len() < 100000000 {{ v.push(Box::new({one})); }} while v.len() > 0 {{ drop(v.remove_last()); }} drop(v); }}");
        assert_eq!(run_small(&format!("full{k}"), &text), ("go there is no memory left\n".into(), Some(71)));
    }
}

/// Every operation on floats, on numbers where it is easy to be wrong. Here the processor
/// itself is the judge of the interpreter.
#[test]
fn floats_are_the_same_down_to_the_bits() {
    let features = include_str!("../../tests/features.wyo");
    let show = &features[features.find("#[io]\nfn digits").unwrap()..features.find("fn swap").unwrap()];
    for (k, f) in ["f64", "f32"].into_iter().enumerate() {
        let (mut r, int) = (Random::new(31 + k as u64), if f == "f64" { "u64" } else { "u32" });
        let list = |r: &mut Random| (0..160).map(|_| crate::float::some(r, f == "f64").to_string()).collect::<Vec<_>>().join(", ");
        let numbers: Vec<String> = (0..160).map(|_| (r.number() >> r.below(64)).to_string()).collect();
        let other = if f == "f64" { "f32" } else { "f64" };
        agrees(&format!("floats{k}"), &format!("#![dialect(Rust)]
            {show}
            fn mix(seed: u64, x: u64) -> u64 {{ (seed ^ x).wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(seed >> 29) }}
            #[io]
            fn one(k: usize, x: {f}, y: {f}, n: u64) {{
                let mut s = 0u64;
                s = mix(s, (x + y).to_bits() as u64); s = mix(s, (x - y).to_bits() as u64);
                s = mix(s, (x * y).to_bits() as u64); s = mix(s, (x / y).to_bits() as u64);
                s = mix(s, x.sqrt().to_bits() as u64); s = mix(s, (-x).to_bits() as u64); s = mix(s, y.abs().to_bits() as u64);
                s = mix(s, (x as {other}).to_bits() as u64);
                if x < y {{ s = mix(s, 1); }} if x <= y {{ s = mix(s, 2); }} if x == y {{ s = mix(s, 3); }}
                if x > y {{ s = mix(s, 4); }} if x >= y {{ s = mix(s, 5); }} if x != y {{ s = mix(s, 6); }} if x.is_nan() {{ s = mix(s, 7); }}
                show((s >> 1) as i64);
                show(x as i64); show((x as u64 >> 1) as i64); show(((x as u64) & 1) as i64); show(x as isize as i64);
                show(x as i32 as i64); show(x as u32 as i64); show(x as i16 as i64); show(x as u16 as i64); show(x as i8 as i64); show(x as u8 as i64);
                show(((n as {f}).to_bits() as u64 >> 1) as i64); show(((n as i64 as {f}).to_bits() as u64 >> 1) as i64); show(((n as i32 as {f}).to_bits() as u64 >> 1) as i64);
                show(({f}::from_bits(n as {int}).to_bits() as u64 >> 1) as i64);
            }}
            #[io]
            fn main() {{
                let a: [{int}; 160] = [{}]; let b: [{int}; 160] = [{}]; let n: [u64; 160] = [{}];
                for i in 0..160usize {{ one(i, {f}::from_bits(a[i]), {f}::from_bits(b[i]), n[i]); }}
            }}", list(&mut r), list(&mut r), numbers.join(", ")));
    }
}
