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
