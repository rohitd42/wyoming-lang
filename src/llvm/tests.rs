use super::*;
use crate::driver::module;
use crate::interp::Machine;
use std::process::Command;

/// Compiles LLVM IR with clang and runs it. Gives what it printed, and whether it ended
/// normally.
fn run(name: &str, text: &str) -> (Vec<u8>, bool) {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/tests");
    std::fs::create_dir_all(&dir).unwrap();
    let (ll, exe) = (dir.join(format!("{name}.ll")), dir.join(name));
    std::fs::write(&ll, text).unwrap();
    let out = Command::new("clang").args(["-w", "-O1", "-o"]).args([&exe, &ll]).output().expect("clang is needed for this test");
    assert!(out.status.success(), "{}\n{text}", String::from_utf8_lossy(&out.stderr));
    let out = Command::new(&exe).output().unwrap();
    (out.stdout, out.status.success())
}

/// Runs `main` in the interpreter and after translation.
fn agrees(name: &str, text: &str) -> Vec<u8> {
    let m = module(text).unwrap();
    let main = m.program.functions.iter().position(|f| f.name == "main").unwrap();
    let mut machine = Machine::new(&m.program, 10_000_000);
    let result = machine.call(main, vec![]);
    // C wants a number from main, and would lose text that waits when a program panics.
    let ir = program(&m.program, Names::Numbered)
        + &format!("declare i32 @setvbuf(ptr, ptr, i32, i64)\ndefine i32 @main() {{\n  %s = load ptr, ptr @stdout\n  call i32 @setvbuf(ptr %s, ptr null, i32 2, i64 0)\n  call void @{}()\n  ret i32 0\n}}\n", Names::Numbered.of(&m.program, main));
    let (printed, ok) = run(name, &ir);
    assert_eq!((result.is_ok(), String::from_utf8_lossy(&machine.output)), (ok, String::from_utf8_lossy(&printed)), "{result:?}\n{ir}");
    printed
}

#[test]
fn runs_like_the_interpreter() {
    assert_eq!(agrees("features", include_str!("../../tests/features.wyo")), include_bytes!("../../tests/features.txt"));
}
