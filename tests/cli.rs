//! Runs the finished program.

use std::path::PathBuf;
use std::process::Command;

fn dir(test: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Exit code and output.
fn wyo(args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_wyo")).current_dir(env!("CARGO_MANIFEST_DIR")).args(args).output().unwrap();
    (out.status.code().unwrap(), String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
}

/// Builds an example, runs it, and compares with the interpreter.
fn example(name: &str, expected: &str) {
    let (file, exe) = (format!("examples/{name}.wyo"), dir("examples").join(name));
    let (code, text) = wyo(&["build", &file, "-o", exe.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    let out = Command::new(&exe).output().unwrap();
    assert_eq!((String::from_utf8_lossy(&out.stdout).as_ref(), out.status.code()), (expected, Some(0)));
    assert_eq!(wyo(&["run", &file]), (0, expected.into()));
}

#[test]
fn hello() {
    example("hello", "hello from wyoming, 2026\n");
}
#[test]
fn count() {
    example("count", "3 readings are above the limit\n");
}
#[test]
fn search() {
    example("search", "found\n");
}
#[test]
fn words() {
    example("words", "a\nsmall\nlanguage\nfor\nthe\nhigh\nplains\n");
}
/// Runs a program with this input, and gives its exit code and output.
fn with_input(run: &mut Command, input: &[u8]) -> (Option<i32>, Vec<u8>) {
    use std::io::Write;
    let mut child = run.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().unwrap();
    let mut to = child.stdin.take().unwrap();
    let input = input.to_vec();
    let writer = std::thread::spawn(move || to.write_all(&input));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    (out.status.code(), out.stdout)
}
#[test]
fn upper() {
    let exe = dir("examples").join("upper");
    let (code, text) = wyo(&["build", "examples/upper.wyo", "-o", exe.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    // Larger than its buffer and than a pipe.
    for size in [0, 1, 4096, 300_001] {
        let text: Vec<u8> = (0..size).map(|i| (i * 7 % 251) as u8).collect();
        let expected = (Some(0), text.to_ascii_uppercase());
        assert_eq!(with_input(&mut Command::new(&exe), &text), expected);
        if size < 10_000 {
            assert_eq!(with_input(Command::new(env!("CARGO_BIN_EXE_wyo")).args(["run", "examples/upper.wyo"]).current_dir(env!("CARGO_MANIFEST_DIR")), &text), expected);
        }
    }
    // Nothing can be read from a folder, and that is not the same as the end.
    let out = Command::new(&exe).stdin(std::fs::File::open("/").unwrap()).output().unwrap();
    assert_eq!((out.status.code(), out.stdout.len()), (Some(74), 0));
}
#[test]
fn list() {
    example("list", "4 3 2 1 0 \n0 1 2 3 4 \n");
}
#[test]
fn tac() {
    let exe = dir("examples").join("tac");
    let (code, text) = wyo(&["build", "examples/tac.wyo", "-o", exe.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    // Up to some megabytes, which takes large blocks.
    for lines in [0, 1, 3, 1000, 200_000] {
        let all: Vec<String> = (0..lines).map(|i| format!("{}\n", i * 37 % 1001)).collect();
        let expected: String = all.iter().rev().cloned().collect();
        assert_eq!(with_input(&mut Command::new(&exe), all.concat().as_bytes()), (Some(0), expected.into_bytes()));
    }
}
#[test]
fn sort() {
    example("sort", "11234569\n");
}

/// Builds a program that has to be refused, and gives the reason.
fn refused(name: &str, text: &str, more: &[&str]) -> String {
    let d = dir("refused");
    let (file, exe) = (d.join(format!("{name}.wyo")), d.join(name));
    std::fs::write(&file, text).unwrap();
    let _ = std::fs::remove_file(&exe);
    let (code, text) = wyo(&[&["build", file.to_str().unwrap(), "-o", exe.to_str().unwrap(), "--limit", "2"], more].concat());
    assert_ne!(code, 0, "{text}");
    assert!(!exe.exists());
    text
}

#[test]
fn a_changed_program_is_no_longer_proven() {
    // Each change makes the example wrong, or its proof.
    let changes = [
        ("sort", "if s[j] < s[least]", "if s[j] > s[least]"),
        ("sort", "swap(s, i, least)", "swap(s, i, i)"),
        ("count", "if readings[i] > limit", "if readings[i] >= limit"),
        ("count", "count += 1", "count += 2"),
        ("search", "lo = mid + 1", "lo = mid"),
        ("hello", "decimal(2026)", "decimal(2027)"),
        ("hello", "if n >= 10", "if n > 10"),
        ("numbers", "a + (b - a) / 2", "(a + b) / 2"),
    ];
    std::thread::scope(|s| {
        for (k, (name, old, new)) in changes.into_iter().enumerate() {
            s.spawn(move || {
                let text = std::fs::read_to_string(format!("{}/examples/{name}.wyo", env!("CARGO_MANIFEST_DIR"))).unwrap();
                assert!(text.contains(old), "{name}: {old}");
                let why = refused(&format!("{name}{k}"), &text.replacen(old, new, 1), &[]);
                assert!(why.contains("cannot prove"), "{name}: {new}: {why}");
            });
        }
    });
}

/// Programs that promise something false or break a rule. The first line says why each is
/// refused.
#[test]
fn false_programs_are_refused() {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/refused");
    let files: Vec<PathBuf> = std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()).collect();
    assert!(files.len() >= 30);
    std::thread::scope(|s| {
        for part in files.chunks(files.len().div_ceil(6)) {
            s.spawn(move || {
                for f in part {
                    let text = std::fs::read_to_string(f).unwrap();
                    let expected = text.lines().next().unwrap().strip_prefix("// refused: ").unwrap();
                    let why = refused(f.file_stem().unwrap().to_str().unwrap(), &text, &[]);
                    assert!(why.contains(expected), "{f:?}: {why}");
                }
            });
        }
    });
}

#[test]
fn what_cannot_be_an_executable() {
    assert!(refused("nothing", "fn f() {}", &[]).contains("needs a function 'main'"));
    assert!(refused("needy", "fn main() requires { 1 == 2 } ensures { 1 == 2 } {}", &[]).contains("requires nothing"));
    assert!(refused("large", "fn main() { let a = [0u8; 1000000]; }", &[]).contains("at most"));
    assert!(refused("async", "async fn main() {}", &["--unproved"]).contains("'main' cannot be async"));
}

#[test]
fn a_panic_ends_the_program() {
    let d = dir("panic");
    let (file, exe) = (d.join("p.wyo"), d.join("p"));
    std::fs::write(&file, "#![dialect(Rust)]\nfn at(s: &[u8], i: usize) -> u8 { s[i] }\n#[io] fn main() { print!(\"a\"); let s = [1u8, 2]; if at(&s, 2) == 0 { print!(\"b\"); } }").unwrap();
    assert_eq!(wyo(&["build", file.to_str().unwrap(), "-o", exe.to_str().unwrap()]).0, 0);
    let out = Command::new(&exe).output().unwrap();
    assert_eq!((out.stdout.as_slice(), out.status.code()), (&b"a"[..], Some(101)));
    assert_eq!(out.stderr, b"the program panicked\n");
    // A full disk is no silent success.
    if let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") {
        assert_eq!(Command::new(&exe).stdout(full).status().unwrap().code(), Some(74));
    }
}

#[test]
fn mistakes_in_the_command() {
    assert_eq!(wyo(&["check"]).0, 2);
    assert_eq!(wyo(&["check", "missing.wyo"]).0, 2);
    assert!(wyo(&["walk", "examples/hello.wyo"]).1.contains("unknown command"));
    assert!(wyo(&["--fast"]).1.contains("unknown option"));
    assert_eq!(wyo(&["help"]).0, 0);
}
