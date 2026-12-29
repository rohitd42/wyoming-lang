//! Compares functions in Wyoming with the same ones in Rust, through proof-compiler.

use proof_compiler::equiv::{Options, Side, Verdict};
use proof_compiler::languages::Languages;
use proof_compiler::parser::parse_module;
use proof_compiler::suite::{check_all, shared_functions};
use std::path::Path;
use std::time::Duration;

fn compare(name: &str, function: &str) -> Verdict {
    let file = |ext: &str| Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("examples/{name}.{ext}"));
    let text = std::fs::read_to_string(file("wyo")).unwrap();
    let mut wyoming = parse_module(&wyoming::driver::llvm(&text).unwrap()).unwrap();
    wyoming.aborting_calls = vec!["abort".into()];
    let rust = Languages::load(None).unwrap().compile(&file("rs"), "2").unwrap();
    let pair = shared_functions(&wyoming, &rust.module).into_iter().find(|p| p.0 == function).expect("both have this function");
    let sides = (Side { label: "wyoming", module: &wyoming, function: "", library: None }, Side { label: "rust", module: &rust.module, function: "", library: None });
    let options = Options { timeout: Duration::from_secs(20), ..Options::default() };
    let r = check_all(sides.0, sides.1, &[pair], &options).remove(0);
    eprintln!("{function}: {r:#?}");
    r.verdict
}

/// Rust turns this loop into one that works on many elements at once.
#[test]
fn counting_is_the_same_in_rust() {
    assert_eq!(compare("count", "count_above"), Verdict::Proved);
}
#[test]
fn gcd_is_the_same_in_rust() {
    assert_eq!(compare("numbers", "gcd"), Verdict::Proved);
}
#[test]
fn saturating_is_the_same_in_rust() {
    assert_eq!(compare("numbers", "saturating_mul"), Verdict::Proved);
}
#[test]
fn halfway_differs_where_the_contract_forbids_it() {
    let Verdict::Different(c) = compare("numbers", "middle") else { panic!() };
    // With a <= b, as the contract asks, both agree.
    let input: Vec<u64> = c.inputs.iter().map(|(_, v)| v.split(' ').next().unwrap().parse().unwrap()).collect();
    assert!(input[0] > input[1], "{c:?}");
}
/// Rust compiles this to code that compares many bytes at once.
#[test]
fn unsafe_code_is_the_same_in_rust() {
    assert_eq!(compare("unchecked", "same_bytes"), Verdict::Proved);
}
