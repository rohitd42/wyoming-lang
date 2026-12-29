//! What the documentation shows has to work.

use wyoming::driver::{Options, check, with_stack};

fn all_proven(file: &str) {
    let text = std::fs::read_to_string(format!("{}/{file}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let blocks: Vec<&str> = text.split("```rust\n").skip(1).map(|b| b.split("```").next().unwrap()).filter(|b| b.contains("fn ")).collect();
    assert!(!blocks.is_empty());
    for b in blocks {
        let report = with_stack(|| check(b, Options::default())).unwrap().unwrap_or_else(|e| panic!("{e} in\n{b}"));
        assert!(report.failures.is_empty() && report.proven > 0, "{:#?}\n{b}", report.failures);
    }
}

#[test]
fn readme() {
    all_proven("README.md");
}
#[test]
fn language() {
    all_proven("docs/language.md");
}
