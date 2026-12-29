use super::*;
use crate::driver::module;

fn code(text: &str) -> Vec<String> {
    let p = module(text).unwrap().program;
    let show = |i: Item| if let Item::Inst(i) = i { i.to_string() } else { format!("{i:?}") };
    function(&p, 0).unwrap().items.into_iter().map(show).collect()
}

#[test]
fn a_small_loop_stays_in_registers() {
    let all = code("fn sum(n: u64) -> u64 { let mut s: u64 = 0; let mut i: u64 = 0; while i < n { s = s.wrapping_add(i % 8); i = i + 1; } s }\nfn main() {}");
    let memory: Vec<&String> = all.iter().filter(|i| i.contains("PTR")).collect();
    assert!(memory.is_empty(), "{memory:?}");
    assert!(!all.iter().any(|i| i.starts_with("div") || i.starts_with("set")), "{all:#?}");
    assert!(all.len() < 30, "{all:#?}");
}

#[test]
fn moves_happen_all_at_once() {
    let all = code("fn f(a: u64, b: u64, c: u64) -> u64 { if a == 0 { return b; } f(b, c, a) }\nfn main() {}");
    // Three registers go round, so a fourth one has to help.
    assert!(all.iter().filter(|i| i.starts_with("mov ") && !i.contains("rsp") && !i.contains("rbp")).count() <= 8, "{all:#?}");
}
