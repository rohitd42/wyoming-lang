use super::*;
use crate::{borrow, lower::lower, prover, syntax::parser::parse};
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(3);

/// What of a file could not be proven.
fn run(text: &str) -> Res<Vec<String>> {
    reset();
    let m = lower(&parse(text)?)?;
    let mut specs = Specs::new(&m);
    specs.define_all(&mut |g| prover::find(g, LIMIT).ok())?;
    let mut out = vec![];
    specs.lemmas(&mut out)?;
    for (i, f) in m.program.functions.iter().enumerate() {
        promises(&m.program, f)?;
        let c = borrow::solve(&m.program, f)?;
        borrow::check(&m.program, f, &c)?;
        out.extend(goals(&specs, i, &c)?);
    }
    Ok(out.into_iter().filter(|o| prover::prove(&o.goal, LIMIT).is_err()).map(|o| format!("{} in line {}", o.what, o.line)).collect())
}
#[track_caller]
fn yes(text: &str) {
    let left = run(text).unwrap_or_else(|e| panic!("{e}"));
    assert!(left.is_empty(), "{left:?}");
}
#[track_caller]
fn no(text: &str, why: &str) {
    match run(text) {
        Err(e) => assert!(e.to_string().contains(why), "{e}"),
        Ok(left) => assert!(left.iter().any(|l| l.contains(why)), "{left:?}"),
    }
}

#[test]
fn operators_have_to_work() {
    yes("fn f(a: u8, b: u8) -> u8 requires { a + b <= 255 } { a + b }");
    no("fn f(a: u8, b: u8) -> u8 { a + b }", "addition does not overflow");
    no("fn f(a: i32) -> i32 { -a }", "subtraction");
    no("fn f(a: i32, b: i32) -> i32 requires { b != 0 } { a / b }", "division");
    yes("fn f(a: i32, b: i32) -> i32 requires { b > 0 } ensures { a >= 0 ==> result == a / b, a == -7 && b == 2 ==> result == -3 } { a / b }");
    no("fn f(a: u8, n: u32) -> u8 { a >> n }", "shift");
    yes("fn f(a: u8) -> u8 ensures { result == a / 4 } { a >> 2 }");
    yes("fn f(a: u32) -> u8 ensures { a < 256 ==> result == a } { a as u8 }");
    no("fn f(a: u32) -> u8 ensures { result == a } { a as u8 }", "ensures");
    no("fn f(s: &[u8], i: usize) -> u8 { s[i] }", "index");
    no("fn f(s: &[u8], i: usize) -> &[u8] { &s[i..] }", "range");
    yes("#![dialect(Rust)] fn f(s: &[u8], i: usize) -> u8 { s[i] + 1 }");
    no("#![dialect(Rust)] #[never_panics] fn f(s: &[u8], i: usize) -> u8 { s[i] }", "never panics");
}

#[test]
fn borrows_give_their_final_value_back() {
    yes("fn f() -> u8 ensures { result == 7 } { let mut x = 1u8; let r = &mut x; *r = 5; *r += 2; x }");
    no("fn f() -> u8 ensures { result == 5 } { let mut x = 1u8; let r = &mut x; *r = 5; *r += 2; x }", "ensures");
    yes("fn f(x: &mut u8) requires { x < 9 } ensures { x.new == x.old + 1 } { *x += 1; }");
    yes("fn inc(x: &mut u8) requires { x < 9 } ensures { x.new == x.old + 1 } { *x += 1; }
        fn f() -> u8 ensures { result == 3 } { let mut a = 1; inc(&mut a); inc(&mut a); a }");
    yes("fn f(c: bool) -> u8 ensures { result == 3 } { let mut a = 1; let mut b = 2; { let r = if c { &mut a } else { &mut b }; *r = 3; } if c { a } else { b } }");
    // The caller learns what happens through a returned reference.
    yes("fn at(s: &mut [u8], i: usize) -> &mut u8 requires { i < len(s) } ensures { result.now == s.old[i], s.new == update(s.old, i, result.new) } { &mut s[i] }
        fn f(s: &mut [u8]) requires { len(s) == 3 } ensures { s.new == update(s.old, 1, 9) } { let r = at(s, 1); *r = 9; }");
    yes("fn f(s: &mut [u8]) requires { len(s) == 4 } ensures { s.new[1] == s.old[1], s.new[2] == 8 } { let t = &mut s[2..]; t[0] = 8; }");
}

const COUNT: &str = "spec fn above(s: Seq<int>, limit: int) -> int decreases { len(s) } { if len(s) == 0 { 0 } else { (if s[0] > limit { 1 } else { 0 }) + above(s[1..], limit) } }\n";

#[test]
fn loops_need_invariants() {
    let count = |inv: &str, step: &str| format!("{COUNT} #[total] fn count(s: &[u8], limit: u8) -> usize ensures {{ result == above(s, limit) }} {{
        let mut n = 0; let mut i = 0;
        while i < s.len() invariant {{ {inv} }} decreases {{ len(s) - i }} {{ if s[i] > limit {{ n += 1; }} {step} }}
        n }}");
    yes(&count("i <= len(s), n <= i, n + above(s[i..], limit) == above(s, limit)", "i += 1;"));
    no(&count("i <= len(s), n + above(s[i..], limit) == above(s, limit)", "i += 1;"), "addition");
    no(&count("i <= len(s), n <= i", "i += 1;"), "ensures");
    no(&count("i <= len(s), n <= i, n + above(s[i..], limit) == above(s, limit)", ""), "loop ends");
    no("#[total] fn f() { loop {} }", "needs a 'decreases'");
    yes("fn f() ensures { false } { loop {} }");
}

#[test]
fn for_loops_over_slices() {
    yes("#[total] fn fill(s: &mut [u8], x: u8) ensures { forall |k: int| 0 <= k && k < len(s.old) ==> s.new[k] == x } {
        for i in 0..s.len() invariant { forall |k: int| 0 <= k && k < i ==> s.now[k] == x } { s[i] = x; } }");
    no("fn fill(s: &mut [u8], x: u8) ensures { forall |k: int| 0 <= k && k < len(s.old) ==> s.new[k] == x } {
        for i in 1..s.len() invariant { forall |k: int| 0 <= k && k < i ==> s.now[k] == x } { s[i] = x; } }", "invariant before");
}

#[test]
fn calls_only_rely_on_contracts() {
    no("fn two() -> u8 { 2 } fn f() -> u8 ensures { result == 2 } { two() }", "ensures");
    no("fn g(x: u8) requires { x > 3 } {} fn f(x: u8) { g(x); }", "requires");
    yes("#[total] fn down(n: u32) -> u32 ensures { result == 0 } decreases { n } { if n == 0 { 0 } else { down(n - 1) } }");
    no("#[total] fn up(n: u32) -> u32 decreases { n } { if n == 9 { 0 } else { up(n) } }", "recursion");
    no("fn a() {} #[total] fn b() { a(); }", "which does not");
    no("fn a() { print!(\"hi\"); }", "#[io]");
    yes("#[io] fn hi() ensures { output.new == output.old ++ \"hi\" } { print!(\"hi\"); }
        #[io] fn f() ensures { output.new == output.old ++ \"hihi\" } { hi(); hi(); }");
}

#[test]
fn types_with_invariants_and_variants() {
    let range = "struct Range { lo: u32, hi: u32 } invariant { self.lo <= self.hi } impl Copy for Range {}\n";
    yes(&format!("{range} fn size(r: Range) -> u32 {{ r.hi - r.lo }} fn make(a: u32) -> Range requires {{ a < 100 }} {{ Range {{ lo: a, hi: a + 1 }} }}"));
    no(&format!("{range} fn make(a: u32) -> Range {{ Range {{ lo: a, hi: 5 }} }}"), "invariant of this value");
    let option = "enum Option<T> { None, Some(T) } impl<T> Copy for Option<T> {} impl<T> Drop for Option<T> {}\n";
    yes(&format!("{option} fn first(s: &[u8]) -> Option<u8> ensures {{ result is None ==> len(s) == 0, match result {{ Some(x) => x == s[0], None => true }} }} {{ if s.len() == 0 {{ Option::None }} else {{ Option::Some(s[0]) }} }}
        fn or(o: Option<u8>, d: u8) -> u8 ensures {{ o is None ==> result == d }} {{ match o {{ Some(x) => x, None => d }} }}"));
    yes(&format!("{option} fn bump(o: &mut Option<u8>) ensures {{ o.old is None ==> o.new is None }} {{ match o {{ Some(x) => {{ *x = 1; }} None => {{}} }} }}"));
}

#[test]
fn input_is_whatever_arrives() {
    yes("#[io] fn f(b: &mut [u8]) -> usize ensures { result <= len(b.old), input.new == input.old ++ b.new[0..result] } { read!(b) }");
    yes("#[io] fn f() -> u8 { let mut b = [7u8, 8]; let n = read!(&mut b); if n == 1 { proof { assert { b[1] == 8 } } } b[0] }");
    yes("#[io] fn f(b: &mut [u8]) ensures { len(b.new) == len(b.old) } { let n = read!(b); let m = read!(&mut b[n..]); }");
    no("#[io] fn f() { let mut b = [7u8, 8]; let n = read!(&mut b); proof { assert { b[0] == 7 } } }", "assert");
    no("#[io] fn f() { let mut b = [7u8, 8]; let n = read!(&mut b); proof { assert { n > 0 } } }", "assert");
    no("#[io] fn f() { let mut b = [7u8, 8]; let n = read!(&mut b); let m = read!(&mut b); proof { assert { n == m } } }", "assert");
    no("#[io] fn f() ensures { input.new == input.old } { let mut b = [0u8; 4]; let n = read!(&mut b); }", "ensures");
    no("fn f() { let mut b = [0u8; 4]; let n = read!(&mut b); }", "#[io]");
    // A loop forgets about it as well.
    no("#[io] fn f(k: u8) ensures { input.new == input.old } { let mut b = [0u8; 4]; for i in 0..k { let n = read!(&mut b); } }", "ensures");
}

#[test]
fn the_heap_holds_plain_values() {
    yes("fn f(x: u8) -> u8 ensures { result == x } { let b = Box::new(x); let y = *b; drop(b); y }");
    yes("fn f(b: &mut Box<u8>) ensures { b.new == 3 } { **b = 3; }");
    yes("fn f(v: &mut Vec<u8>, x: u8) ensures { v.new == v.old ++ [x] } { v.push(x); }");
    yes("fn f(v: &mut Vec<u8>) -> u8 requires { len(v) > 0 } ensures { v.old == v.new ++ [result] } { v.remove_last() }");
    no("fn f(v: &mut Vec<u8>) -> u8 { v.remove_last() }", "not empty");
    no("fn f(v: &Vec<u8>, i: usize) -> u8 { v[i] }", "index is in bounds");
    no("fn f(v: &mut Vec<u8>) ensures { v.new == v.old } { v.push(1); }", "ensures");
    yes("fn f(v: &mut Vec<u8>, i: usize) requires { i < len(v) } ensures { v.new == update(v.old, i, 7) } { v[i] = 7; }");
    // What is not Drop has to be used, wherever it is.
    yes("fn f(v: Vec<Box<u8>>) requires { len(v) == 0 } { drop(v); }");
    no("fn f(v: Vec<Box<u8>>) { drop(v); }", "forgotten");
    yes("fn f(a: &mut Box<u8>, b: Box<u8>) -> Box<u8> ensures { result == a.old, a.new == b } { replace(a, b) }");
}
#[test]
fn types_that_contain_themselves() {
    let list = "enum List { Empty, More(Box<Node>) } struct Node { value: u32, next: List }
        spec fn sum(l: List) -> int decreases { height(l) } { match l { Empty => 0, More(n) => n.value + sum(n.next) } }\n";
    // The elements of values from outside are in range, however deep they are.
    yes(&format!("{list} fn first(l: &List) -> u64 ensures {{ result < 5000000000 }} {{ match l {{ Empty => 0, More(n) => match &n.next {{ Empty => 0, More(m) => m.value as u64 }} }} }}"));
    let rest = "spec fn rest(l: List) -> List { match l { Empty => l, More(n) => n.next } }";
    yes(&format!("{list} {rest} lemma positive(l: List) ensures {{ 0 <= sum(l) }} decreases {{ height(l) }} {{ if l is More {{ positive(rest(l)); }} }}"));
    no(&format!("{list} #[total] fn f(l: &List) decreases {{ height(l) }} {{ f(l); }}"), "recursion");
    let tree = "struct Tree { kids: Vec<Tree>, name: u8 }\n";
    yes(&format!("{tree} #[total] fn depth(t: &Tree, i: usize) -> u8 decreases {{ height(t) }} {{ if i < t.kids.len() {{ depth(&t.kids[i], 0) }} else {{ t.name }} }}"));
    yes(&format!("{tree} spec fn leaves(t: Tree) -> bool decreases {{ height(t) }} {{ forall |i: int| 0 <= i && i < len(t.kids) ==> leaves(t.kids[i]) }}"));
    no(&format!("{tree} spec fn leaves(t: Tree) -> bool decreases {{ height(t) }} {{ forall |i: int| 0 <= i ==> leaves(t.kids[i]) }}"), "ends");
    // There would be no such value, and so anything could be proven about one.
    no("struct Loop { next: Box<Loop> }", "no value");
    no("enum Never {} fn f(v: Vec<Never>) { drop(v); }", "needs a variant");
}

#[test]
fn floats_are_known_by_what_made_them() {
    yes("fn f(a: f64, b: f64) -> f64 ensures { result == a * b + 1.5 } { let c = a * b; c + 1.5 }");
    yes("fn f(a: f32) -> f64 ensures { result == (a as f64) / 2.0 } { let b = a as f64; b / 2.0 }");
    yes("fn f(a: f64, b: f64) -> f64 ensures { a < b ==> result == a, !(a < b) ==> result == b } { if a < b { a } else { b } }");
    yes("fn f(a: f64) -> bool ensures { result == !(a >= 0.0) } { !(0.0 <= a) }");
    yes("fn f(a: f64) -> f64 ensures { result == -a } { -a }");
    yes("fn f(n: u8) -> f32 ensures { result == n as f32 } { n as f32 }");
    yes("fn f(a: f64) -> u8 ensures { result <= 255 } { a as u8 }");
    yes("fn f(a: f64) -> f64 ensures { result == sqrt(a) } { a.sqrt() }");
    yes("#[total] fn f(a: &[f64]) -> f64 { let mut s = 0.0; for i in 0..a.len() { s += a[i]; } s }");
    // Rounding, NaN and the two zeros: none of these hold.
    no("fn f(a: f64, b: f64) -> f64 ensures { result == b + a } { a + b }", "ensures");
    no("fn f(a: f64) -> f64 ensures { result == a } { a + 0.0 }", "ensures");
    no("fn f(a: f64) -> bool ensures { result } { a == a }", "ensures");
    no("fn f(a: f64, b: f64) ensures { a < b || b <= a } { }", "ensures");
    no("fn f(a: f64, b: f64) -> bool ensures { result == (a == b) } { a == b }", "ensures");
    no("fn f(a: f64) -> f32 { a }", "expected f32");
    no("fn f(a: f64) -> f64 { a + 1 }", "expected f64");
    no("fn f(a: f64) -> f64 { a % 2.0 }", "does not work on f64");
}

#[test]
fn unsafe_code_has_to_be_right() {
    for dialect in ["", "#![dialect(Rust)]\n"] {
        let (yes, no) = (|t: &str| yes(&format!("{dialect}{t}")), |t: &str, why: &str| no(&format!("{dialect}{t}"), why));
        yes("fn f(s: &[u8], i: usize) -> u8 requires { i < len(s) } ensures { result == s[i] } { unsafe { *s.get_unchecked(i) } }");
        yes("fn f(s: &mut [u8]) requires { len(s.old) > 3 } ensures { s.new[2] == 7 } { unsafe { *s.get_unchecked_mut(2) = 7; } }");
        yes("fn f(a: u8) -> u8 requires { a < 9 } ensures { result == a * 2 + 1 } { unsafe { a.unchecked_mul(2).unchecked_add(1) } }");
        yes("fn f(a: u8) -> u8 requires { a < 3 } ensures { result == a } { if a < 3 { a } else { unsafe { unreachable_unchecked() } } }");
        yes("unsafe fn f(a: u8) -> u8 requires { a > 0 } { a.unchecked_sub(1) } fn g() -> u8 { unsafe { f(4) } }");
        no("fn f(s: &[u8], i: usize) -> u8 { unsafe { *s.get_unchecked(i) } }", "in bounds");
        no("fn f(s: &mut [u8], i: usize) requires { i <= len(s.old) } { unsafe { *s.get_unchecked_mut(i) = 1; } }", "in bounds");
        no("fn f(a: u8) -> u8 { unsafe { a.unchecked_add(1) } }", "overflow");
        no("fn f(a: u8) { if a > 200 { unsafe { unreachable_unchecked() } } }", "does not get here");
        no("unsafe fn f(a: u8) -> u8 requires { a > 0 } { a.unchecked_sub(1) } fn g(a: u8) -> u8 { unsafe { f(a) } }", "requires");
    }
}
#[test]
fn awaiting_is_calling() {
    yes("#[total] async fn f(a: u8) -> u8 requires { a < 9 } ensures { result == a + 1 } { a + 1 }
         #[total] async fn g() -> u8 ensures { result == 3 } { let a = f(1).await; f(a).await }
         #[total] fn h() -> u8 ensures { result == 3 } { block_on(g()) }");
    no("async fn f(a: u8) -> u8 requires { a < 9 } { a } async fn g() -> u8 { f(9).await }", "requires");
}

#[test]
fn a_thread_gives_what_a_call_would() {
    const ADD: &str = "#[total] fn add(a: u32) -> u32 requires { a < 100 } ensures { result == a + 1 } { a + 1 }\n";
    let (yes, no) = (|t: &str| yes(&format!("{ADD}{t}")), |t: &str, why: &str| no(&format!("{ADD}{t}"), why));
    yes("#[total] fn f() -> u32 ensures { result == 9 } { let a = spawn(add, 3); let b = spawn(add, 4); a.join() + b.join() }");
    yes("fn f(h: Thread<u32>) -> u32 ensures { result == h } { h.join() }");
    yes("fn f() -> Thread<u32> ensures { result == 6 } { spawn(add, 5) }");
    yes("#[total] fn sum(n: u32) -> u64 requires { n < 90 } ensures { result <= 100 * n } decreases { n } { if n == 0 { 0 } else { let h = spawn(sum, n - 1); h.join() + 7 } }");
    yes("#[total] fn grow(v: Vec<u32>) -> Vec<u32> ensures { result == v ++ [7] } { let mut v = v; v.push(7); v }
         fn f() { let v: Vec<u32> = Vec::new(); let w = spawn(grow, v).join(); proof { assert { len(w) == 1 } } drop(w); }");
    no("fn f() { let h = spawn(add, 100); h.join(); }", "requires");
    no("fn f() -> u32 ensures { result == 5 } { spawn(add, 5).join() }", "ensures");
    no("#[total] fn f(n: u32) -> u32 decreases { n } { spawn(f, n).join() }", "recursion ends");
    no("#[total] fn f(n: u32) -> u32 { spawn(f, n).join() }", "need a 'decreases'");
    // Nobody could tell when it is done.
    no("fn f() { let h = spawn(add, 1); }", "has to be used");
}
