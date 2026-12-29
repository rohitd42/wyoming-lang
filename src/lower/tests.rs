use super::*;
use crate::syntax::parser::parse;

fn module(text: &str) -> Res<Module> {
    lower(&parse(text)?)
}
#[track_caller]
fn shows(text: &str, function: &str, parts: &[&str]) {
    let m = module(text).unwrap_or_else(|e| panic!("{e}"));
    let f = m.program.find(function).unwrap_or_else(|| panic!("no {function}"));
    let shown = m.program.show(f);
    for p in parts {
        assert!(shown.contains(p), "no '{p}' in\n{shown}");
    }
}
#[track_caller]
fn fails(text: &str, error: &str) {
    match module(text) {
        Ok(_) => panic!("accepted"),
        Err(e) => assert!(e.to_string().contains(error), "{e}"),
    }
}

const OPTION: &str = "enum Option<T> { None, Some(T) } impl<T> Copy for Option<T> {} impl<T> Drop for Option<T> {}\n";

#[test]
fn literals_take_the_type_they_need() {
    shows("fn f(a: u8) -> bool { 1 + a < 2 }", "f", &["Add(1u8, _1)", "Lt(_2, 2u8)"]);
    shows("fn f() -> u64 { let x = 5; 7 }", "f", &["_1 = 5i32", "_0 = 7u64"]);
    // As in Rust, a variable may get its type from a later use.
    shows("fn f() -> usize { let mut n = 0; n += 1; n }", "f", &["_1 = 0usize"]);
    shows("fn g(x: &mut u8) {} fn f() { let mut n = 0; g(&mut n); }", "f", &["_1 = 0u8"]);
    shows("fn f(s: &[u8]) { for i in 0..3 { let m = i + 1; let x = s[m]; } }", "f", &["3usize"]);
    shows("fn f(s: &[u8]) { let mut n = 0; while n < s.len() { n = s.len(); } }", "f", &["_2 = 0usize"]);
    shows("fn f(a: u64) -> bool { (if a > 3 { 3 } else { a }) < 5 }", "f", &["= 3u64", "5u64"]);
    fails("fn f(a: u8, b: u16) { let mut n = 0; n = a; n = b; }", "expected u8, found u16");
    fails("fn f() -> u8 { 256 }", "256 does not fit into u8");
    fails("fn f(a: u8, b: u16) -> u8 { a + b }", "expected u8, found u16");
}

#[test]
fn the_easy_dialect_tests_at_run_time() {
    let f = "fn f(s: &[u8], i: usize) -> u8 { s[i] / 2 }";
    let m = module(&format!("#![dialect(Rust)] {f}")).unwrap();
    assert_eq!(m.program.functions[0].blocks.iter().filter(|b| matches!(b.end.1, mir::End::Panic)).count(), 2);
    let m = module(f).unwrap();
    assert!(m.program.functions[0].blocks.iter().all(|b| !matches!(b.end.1, mir::End::Panic)));
}

#[test]
fn generic_functions_are_copied_for_each_type() {
    let text = format!("{OPTION} fn first<T: Copy>(s: &[T]) -> Option<T> {{ if s.len() == 0 {{ Option::None }} else {{ Option::Some(s[0]) }} }}
        fn main() {{ let a = [1u8, 2]; let b = [true]; let x = first(&a); let y = first(&b); }} fn never<T>(x: T) -> T {{ x }}");
    shows(&text, "main", &["first<u8>(", "first<bool>("]);
    assert_eq!(module(&text).unwrap().unused, [(2, "never".to_string())].map(|(_, n)| (3, n)));
}

#[test]
fn methods_traits_and_closures() {
    let text = "trait Shape { fn area(&self) -> u32 ensures { result <= 100 }; }
        struct Square { side: u32 } impl Drop for Square {}
        impl Shape for Square { fn area(&self) -> u32 ensures { result == self.side * self.side } { self.side * self.side } }
        impl Square { fn new(side: u32) -> Self { Self { side } } fn grow(&mut self) { self.side += 1; } }
        fn total<S: Shape>(s: &S) -> u32 { s.area() }
        fn apply<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }
        fn main() { let mut s = Square::new(3); s.grow(); let t = total(&s); let k = 2; apply(|x: u32| -> u32 { x + t }, 5); apply(|x: u32| x + t, 5); let r = &mut s.side; *r = r.wrapping_mul(3); }";
    shows(text, "main", &["Square::new(3u32)", "Square::grow(", "total<Square>("]);
    let m = module(text).unwrap();
    assert_eq!(m.program.find("Square::Shape::area").unwrap().contract.ensures.len(), 2);
    fails(&text.replace("total(&s)", "total(&k)").replace("let k = 2;", "").replace("let t", "let k = 2; let t"), "i32 is not Shape");
}

#[test]
fn matches_cover_everything_once() {
    let f = |arms: &str| format!("{OPTION} fn f(x: Option<u8>) -> u8 {{ match x {{ {arms} }} }}");
    shows(&f("Option::Some(y) => y, None => 0"), "f", &["Discr(_1)", "switch"]);
    fails(&f("Some(y) => y"), "some values match none");
    fails(&f("Some(y) => y, _ => 0, None => 1"), "no value gets here");
    fails(&f("Some(y) => y, Some(z) => 0, None => 1"), "there already");
}

#[test]
fn what_is_not_supported_is_refused() {
    fails("fn f() { let x = 5; x = 6; }", "declared with 'mut'");
    fails("fn f(x: & &u8) {}", "references to references");
    fails("struct S { r: &mut u8 }", "mutable references inside other types");
    fails("fn f(a: &mut u8) { let b = [a]; }", "mutable references inside other types");
    fails("fn g<T>(x: T) {} fn f(a: &mut u8) { g(a); }", "mutable reference");
    fails("struct S { r: &u8 } fn f(s: &S) { let a = &s.r; }", "references to references");
    fails("struct S { a: S }", "contain itself");
    fails("struct S { a: u8 } invariant { self.a < 5 } fn f(s: &mut S) { s.a = 7; }", "cannot change in parts");
    fails("struct S { a: u8 } fn f(s: &S) -> S { *s }", "cannot be moved out");
    fails("spec fn g() -> int { 1 } fn f() { g(); }", "only exists in proofs");
    fails("struct S { a: u8 } fn f() { S { a: 1 }; }", "has to be used");
}

/// The same source always gives the same program, also with several functions in one line.
#[test]
fn the_order_of_functions_is_fixed() {
    for _ in 0..50 {
        let m = crate::driver::module("fn c() {} fn a() {} fn e() {} fn b() {}\nfn d() {}").unwrap();
        let names: Vec<&str> = m.program.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["a", "b", "c", "e", "d"]);
    }
}
#[test]
fn the_first_mistake_is_reported() {
    for _ in 0..50 {
        let Err(e) = crate::driver::module("struct C { x: No }\nstruct A { x: No }\nstruct B { x: No }") else { panic!("this was accepted") };
        assert_eq!(e.line, 1);
    }
}

#[test]
fn a_loop_without_a_way_out_has_any_type() {
    shows("fn f(n: u8) -> u8 { loop { if n == 3 { return 1; } } }", "f", &["_0 = 1u8"]);
    fails("fn f(n: u8) -> u8 { loop { if n == 3 { break; } } }", "expected u8, found ()");
}

/// A reference in a value is copied to a local before anything follows it.
#[test]
fn only_locals_are_followed() {
    let text = "struct V { of: &[u8] } struct W { v: V } fn f(w: &W, i: usize) -> u8 { w.v.of[i] } fn g(w: &W) -> usize { w.v.of.len() }";
    shows(text, "f", &["_3 = _1.*.0.0.0.0", "_3.*[_"]);
    shows(text, "g", &["Len(_2.*)"]);
}

#[test]
fn constants_keep_their_type() {
    let lower = |text: &str| crate::driver::module(text).map(|_| ()).map_err(|e| e.text);
    assert_eq!(lower("const N: u64 = 5; fn f() -> u64 { let n = N; n } fn main() { for i in 0..N { f(); } }"), Ok(()));
    assert_eq!(lower("const N: u64 = 5; fn f() -> u8 { N }"), Err("expected u8, found u64".into()));
    assert_eq!(lower("const N: u64 = 5; const M: u64 = N + 1; fn f() -> i32 { let n = M; n }"), Err("expected i32, found u64".into()));
}

#[test]
fn unsafe_code_is_marked() {
    let lower = |text: &str| crate::driver::module(text).map(|_| ()).map_err(|e| e.text);
    let ok = |text: &str| assert_eq!(lower(text), Ok(()));
    ok("fn f(s: &[u8], i: usize) -> u8 { unsafe { *s.get_unchecked(i) } }");
    ok("fn f(s: &mut [u8], i: usize) { unsafe { *s.get_unchecked_mut(i) = 5; } s[0] = 1; }");
    ok("unsafe fn f(a: u8) -> u8 requires { a < 9 } { a.unchecked_add(1) } fn g() -> u8 { let a = unsafe { f(3) }; a }");
    ok("struct S { a: u8 } impl S { unsafe fn f(&self) -> u8 { self.a } } fn g(s: &S) -> u8 { unsafe { s.f() } }");
    ok("trait T { unsafe fn f(&self); } impl T for u8 { unsafe fn f(&self) {} }");
    fails("fn f(s: &[u8], i: usize) -> u8 { *s.get_unchecked(i) }", "inside of 'unsafe");
    fails("fn f(a: u8) -> u8 { a.unchecked_add(1) }", "inside of 'unsafe");
    fails("fn f() { unreachable_unchecked() }", "inside of 'unsafe");
    fails("unsafe fn f() {} fn g() { f(); }", "inside of 'unsafe");
    fails("struct S { a: u8 } impl S { unsafe fn f(&self) {} } fn g(s: &S) { unsafe { } s.f(); }", "inside of 'unsafe");
    fails("fn f(a: u8) { let g = || a.unchecked_add(1); }", "inside of 'unsafe");
    // This would hide it from callers.
    fails("trait T { fn f(&self); } impl T for u8 { unsafe fn f(&self) {} }", "another kind of 'f'");
}
#[test]
fn async_code_is_waited_for() {
    let ok = |text: &str| assert_eq!(crate::driver::module(text).map(|_| ()).map_err(|e| e.text), Ok(()));
    ok("async fn f(a: u8) -> u8 { a } async fn g() -> u8 { let x = f(1).await; f(x).await } fn h() -> u8 { block_on(g()) }");
    ok("struct S { a: u8 } impl S { async fn f(&self) -> u8 { self.a } } fn g(s: &S) -> u8 { block_on(s.f()) }");
    fails("async fn f() {} async fn g() { f(); }", "nothing waits for 'f'");
    fails("async fn f(a: u8) -> u8 { a } async fn g() -> u8 { f(f(1)).await }", "nothing waits for 'f'");
    fails("async fn f() {} fn g() { f().await; }", "only async functions");
    fails("fn f() {} async fn g() { f().await; }", "'f' is not async");
    fails("fn f() {} fn g() { block_on(f()); }", "'f' is not async");
    fails("async fn f() {} fn g() { let a = 5; block_on(a); }", "a call");
    fails("async fn f() {} async fn g() { let c = || f().await; }", "only async functions");
    fails("trait T { fn f(&self); } impl T for u8 { async fn f(&self) {} }", "another kind of 'f'");
}

#[test]
fn threads_only_run_what_nobody_can_watch() {
    crate::driver::module("#[total] fn f(a: u8) {} fn g() { spawn(f, 1).join(); }").unwrap();
    fails("fn f(a: u8) {} fn g() { spawn(f, 1).join(); }", "has to be '#[total]'");
    fails("#[total] #[io] fn f(a: u8) {} #[io] fn g() { spawn(f, 1).join(); }", "input or output");
    fails("#[total] fn f(a: &u8) {} fn g(a: &u8) { spawn(f, a).join(); }", "references cannot be kept on the heap");
    fails("#[total] fn f(a: &mut u8) {} fn g(a: &mut u8) { spawn(f, a).join(); }", "mutable references inside other types");
    fails("#[total] fn f(a: u8, b: u8) {} fn g() { spawn(f, 1).join(); }", "takes one value");
    fails("#[total] fn f<T>(a: T) -> T { a } fn g() { spawn(f, 1u8).join(); }", "generic");
    fails("#[total] async fn f(a: u8) {} fn g() { spawn(f, 1).join(); }", "async or unsafe");
    fails("#[total] unsafe fn f(a: u8) requires { a > 1 } {} fn g() { unsafe { spawn(f, 1).join(); } }", "async or unsafe");
    fails("fn g(a: u8) { let f = |x: u8| x; spawn(f, 1).join(); }", "the name of a function");
}
