use super::*;
use crate::{lower::lower, syntax::parser::parse};

fn run(text: &str) -> Res<()> {
    let m = lower(&parse(text)?)?;
    for f in &m.program.functions {
        let c = solve(&m.program, f)?;
        check(&m.program, f, &c)?;
    }
    Ok(())
}
#[track_caller]
fn yes(text: &str) {
    run(text).unwrap_or_else(|e| panic!("{e}"));
}
#[track_caller]
fn no(text: &str, why: &str) {
    match run(text) {
        Ok(()) => panic!("accepted"),
        Err(e) => assert!(e.to_string().contains(why), "{e}"),
    }
}

const TOKEN: &str = "struct Token { n: u8 } fn make() -> Token { Token { n: 1 } } fn eat(t: Token) { let Token { n } = t; }\n";

#[test]
fn borrows_last_until_their_last_use() {
    yes("fn f() -> u8 { let mut x = 1u8; let r = &mut x; *r = 2; x }");
    no("fn f() -> u8 { let mut x = 1u8; let r = &mut x; let y = x; *r = 2; y }", "'x' is used while 'r' borrows it");
    no("fn f() { let mut x = 1u8; let r = &x; x = 2; let y = *r; }", "'x' is changed");
    yes("fn f() { let mut x = 1u8; let r = &x; let s = &x; let y = *r + *s; x = 2; }");
    no("fn f() { let mut a = [1u8, 2]; let r = &mut a[0]; let s = &mut a[1]; *r = 1; *s = 1; }", "while 'r' borrows it");
    yes("struct P { a: u8, b: u8 } impl Drop for P {} fn f(p: &mut P) { let r = &mut p.a; let s = &mut p.b; *r = 1; *s = 1; }");
}

#[test]
fn references_do_not_outlive_their_target() {
    no("fn f() -> &u8 { let x = 1u8; &x }", "while");
    no("fn f(x: u8) -> &u8 { &x }", "while");
    yes("fn f(x: &u8) -> &u8 { &*x }");
    yes("struct P { a: u8 } fn f(p: &mut P) -> &mut u8 { &mut p.a }");
    no("fn id(x: &mut u8) -> &mut u8 { x } fn f() { let mut a = 1u8; let r = id(&mut a); a = 2; *r = 3; }", "'a' is changed");
    no("fn f(c: bool) { let mut a = 1u8; let mut b = 1u8; let mut r = &mut a; if c { r = &mut b; } b = 2; *r = 1; }", "'b' is changed");
    no("fn f(x: &u8) { *x = 1; }", "shared reference");
}

#[test]
fn a_loop_may_walk_along_a_slice() {
    yes("fn f(s: &mut [u8]) { let mut s = &mut s[0..]; while s.len() > 0 { s[0] = 1; s = &mut s[1..]; } }");
    no("fn f(s: &mut [u8]) { let mut t = &mut s[0..]; while t.len() > 0 { s[0] = 1; t = &mut t[1..]; } }", "'s' is changed");
}

#[test]
fn values_are_used_once_unless_they_are_copy() {
    yes(&format!("{TOKEN} fn f() {{ eat(make()); }}"));
    no(&format!("{TOKEN} fn f() {{ let t = make(); eat(t); eat(t); }}"), "'t' may have no value");
    no(&format!("{TOKEN} fn f() {{ let t = make(); }}"), "'t' has to be used up");
    no(&format!("{TOKEN} fn f(c: bool) {{ let t = make(); if c {{ eat(t); }} }}"), "'t' has to be used up");
    yes(&format!("{TOKEN} fn f(c: bool) {{ let t = make(); if c {{ eat(t); }} else {{ eat(t); }} }}"));
    no(&format!("{TOKEN} fn f() {{ let mut t = make(); t = make(); eat(t); }}"), "old value");
    no(&format!("{TOKEN} struct P {{ t: Token, n: u8 }} fn f(p: P) {{ let P {{ t: _, n }} = p; }}"), "field 't'");
    no(&format!("{TOKEN} fn f(c: bool) {{ let t = make(); while c {{ eat(t); }} eat(t); }}"), "'t' may have no value");
    no("fn f(c: bool) -> u8 { let x: u8; if c { x = 1; } x }", "'x' may have no value");
}

#[test]
fn results_go_to_empty_locals() {
    let mut m = lower(&parse("struct P { x: u8 } impl Copy for P {} fn g(p: &P) -> P { *p } fn f(p: P) -> P { g(&p) }").unwrap()).unwrap();
    let id = m.program.functions.iter().position(|f| f.name == "f").unwrap();
    let mut f = m.program.functions.remove(id);
    assert!(check(&m.program, &f, &solve(&m.program, &f).unwrap()).is_ok());
    for b in &mut f.blocks {
        if let End::Call { to, .. } = &mut b.end.1 {
            *to = 1;
        }
    }
    assert!(solve(&m.program, &f).and_then(|c| check(&m.program, &f, &c)).unwrap_err().text.contains("in use"));
}

#[test]
fn a_wrong_certificate_is_refused() {
    let m = lower(&parse("fn f(c: bool) { let mut x = 1u8; let mut r = &x; while c { r = &x; } let y = *r; }").unwrap()).unwrap();
    let f = &m.program.functions[0];
    let good = solve(&m.program, f).unwrap();
    assert!(check(&m.program, f, &good).is_ok());
    for b in 0..f.blocks.len() {
        for l in good.states[b].loans.keys() {
            let mut bad = good.clone();
            bad.states[b].loans.remove(l);
            assert!(good.states[b].loans[l].is_empty() || check(&m.program, f, &bad).is_err(), "loans of {l} in block {b}");
        }
        for l in &good.states[b].maybe {
            let mut bad = good.clone();
            bad.states[b].maybe.remove(l);
            assert!(check(&m.program, f, &bad).is_err(), "local {l} in block {b}");
        }
        for l in &good.live[b] {
            let mut bad = good.clone();
            bad.live[b].remove(l);
            assert!(check(&m.program, f, &bad).is_err(), "live {l} in block {b}");
        }
        let mut bad = good.clone();
        bad.states[b].sure.extend((0..f.locals.len()).find(|l| !good.states[b].sure.contains(l)));
        assert!(check(&m.program, f, &bad).is_err(), "more is sure in block {b}");
    }
}

const VIEW: &str = "struct View { of: &[u8], at: usize } impl Copy for View {} struct Two { a: View, n: u8 } impl Copy for Two {} fn view(s: &[u8]) -> View { View { of: s, at: 0 } }\n";

#[test]
fn values_with_references_borrow() {
    let no = |body: &str, why: &str| no(&format!("{VIEW} {body}"), why);
    let yes = |body: &str| yes(&format!("{VIEW} {body}"));
    yes("fn f() -> u8 { let mut a = [1u8, 2]; let v = View { of: &a, at: 1 }; let x = v.of[v.at]; a[0] = x; x }");
    no("fn f() -> u8 { let mut a = [1u8, 2]; let v = View { of: &a, at: 1 }; a[0] = 5; v.of[v.at] }", "'a' is changed");
    no("fn f() -> u8 { let mut a = [1u8, 2]; let v = view(&a); a[0] = 5; v.of[0] }", "'a' is changed");
    no("fn f() -> u8 { let mut a = [1u8, 2]; let t = Two { a: view(&a), n: 1 }; let v = t.a; a[0] = 5; v.of[0] }", "'a' is changed");
    no("fn f() -> u8 { let mut a = [1u8, 2]; let all = [view(&a)]; let r = all[0].of; a[0] = 5; r[0] }", "'a' is changed");
    // A reference in another value stays when only a part changes.
    no("fn f(b: &[u8]) -> u8 { let mut a = [1u8, 2]; let mut v = view(b); v.of = &a; v.at = 1; a[0] = 5; v.of[0] }", "'a' is changed");
    yes("fn f(b: &[u8]) -> u8 { let mut a = [1u8, 2]; let mut v = view(&a); v = view(b); a[0] = 5; v.of[0] }");
    no("fn f() -> u8 { let mut a = [1u8, 2]; let v = view(&a); let View { of, at } = v; a[0] = 5; of[0] }", "'a' is changed");
    // Through a reference to the value.
    no("fn f() -> u8 { let mut a = [1u8, 2]; let v = view(&a); let r = &v; let of = r.of; a[0] = 5; of[0] }", "'a' is changed");
    no("fn f() -> u8 { let mut a = [1u8, 2]; let v = view(&a); let k = |i: usize| v.of[i]; a[0] = 5; k(0) }", "'a' is changed");
}

#[test]
fn values_with_references_do_not_outlive_their_targets() {
    let no = |body: &str, why: &str| no(&format!("{VIEW} {body}"), why);
    no("fn f() -> View { let a = [1u8]; view(&a) }", "while");
    no("fn f() -> View { let a = [1u8]; View { of: &a, at: 0 } }", "while");
    no("fn f(n: u8) -> [View; 1] { let a = [n]; [view(&a)] }", "while");
    yes(&format!("{VIEW} fn f(s: &[u8]) -> View {{ let t = Two {{ a: view(s), n: 0 }}; t.a }}"));
    yes(&format!("{VIEW} fn f(v: &View) -> &[u8] {{ v.of }}"));
    // The caller could not know about this.
    no("fn f(v: &mut View) { let a = [1u8]; v.of = &a; }", "references cannot be changed");
    no("fn f(v: &mut View, s: &[u8]) { *v = view(s); }", "references cannot be changed");
    yes(&format!("{VIEW} fn f(v: &mut View) {{ v.at = 1; }}"));
    no("fn f(v: &View) { v.of[0] = 1; }", "shared reference");
}

#[test]
fn the_heap_has_owners() {
    yes("fn f(b: Box<u8>) -> u8 { let x = *b; drop(b); x }");
    yes("fn f(b: &Box<u8>) -> &u8 { &**b }");
    yes("fn f(v: &mut Vec<u8>) { let x = &mut v[0]; *x = 1; v.push(2); }");
    yes("fn f(b: Box<Box<u8>>) -> Box<u8> { *b }");
    yes("fn f(v: &mut Vec<u8>) { v.push(v[0]); }");
    no("fn f(b: Box<u8>) { }", "used up");
    no("fn f() { let v: Vec<u8> = Vec::new(); }", "used up");
    no("fn f(b: Box<u8>) { drop(b); drop(b); }", "given away");
    no("fn f(b: Box<u8>) -> u8 { drop(b); *b }", "given away");
    no("fn f(mut v: Vec<u8>) { let x = &v[0]; v.push(1); let y = *x; drop(v); }", "borrows");
    no("fn f(b: Box<u8>) -> u8 { let x = &*b; drop(b); *x }", "borrows");
    no("fn f(v: &Vec<u8>) { v.push(1); }", "shared");
    no("fn f(b: &mut Box<u8>, c: Box<u8>) { *b = c; }", "lost");
}
