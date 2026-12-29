use super::*;
use crate::{lower::lower, prover, syntax::parser::parse};
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(2);

/// The claims of a file that could not be proven.
fn run(text: &str) -> Res<Vec<String>> {
    reset();
    let m = lower(&parse(text)?)?;
    let mut s = Specs::new(&m);
    s.define_all(&mut |g| prover::find(g, LIMIT).ok())?;
    let mut out = vec![];
    s.lemmas(&mut out)?;
    Ok(out.into_iter().filter(|o| prover::prove(&o.goal, LIMIT).is_err()).map(|o| format!("{} in line {}", o.what, o.line)).collect())
}
#[track_caller]
fn proves(text: &str) {
    let left = run(text).unwrap_or_else(|e| panic!("{e}"));
    assert!(left.is_empty(), "{left:?}");
}
#[track_caller]
fn fails(text: &str, why: &str) {
    match run(text) {
        Err(e) => assert!(e.to_string().contains(why), "{e}"),
        Ok(left) => assert!(left.iter().any(|l| l.contains(why)), "{left:?}"),
    }
}

const SUM: &str = "spec fn sum(s: Seq<int>) -> int decreases { len(s) } { if len(s) == 0 { 0 } else { s[0] + sum(s[1..]) } }\n";

#[test]
fn recursive_definitions_have_to_end() {
    proves(SUM);
    fails("spec fn f(n: int) -> int { f(n - 1) }", "ends");
    fails("spec fn f(n: int) -> int decreases { n } { if n == 0 { 0 } else { f(n - 1) } }", "ends");
    proves("spec fn f(n: int) -> int decreases { n } { if n <= 0 { 0 } else { f(n - 1) } }");
}

#[test]
fn lemmas_by_induction() {
    let join = |body: &str| format!("{SUM} lemma join(s: Seq<int>, t: Seq<int>) ensures {{ sum(s ++ t) == sum(s) + sum(t) }} decreases {{ len(s) }} {{ {body} }}");
    proves(&join("if len(s) == 0 { assert { s ++ t == t } } else { join(s[1..], t); assert { (s ++ t)[1..] == s[1..] ++ t, (s ++ t)[0] == s[0] } }"));
    let any = |claim: &str| join("if len(s) > 0 { join(s[1..], t); assert { (s ++ t)[1..] == s[1..] ++ t } } else { assert { s ++ t == t } }")
        + &format!("lemma any(t: Seq<int>) ensures {{ {claim} }} {{ assert {{ {claim} }} by {{ join(s, t); }} }}");
    proves(&any("forall |s: Seq<int>| sum(s ++ t) == sum(s) + sum(t)"));
    fails(&any("forall |s: Seq<int>| sum(s ++ t) == sum(s)"), "assertion");
    // Without a smaller case, or without induction, there is no proof.
    fails(&join("join(s, t);"), "recursion");
    fails(&join(""), "ensures");
    fails(&format!("{SUM} lemma wrong(s: Seq<int>) ensures {{ sum(s) >= 0 }} decreases {{ len(s) }} {{ if len(s) > 0 {{ wrong(s[1..]); }} }}"), "ensures");
}

#[test]
fn a_lemma_only_uses_earlier_ones() {
    fails("lemma a() ensures { false } { b(); } lemma b() ensures { false } { a(); }", "unknown lemma 'b'");
    fails("lemma a() ensures { false } { a(); }", "needs a 'decreases'");
}

#[test]
fn types_have_a_meaning() {
    let option = "enum Option<T> { None, Some(T) } fn f(x: Option<u8>) -> Option<u8> { x }";
    proves(&format!("{option} lemma l(x: Option<u8>) requires {{ x is Some }} ensures {{ match x {{ None => false, Some(y) => x == Option::Some(y) }} }} {{}}"));
    fails(&format!("{option} lemma l(x: Option<u8>) ensures {{ x is Some }} {{}}"), "ensures");
    fails("lemma l(x: int) ensures { x == true } {}", "expected a number, found a formula");
    proves("lemma l(x: u8, y: u8) ensures { x * y <= 65025, exists |z: u8| z == x } { }");
}
