use super::parser::parse;
use super::*;

fn body_of(text: &str) -> Expr {
    let file = parse(&format!("fn f() {{ {text} }}")).unwrap_or_else(|e| panic!("{e}"));
    let Item::Function(f) = &file.items[0] else { panic!() };
    (**f.body.as_ref().unwrap().last.as_ref().unwrap()).clone()
}
fn fails(text: &str) -> String {
    parse(text).unwrap_err().to_string()
}

#[test]
fn operators_bind_as_in_rust() {
    let is = |e: &Expr, op| matches!(&e.kind, Kind::Binary(o, ..) if *o == op);
    let e = body_of("a + b * c < d && e");
    let Kind::Binary(BinOp::And, l, _) = &e.kind else { panic!("{e:?}") };
    let Kind::Binary(BinOp::Lt, l, _) = &l.kind else { panic!("{l:?}") };
    let Kind::Binary(BinOp::Add, _, r) = &l.kind else { panic!("{l:?}") };
    assert!(is(r, BinOp::Mul));
    let e = body_of("a - b - c");
    let Kind::Binary(BinOp::Sub, l, _) = &e.kind else { panic!() };
    assert!(is(l, BinOp::Sub));
    // Implication groups to the right.
    let e = body_of("a ==> b ==> c");
    let Kind::Binary(BinOp::Implies, _, r) = &e.kind else { panic!() };
    assert!(is(r, BinOp::Implies));
    assert!(matches!(body_of("x as u8 as u32").kind, Kind::Cast(..)));
    assert_eq!(body_of("-5").kind, Kind::Int(-5, None));
    assert_eq!(body_of("0xffu8").kind, Kind::Int(255, Some("u8".into())));
}

#[test]
fn a_whole_file() {
    let file = parse(
        "#![dialect(Rust)]
        enum Option<T> { None, Some(T) }
        struct Range { lo: u32, hi: u32 } invariant { self.lo <= self.hi }
        impl Drop for Range {}
        spec fn total(s: Seq<int>) -> int decreases { len(s) } { if len(s) == 0 { 0 } else { s[0] + total(drop(s, 1)) } }
        lemma split(s: Seq<int>, n: int) requires { 0 <= n } ensures { true } { if n > 0 { split(s, n - 1); } assert { true } }
        #[total] pub fn get<T: Copy>(s: &[T], i: usize) -> Option<Option<T>>
            requires { i < len(s) }
            ensures { result is Some, forall |k: int| k == k }
        {
            let mut n: usize = 0;
            while n < i invariant { n <= i } decreases { i - n } { n += 1; }
            match n { 0 => Option::None, _ => { Some(Some(s[n])) } }
        }",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(file.checked);
    assert_eq!(file.items.len(), 6);
    let Item::Function(f) = &file.items[5] else { panic!() };
    assert!(f.promises.total && f.promises.never_panics && !f.promises.io);
    assert_eq!((f.contract.requires.len(), f.contract.ensures.len()), (1, 2));
}

#[test]
fn mistakes_come_with_a_line() {
    assert_eq!(fails("fn f() {\n let x = ;\n}"), "line 2: expected an expression, found ';'");
    assert_eq!(fails("fn f() {"), "line 1: expected an expression, found the end of the file");
    assert_eq!(fails("fn f() { async { } }"), "line 1: async blocks are not supported yet");
    assert_eq!(fails("fn f() { a < b < c }"), "line 1: comparisons cannot be chained");
    assert_eq!(fails("fn f(p: *u8) {}"), "line 1: raw pointers are not supported yet");
}

#[test]
fn bytes_can_be_written_as_letters() {
    let one = |text: &str| crate::syntax::lexer::lex(text).map(|t| format!("{:?}", t[0].1));
    for (text, n) in [("b'a'", 97), ("b'\\n'", 10), ("b'\\''", 39), ("b'\"'", 34), ("b' '", 32)] {
        assert_eq!(one(text).unwrap(), format!("Int({n}, Some(\"u8\"))"));
    }
    for text in ["b''", "b'ab'", "b'\\x'", "b'", "b'é'"] {
        assert!(one(text).is_err(), "{text}");
    }
}

#[test]
fn numbers_with_a_point() {
    let all = |text: &str| crate::syntax::lexer::lex(text).map(|t| t.into_iter().map(|t| format!("{:?}", t.1)).collect::<Vec<_>>().join(" "));
    assert_eq!(all("1.5").unwrap(), "Float(\"1.5\", None) End");
    assert_eq!(all("1_0.25e-3f32").unwrap(), "Float(\"10.25e-3\", Some(\"f32\")) End");
    assert_eq!(all("2f64 1e9").unwrap(), "Float(\"2\", Some(\"f64\")) Float(\"1e9\", None) End");
    // These are something else.
    assert_eq!(all("0..3").unwrap(), all("0 .. 3").unwrap());
    assert_eq!(all("1.max").unwrap(), all("1 . max").unwrap());
    assert_eq!(all("0xe5f3").unwrap(), "Int(58867, None) End");
    assert!(all("1e").is_err() && all("1.5u8").is_err());
}
