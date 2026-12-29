use super::*;

const DECLARED: &str = "declare void @f(ptr)\n@bytes.0.0 = private constant [1 x i8] c\"\\41\"\n@bytes.0.1 = private constant [1 x i8] c\"\\42\"\n";
fn text(body: &str) -> String {
    let lines: Vec<String> = body.split("; ").map(|l| if l.ends_with(':') { l.into() } else { format!("  {l}") }).collect();
    format!("{DECLARED}define i64 @this(ptr %a0, i64 %a1, ptr %a10) {{\nb0:\n{}\n}}\n", lines.join("\n"))
}
#[track_caller]
fn yes(a: &str, b: &str) {
    assert!(same(&text(a), &text(b)));
    assert!(same(&text(b), &text(a)));
}
#[track_caller]
fn no(a: &str, b: &str) {
    assert!(!same(&text(a), &text(b)));
    assert!(!same(&text(b), &text(a)));
}

#[test]
fn names_and_order_do_not_matter() {
    let a = "%t1 = add i64 %a1, 1; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a0; ret i64 %t1";
    yes(a, "%t7 = add i64 %a1, 1; br label %b4; b4:; %t1 = mul i64 %t7, 3; %t9 = add i64 %a1, 5; store i64 %t1, ptr %a0; ret i64 %t7");
    no(a, "%t1 = add i64 %a1, 2; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a0; ret i64 %t1");
    no(a, "%t1 = add i64 %a1, 1; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a0; ret i64 %t2");
    no(a, "%t1 = add i64 %a1, 1; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a10; ret i64 %t1");
    no(a, "%t1 = add i64 %a1, 1; ret i64 %t1");
}

#[test]
fn memory_changes() {
    let a = "%t1 = load i64, ptr %a0; store i64 1, ptr %a10; ret i64 %t1";
    yes(a, "%t5 = load i64, ptr %a0; %t6 = load i64, ptr %a0; store i64 1, ptr %a10; ret i64 %t6");
    no(a, "store i64 1, ptr %a10; %t1 = load i64, ptr %a0; ret i64 %t1");
    no("store i64 1, ptr %a10; store i64 2, ptr %a0; ret i64 0", "store i64 2, ptr %a0; store i64 1, ptr %a10; ret i64 0");
    no("call void @f(ptr %a0); ret i64 0", "call void @f(ptr %a0); call void @f(ptr %a0); ret i64 0");
    no("call void @f(ptr %a0); ret i64 0", "call void @g(ptr %a0); ret i64 0");
    no("call void @f(ptr @bytes.0.0); ret i64 0", "call void @f(ptr @bytes.0.1); ret i64 0");
    // The machine may not look at memory that the program does not use.
    let b = "%t1 = load i64, ptr %a0; ret i64 0";
    assert!(same(&text(b), &text("ret i64 0")) && !same(&text("ret i64 0"), &text(b)));
    assert!(!same(&text("%t1 = load i32, ptr %a0; ret i64 0"), &text(b)));
    let b = "store i64 1, ptr %a0; call void @f(ptr %a0); ret i64 0";
    assert!(!same(&text(b), &text(&b.replace("ret", "%t1 = load i64, ptr %a0; ret"))));
    // A division may be undefined, so it is no use that nobody needs it.
    no("%t1 = udiv i64 1, %a1; ret i64 0", "ret i64 0");
    yes("%t1 = udiv i64 1, 7; ret i64 0", "ret i64 0");
    yes("%t1 = udiv i64 1, %a1; ret i64 %t1", "%t2 = urem i64 1, %a1; %t1 = udiv i64 1, %a1; ret i64 %t1");
    no("%t1 = udiv i64 1, %a1; ret i64 %t1", "%t2 = sdiv i64 1, %a1; %t1 = udiv i64 1, %a1; ret i64 %t1");
}

/// Addresses in memory are just numbers to the machine.
#[test]
fn addresses_may_come_out_of_memory() {
    let meant = "%t1 = load ptr, ptr %a0, align 1; %t2 = load i64, ptr %t1, align 1; store ptr %a10, ptr %a0, align 1; ret i64 %t2";
    let found = "%t1 = load i64, ptr %a0, align 1; %t2 = inttoptr i64 %t1 to ptr; %t3 = load i64, ptr %t2, align 1; %t4 = ptrtoint ptr %a10 to i64; store i64 %t4, ptr %a0, align 1; ret i64 %t3";
    yes(meant, found);
    no(meant, &found.replace("ptr %a10 to", "ptr %a0 to"));
    no("ret i64 %a1", "%t1 = inttoptr i64 %a1 to ptr; store i64 1, ptr %t1; ret i64 %a1");
    // No way around the rule about loads.
    assert!(!same(&text("ret i64 %a1"), &text("%t1 = inttoptr i64 %a1 to ptr; %t2 = load i64, ptr %t1; ret i64 %a1")));
}

#[test]
fn own_memory_is_told_apart() {
    let two = "%m0 = alloca [8 x i8]; %m1 = alloca [8 x i8]; ";
    yes(&format!("{two}call void @f(ptr %m0); ret i64 0"), &format!("{two}call void @f(ptr %m0); ret i64 0"));
    yes(&format!("{two}call void @f(ptr %m0); ret i64 0"), &format!("{two}call void @f(ptr %m1); ret i64 0"));
    // Which one is made first does not matter, but which one is used does.
    let used = |a: &str, b: &str| format!("{two}call void @f(ptr %{a}); call void @f(ptr %{b}); ret i64 0");
    yes(&used("m0", "m1"), &used("m1", "m0"));
    no(&used("m0", "m1"), &used("m1", "m1"));
    no("%m0 = alloca [8 x i8]; call void @f(ptr %m0); ret i64 0", "%m0 = alloca [9 x i8]; call void @f(ptr %m0); ret i64 0");
}

#[test]
fn every_path_counts() {
    let a = "%t1 = icmp eq i64 %a1, 0; br i1 %t1, label %b1, label %b2; b1:; br label %b3; b2:; br label %b3; b3:; %v1.3 = phi i64 [ 1, %b1 ], [ %a1, %b2 ]; ret i64 %v1.3";
    yes(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; ret i64 1; b2:; ret i64 %a1");
    no(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; ret i64 1; b2:; ret i64 1");
    no(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b2, label %b1; b1:; ret i64 1; b2:; ret i64 %a1");
    no(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; call void @f(ptr %a0); unreachable; b2:; ret i64 %a1");
    // Where the program is undefined, the machine may do anything.
    let b = "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; unreachable; b2:; ret i64 %a1";
    assert!(!same(&text(a), &text(b)) && same(&text(b), &text(a)));
    // But not before that if what comes first may never end.
    let c = b.replace("unreachable", "call void @f(ptr %a0); unreachable");
    assert!(same(&text(&c), &text(&c)));
    assert!(!same(&text(&c), &text(b)) && !same(&text(&c), &text(a)));
    // Two that depend on each other are set at once.
    let swap = |x: &str, y: &str| format!("br label %b1; b1:; %v1.1 = phi i64 [ 1, %b0 ]; %v2.1 = phi i64 [ 2, %b0 ]; br label %b2; b2:; %v1.2 = phi i64 [ {x}, %b1 ]; %v2.2 = phi i64 [ {y}, %b1 ]; ret i64 %v2.2");
    yes(&swap("%v2.1", "%v1.1"), "%t1 = icmp eq i64 %a1, 0; ret i64 1");
    no(&swap("%v2.1", "%v1.1"), "ret i64 2");
}

#[test]
fn a_loop_is_not_followed_forever() {
    no("br label %b1; b1:; br label %b1", "br label %b1; b1:; br label %b1");
}

#[test]
fn small_copies_are_loads_and_stores() {
    let copy = "call void @llvm.memcpy.p0.p0.i64(ptr %a0, ptr %a10, i64 12, i1 false); ret i64 0";
    let moves = "%t1 = load i64, ptr %a10, align 1; store i64 %t1, ptr %a0, align 1; %t2 = getelementptr i8, ptr %a10, i64 8; %t3 = getelementptr i8, ptr %a0, i64 8; %t4 = load i32, ptr %t2, align 1; store i32 %t4, ptr %t3, align 1; ret i64 0";
    assert!(same(&text(copy), &text(moves)));
    // The machine may only do this in one of the two ways if parts overlap.
    assert!(!same(&text(moves), &text(copy)));
    assert!(!same(&text(copy), &text(&moves.replace("i64 8", "i64 7"))));
    let fill = "call void @llvm.memset.p0.i64(ptr %a0, i8 0, i64 8, i1 false); ret i64 0";
    assert!(same(&text(fill), &text("store i64 0, ptr %a0, align 1; ret i64 0")));
    assert!(!same(&text(fill), &text("store i32 0, ptr %a0, align 1; ret i64 0")));
}

/// What a term is worth, by the plain meaning of each operation.
fn worth(t: &Terms, a: Id, atoms: &HashMap<Id, u64>) -> u64 {
    let (term, bits) = &t.all[a];
    let of = |b: &Id| worth(t, *b, atoms);
    let low = u64::MAX >> (64 - bits);
    use terms::{Term, signed};
    low & match term {
        Term::Atom(_) => atoms[&a],
        Term::Sum(parts, n) => parts.iter().fold(*n, |s, (b, k)| s.wrapping_add(of(b).wrapping_mul(*k))),
        Term::Bits(Bits::And, b, c) => of(b) & of(c),
        Term::Bits(Bits::Or, b, c) => of(b) | of(c),
        Term::Bits(Bits::Xor, b, c) => of(b) ^ of(c),
        Term::Shift(Right::Unsigned, b, c) => of(b) >> of(c),
        Term::Shift(Right::Signed, b, c) => (signed(of(b), *bits) >> of(c)) as u64,
        Term::Extend(false, b) => of(b),
        Term::Extend(true, b) => signed(of(b), t.bits(*b)) as u64,
        Term::Cut(b) => of(b),
        Term::Product(b, c) => of(b).wrapping_mul(of(c)),
        Term::Test(how, b, c) => {
            let n = t.bits(*b);
            u64::from(match how {
                Test::Equal => of(b) == of(c),
                Test::Below => of(b) < of(c),
                Test::Less => signed(of(b), n) < signed(of(c), n),
            })
        }
        Term::Not(b) => 1 - of(b),
    }
}

#[test]
fn overflow_is_noticed() {
    use crate::random::Random;
    let mut r = Random::new(6);
    for _ in 0..200_000 {
        let bits = [8, 16, 32, 64][r.below(4)];
        let (sign, op) = (r.below(2) == 0, ["add", "sub", "mul"][r.below(3)]);
        let mut t = Terms::default();
        let mut atoms = HashMap::new();
        let mut value = |t: &mut Terms, name: &str| {
            let v = [r.number(), 0, 1, 2, u64::MAX, 1 << (bits - 1), (1 << (bits - 1)) - 1, r.number() % 300][r.below(8)] & u64::MAX >> (64 - bits);
            let id = if r.below(4) == 0 { t.number(v, bits) } else { t.atom(name.into(), bits) };
            atoms.insert(id, v);
            (id, v)
        };
        let ((a, x), (b, y)) = (value(&mut t, "a"), value(&mut t, "b"));
        let over = t.overflow(sign, op, a, b).unwrap();
        if matches!(t.all[over].0, terms::Term::Atom(_)) {
            continue;
        }
        let exact = |v: u64| if sign { i128::from(terms::signed(v, bits)) } else { i128::from(v) };
        let (x, y) = (exact(x), exact(y));
        let z = match op { "add" => x + y, "sub" => x - y, _ => x * y };
        let least = if sign { -(1i128 << (bits - 1)) } else { 0 };
        let fits = (least..least + (1i128 << bits)).contains(&z);
        assert_eq!(worth(&t, over, &atoms), u64::from(!fits), "{x} {op} {y} in {bits} bits");
    }
}

/// Builds random values step by step, next to what each of them is worth.
#[test]
fn normal_forms_are_worth_the_same() {
    use crate::random::Random;
    let mut r = Random::new(5);
    let mut rewritten = 0;
    for _ in 0..30_000 {
        let mut t = Terms::default();
        let mut atoms = HashMap::new();
        let mut all: Vec<(Id, u64)> = vec![];
        for bits in [1, 8, 32, 64, 32, 64] {
            let a = t.atom(format!("{}", all.len()), bits);
            let v = [r.number(), 0, 1, u64::MAX, 1 << 31, 1 << 63, 200][r.below(7)] & u64::MAX >> (64 - bits);
            atoms.insert(a, v);
            all.push((a, v));
        }
        for _ in 0..8 {
            let (a, x) = all[r.below(all.len())];
            let bits = t.bits(a);
            let low = u64::MAX >> (64 - bits);
            let same: Vec<(Id, u64)> = all.iter().copied().filter(|b| t.bits(b.0) == bits).collect();
            let (b, y) = if r.below(3) == 0 {
                let n = [0, 1, 2, 4, 5, 8, 31, 127, 128, 255, 256, 65535, u64::from(u32::MAX), u64::MAX, u64::MAX - 7, r.number()][r.below(16)] & low;
                (t.number(n, bits), n)
            } else {
                same[r.below(same.len())]
            };
            let count = [8, 32, 64][r.below(3)];
            let before = t.all.len();
            let (v, w) = match r.below(16) {
                0 => (t.add(a, b), x.wrapping_add(y)),
                1 => (t.sub(a, b), x.wrapping_sub(y)),
                2 => (t.mul(a, b), x.wrapping_mul(y)),
                3 => (t.combine(Bits::And, a, b), x & y),
                4 => (t.combine(Bits::Or, a, b), x | y),
                5 => (t.combine(Bits::Xor, a, b), x ^ y),
                6 if t.known(b).is_some() && y < u64::from(bits) => (t.left(a, b), x << y),
                7 if y < u64::from(bits) => (t.right(Right::Unsigned, a, b), x >> y),
                8 if y < u64::from(bits) => (t.right(Right::Signed, a, b), (terms::signed(x, bits) >> y) as u64),
                9 if count <= bits => (t.cut(a, count), x),
                10 if bits < 64 => (t.extend(false, a, 64), x),
                11 if bits < 64 => (t.extend(true, a, 64), terms::signed(x, bits) as u64),
                12 => (t.test(Test::Equal, a, b), u64::from(x == y)),
                13 => (t.test(Test::Below, a, b), u64::from(x < y)),
                14 => (t.test(Test::Less, a, b), u64::from(terms::signed(x, bits) < terms::signed(y, bits))),
                15 => match (t.divide(a, b, false), t.divide(a, b, true)) {
                    (Some(q), Some(m)) => {
                        assert_eq!((worth(&t, q, &atoms), worth(&t, m, &atoms)), (x / y, x % y));
                        (q, x / y)
                    }
                    _ => continue,
                },
                _ => continue,
            };
            let w = w & u64::MAX >> (64 - t.bits(v));
            assert_eq!(worth(&t, v, &atoms), w, "{:?} of {:?} and {:?}", t.all[v], t.all[a], t.all[b]);
            rewritten += usize::from(t.all.len() == before);
            all.push((v, w));
        }
    }
    assert!(rewritten > 10_000);
}
