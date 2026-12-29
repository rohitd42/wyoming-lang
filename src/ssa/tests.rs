use super::simplify::Names;
use crate::random::Random;

/// Runs one instruction on numbers of up to 64 bits.
fn run(text: &str, value: impl Fn(&str) -> i128) -> i128 {
    let words: Vec<&str> = text.split([' ', ',']).filter(|w| !w.is_empty()).collect();
    let bits = |t: &str| t[1..].parse::<u32>().unwrap();
    let low = |n: i128, bits: u32| n & ((1 << bits) - 1);
    let signed = |n: i128, bits: u32| (low(n, bits) ^ 1 << (bits - 1)) - (1 << (bits - 1));
    match words.as_slice() {
        ["sext", from, v, "to", to] => low(signed(value(v), bits(from)), bits(to)),
        ["zext" | "trunc", from, v, "to", to] => low(low(value(v), bits(from)), bits(to)),
        ["icmp", test, t, a, b] => {
            let (a, b) = (low(value(a), bits(t)), low(value(b), bits(t)));
            i128::from(if *test == "eq" { a == b } else { a != b })
        }
        ["add", t, a, b] => low(value(a) + value(b), bits(t)),
        _ => panic!("{text}"),
    }
}

#[test]
fn simpler_instructions_compute_the_same() {
    let mut r = Random::new(8);
    let mut left_out = 0;
    for _ in 0..3000 {
        // Names with their width and value, once as written and once simplified.
        let mut plain: Vec<(String, u32, i128)> = vec![("%a".into(), 8, r.below(256) as i128), ("%b".into(), 1, r.below(2) as i128), ("%c".into(), 32, r.number() as u32 as i128)];
        plain.extend([("-3".into(), 8, 253), ("true".into(), 1, 1), ("7".into(), 64, 7), ("0".into(), 64, 0)]);
        let mut simple = plain.clone();
        let mut names = Names::default();
        let find = |list: &[(String, u32, i128)], n: &str| {
            // What a constant means depends on the width it is used with.
            let constant = match n { "true" => Some(1), "false" => Some(0), _ => n.parse().ok() };
            constant.unwrap_or_else(|| list.iter().find(|x| x.0 == n).unwrap().2)
        };
        for k in 0..8 {
            let (x, bits, _) = plain[r.below(plain.len())].clone();
            let (y, other, _) = plain[r.below(plain.len())].clone();
            let y = if other == bits { y } else { x.clone() };
            let to = [1, 8, 16, 32, 64][r.below(5)];
            let (shape, width) = match r.below(4) {
                0 if bits > 1 => (("icmp eq", "icmp ne"), 1),
                1 if bits > 1 => (("add", "add"), bits),
                _ if to > bits => (("sext", "zext"), to),
                _ if to < bits => (("trunc", "trunc"), to),
                _ => continue,
            };
            let op = if r.below(2) == 0 { shape.0 } else { shape.1 };
            let write = |x: String, y: String| if op.len() < 6 && op != "add" { format!("{op} i{bits} {x} to i{to}") } else { format!("{op} i{bits} {x}, {y}") };
            let name = format!("%t{k}");
            let v = run(&write(x.clone(), y.clone()), |n| find(&plain, n));
            plain.push((name.clone(), width, v));
            match names.define(&name, write(names.of(x), names.of(y))) {
                Some(text) => {
                    let v = run(&text, |n| find(&simple, n));
                    simple.push((name.clone(), width, v));
                }
                None => left_out += 1,
            }
            let now = find(&simple, &names.of(name.clone())) & ((1 << width) - 1);
            assert_eq!(now, v, "{name}: {plain:?}");
        }
    }
    assert!(left_out > 1000, "{left_out}");
}
