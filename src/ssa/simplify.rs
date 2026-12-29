//! Finds instructions that compute what is known under another name. Machine code moves
//! small numbers in and out of whole registers all the time, and without this the two
//! sides of a comparison would look more different than they are.

use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
struct Widened {
    signed: bool,
    from: String,
    bits: u32,
}

#[derive(Default)]
pub struct Names {
    /// Results that have another name.
    same: HashMap<String, String>,
    /// Results of `sext` and `zext`, with the operand and its width.
    widened: HashMap<String, Widened>,
    /// Instructions of this block, by their text.
    seen: HashMap<String, String>,
}

impl Names {
    pub fn enter_block(&mut self) {
        self.seen.clear();
    }
    pub fn of(&self, name: String) -> String {
        self.same.get(&name).cloned().unwrap_or(name)
    }

    /// The instruction to write for a new name, unless there is no need for one.
    pub fn define(&mut self, name: &str, text: String) -> Option<String> {
        let text = match self.simpler(&text) {
            Some(Simpler::Is(value)) => {
                self.same.insert(name.into(), value);
                return None;
            }
            Some(Simpler::Text(t)) => t,
            None => text,
        };
        let pure = ["add ", "sub ", "mul ", "and ", "or ", "xor ", "zext ", "sext ", "trunc ", "icmp ", "getelementptr "];
        if pure.iter().any(|p| text.starts_with(p)) {
            if let Some(old) = self.seen.get(&text) {
                self.same.insert(name.into(), old.clone());
                return None;
            }
            self.seen.insert(text.clone(), name.into());
        }
        if let Some((op @ ("sext" | "zext"), bits, from, _)) = conversion(&text) {
            self.widened.insert(name.into(), Widened { signed: op == "sext", from: from.into(), bits });
        }
        Some(text)
    }

    fn simpler(&self, text: &str) -> Option<Simpler> {
        if let Some((op, bits, value, to)) = conversion(text) {
            if let Some(n) = number(value) {
                return Some(Simpler::Is(constant(if op == "zext" { low(n, bits) } else { signed(n, bits) }, to)));
            }
            let w = self.widened.get(value)?;
            if op != "trunc" {
                // Above a zero there are only zeros, so widening once is enough.
                let same = !w.signed || op == "sext";
                return same.then(|| Simpler::Text(format!("{} i{} {} to i{to}", if w.signed { "sext" } else { "zext" }, w.bits, w.from)));
            }
            return match w.bits.cmp(&to) {
                std::cmp::Ordering::Equal => Some(Simpler::Is(w.from.clone())),
                std::cmp::Ordering::Less => Some(Simpler::Text(format!("{} i{} {} to i{to}", if w.signed { "sext" } else { "zext" }, w.bits, w.from))),
                // The lowest bits come from the operand itself.
                std::cmp::Ordering::Greater => Some(Simpler::Text(format!("trunc i{} {} to i{to}", w.bits, w.from))),
            };
        }
        let (test, rest) = text.strip_prefix("icmp ")?.split_once(' ')?;
        let (a, b) = rest.split_once(' ')?.1.split_once(", ")?;
        if a == b && ["eq", "ne"].contains(&test) {
            return Some(Simpler::Is((test == "eq").to_string()));
        }
        // Whether a flag that was turned into a number is set.
        let w = self.widened.get(a).filter(|w| w.bits == 1 && test == "ne" && b == "0")?;
        Some(Simpler::Is(w.from.clone()))
    }
}

enum Simpler {
    /// Another name, or a constant.
    Is(String),
    Text(String),
}

/// Takes `sext i8 %x to i64` apart.
fn conversion(text: &str) -> Option<(&str, u32, &str, u32)> {
    let mut words = text.split(' ');
    let (op, from, value, "to", to, None) = (words.next()?, words.next()?, words.next()?, words.next()?, words.next()?, words.next()) else { return None };
    let bits = |t: &str| t.strip_prefix('i')?.parse().ok();
    ["sext", "zext", "trunc"].contains(&op).then_some((op, bits(from)?, value, bits(to)?))
}

fn number(s: &str) -> Option<i128> {
    match s {
        "true" => Some(1),
        "false" => Some(0),
        _ => s.parse().ok(),
    }
}
fn low(n: i128, bits: u32) -> i128 {
    n & ((1 << bits) - 1)
}
fn signed(n: i128, bits: u32) -> i128 {
    let n = low(n, bits);
    if n >> (bits - 1) == 1 { n - (1 << bits) } else { n }
}
fn constant(n: i128, bits: u32) -> String {
    if bits == 1 { (low(n, 1) == 1).to_string() } else { signed(n, bits).to_string() }
}
