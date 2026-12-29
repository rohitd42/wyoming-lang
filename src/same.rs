//! Recognises two pieces that do the same thing, without a solver.
//!
//! Goes through both in step, along every path. Each value gets a number, and two values
//! only get the same one if they are equal by simple rules (see `terms`). So does the
//! state of the world, which covers memory and output: it is the last state together
//! with what was done to it. If both sides agree on every branch and end with the same
//! numbers, they are equal. If not, nothing is known, and the solver has to look.

mod terms;
#[cfg(test)]
mod tests;

use crate::layout::chunks;
use std::collections::{BTreeSet, HashMap};
use terms::{Bits, Id, Right, Terms, Test};

/// More steps than this are left to the solver.
const MAX_STEPS: usize = 4000;
/// Copies and fills up to this size are the same as loads and stores in order.
pub const SMALL: u64 = 64;

struct Function<'a> {
    /// The lines of each block.
    blocks: HashMap<&'a str, Vec<&'a str>>,
    first: &'a str,
    constants: Vec<(&'a str, &'a str)>,
    /// Whether this is what the program means, and not the machine code.
    meant: bool,
}
fn function(text: &str, meant: bool) -> Option<Function<'_>> {
    let mut f = Function { blocks: HashMap::new(), first: "", constants: vec![], meant };
    let mut now = "";
    for line in text.lines() {
        if line.starts_with('@') {
            f.constants.extend(line.split_once(" = private constant "));
        } else if let Some(line) = line.strip_prefix("  ") {
            f.blocks.get_mut(now)?.push(line);
        } else if let Some(name) = line.strip_suffix(':') {
            if f.first.is_empty() {
                f.first = name;
            }
            now = name;
            f.blocks.insert(name, vec![]);
        }
    }
    Some(f)
}

/// How far one side is on some path.
#[derive(Clone, Default)]
struct Path<'a> {
    values: HashMap<&'a str, Id>,
    /// Memory of its own that was not used yet. It gets its number when it is, as it
    /// does not matter in which order it was made.
    unused: HashMap<&'a str, &'a str>,
    /// How many pieces of it were used.
    memory: usize,
    block: &'a str,
    from: &'a str,
    world: Id,
    /// Divisions that would have ended everything if they were undefined.
    divided: BTreeSet<(bool, Id, Id)>,
    /// The pairs that arithmetic with a test gives. Only the second part is ever used, so
    /// that is what they stand for.
    overflows: BTreeSet<Id>,
    /// The memory that was used: where, how many bits, and after which call.
    seen: BTreeSet<(Id, u32, Option<Id>)>,
    /// The state after the last call, which may also never come back.
    called: Option<Id>,
    steps: usize,
}

/// How a path goes on.
#[derive(PartialEq)]
enum End<'a> {
    Return(String),
    Branch(Id, [&'a str; 2]),
    Undefined,
}

/// The number of bits of a type. Pairs are only ever moved as a whole.
fn bits(ty: &str) -> Option<u32> {
    match ty {
        "ptr" => Some(64),
        _ if ty.starts_with('{') => Some(64),
        _ => ty.strip_prefix('i')?.parse().ok(),
    }
}
/// Splits `i64 %t1, 5` or `i64 %t1, i64 5` into types and values.
fn operands(text: &str) -> Option<Vec<(&str, &str)>> {
    let mut out: Vec<(&str, &str)> = vec![];
    for part in text.split(", ").filter(|p| !p.is_empty()) {
        out.push(match part.split_once(' ') {
            Some(pair) => pair,
            None => (out.last()?.0, part),
        });
    }
    Some(out)
}

impl<'a> Path<'a> {
    fn value(&mut self, t: &mut Terms, ty: &str, text: &str) -> Option<Id> {
        let bits = bits(ty)?;
        if let Some((name, what)) = self.unused.remove_entry(text) {
            self.memory += 1;
            self.values.insert(name, t.atom(format!("{what} {}", self.memory), 64));
        }
        if let Some(id) = self.values.get(text) {
            return (t.bits(*id) == bits).then_some(*id);
        }
        match text {
            "true" => Some(t.number(1, 1)),
            "false" => Some(t.number(0, 1)),
            _ if text == "poison" || text.starts_with('@') && !text.starts_with("@bytes.") => Some(t.atom(text.into(), bits)),
            _ => Some(t.number(text.parse::<i128>().ok()? as u64, bits)),
        }
    }
    fn values(&mut self, t: &mut Terms, text: &str) -> Option<Vec<Id>> {
        operands(text)?.into_iter().map(|(ty, v)| self.value(t, ty, v)).collect()
    }
    /// Something changes memory, prints, or may not come back.
    fn act(&mut self, t: &mut Terms, what: String) {
        self.world = t.atom(format!("{what} after #{}", self.world), 64);
    }
    fn load(&mut self, t: &mut Terms, bits: u32, at: Id) -> Id {
        self.seen.insert((at, bits, self.called));
        t.atom(format!("load #{at} in #{}", self.world), bits)
    }
    fn store(&mut self, t: &mut Terms, v: Id, at: Id) {
        self.seen.insert((at, t.bits(v), self.called));
        self.act(t, format!("store #{v} to #{at}"));
    }

    /// The value of a line, or `None` in the middle if it has none.
    fn line(&mut self, t: &mut Terms, meant: bool, what: &str) -> Option<Option<Id>> {
        let (op, rest) = what.split_once(' ')?;
        let two = |s: &mut Self, t: &mut Terms| {
            let all = s.values(t, rest)?;
            if let [a, b] = all[..] { (t.bits(a) == t.bits(b)).then_some((a, b)) } else { None }
        };
        Some(Some(match op {
            "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "lshr" | "ashr" => {
                let (a, b) = two(self, t)?;
                match op {
                    "add" => t.add(a, b),
                    "sub" => t.sub(a, b),
                    "mul" => t.mul(a, b),
                    "and" => t.combine(Bits::And, a, b),
                    "or" => t.combine(Bits::Or, a, b),
                    "xor" => t.combine(Bits::Xor, a, b),
                    "shl" => t.left(a, b),
                    "lshr" => t.right(Right::Unsigned, a, b),
                    _ => t.right(Right::Signed, a, b),
                }
            }
            "udiv" | "urem" | "sdiv" | "srem" => {
                let (a, b) = two(self, t)?;
                let (sign, over) = (op.starts_with('s'), t.known(b));
                if !sign && let Some(v) = t.divide(a, b, op == "urem") {
                    return Some(Some(v));
                }
                let least = u64::MAX >> (64 - t.bits(b));
                let fine = over.is_some_and(|n| n != 0 && !(sign && n == least));
                if !fine && self.divided.insert((sign, a, b)) {
                    self.act(t, format!("divide {sign} #{a} by #{b}"));
                }
                t.atom(format!("{op} #{a} #{b}"), t.bits(a))
            }
            "icmp" => {
                let (how, rest) = rest.split_once(' ')?;
                let all = self.values(t, rest)?;
                let [a, b] = all[..] else { return None };
                let (test, sides, not) = match how {
                    "eq" => (Test::Equal, (a, b), false),
                    "ne" => (Test::Equal, (a, b), true),
                    "ult" => (Test::Below, (a, b), false),
                    "ugt" => (Test::Below, (b, a), false),
                    "uge" => (Test::Below, (a, b), true),
                    "ule" => (Test::Below, (b, a), true),
                    "slt" => (Test::Less, (a, b), false),
                    "sgt" => (Test::Less, (b, a), false),
                    "sge" => (Test::Less, (a, b), true),
                    "sle" => (Test::Less, (b, a), true),
                    _ => return None,
                };
                let v = t.test(test, sides.0, sides.1);
                if not { t.not(v) } else { v }
            }
            // Addresses are numbers here, as they are for the machine.
            "inttoptr" | "ptrtoint" => {
                let (value, to) = rest.split_once(" to ")?;
                let (ty, v) = value.split_once(' ')?;
                self.value(t, ty, v).filter(|_| bits(ty) == Some(64) && bits(to) == Some(64))?
            }
            "zext" | "sext" | "trunc" => {
                let (value, to) = rest.split_once(" to ")?;
                let (ty, v) = value.split_once(' ')?;
                let (v, to) = (self.value(t, ty, v)?, bits(to)?);
                if op == "trunc" { t.cut(v, to) } else { t.extend(op == "sext", v, to) }
            }
            "getelementptr" => {
                let all = self.values(t, rest.strip_prefix("i8, ")?)?;
                let [p, by] = all[..] else { return None };
                if t.bits(by) != 64 {
                    return None;
                }
                t.add(p, by)
            }
            "load" => {
                let (ty, at) = rest.strip_suffix(", align 1").unwrap_or(rest).split_once(", ")?;
                let at = self.values(t, at)?;
                self.load(t, bits(ty)?, at[0])
            }
            "store" => {
                let all = self.values(t, rest.strip_suffix(", align 1").unwrap_or(rest))?;
                let [v, at] = all[..] else { return None };
                self.store(t, v, at);
                return Some(None);
            }
            "extractvalue" | "insertvalue" => {
                // A type, a value, maybe another one, and a position.
                let (ty, rest) = rest.split_once(" } ")?;
                let (first, rest) = rest.split_once(", ")?;
                if ty.ends_with("i1") {
                    let over = *self.values.get(first)?;
                    return (rest == "1" && self.overflows.contains(&over)).then_some(Some(over));
                }
                let whole = if first == "poison" { t.atom("nothing".into(), 64) } else { *self.values.get(first)? };
                if op == "extractvalue" {
                    let parts: Vec<&str> = ty.trim_start_matches("{ ").split(", ").collect();
                    let to = bits(parts.get(rest.parse::<usize>().ok()?)?)?;
                    t.atom(format!("part {rest} of #{whole}"), to)
                } else {
                    let (v, at) = rest.rsplit_once(", ")?;
                    let v = self.values(t, v)?;
                    t.atom(format!("#{whole} with #{} at {at}", v[0]), 64)
                }
            }
            "call" => {
                let open = rest.find('(')?;
                let (ty, name) = rest[..open].rsplit_once(" @")?;
                let args = self.values(t, rest[open + 1..].strip_suffix(')').or(rest[open + 1..].strip_suffix(") noreturn"))?)?;
                if name.contains(".with.overflow.") {
                    let [a, b] = args[..] else { return None };
                    let kind = name.strip_prefix("llvm.")?;
                    let over = t.overflow(kind.starts_with('s'), &kind[1..4], a, b)?;
                    self.overflows.insert(over);
                    return Some(Some(over));
                }
                // An operation on floats: the same for the same operands in the same order.
                if name.starts_with("float.") {
                    let args: Vec<String> = args.iter().map(|a| format!("#{a}")).collect();
                    return Some(Some(t.atom(format!("{name} {}", args.join(" ")), bits(ty)?)));
                }
                let size = args.get(2).and_then(|n| t.known(*n)).filter(|n| *n <= SMALL && meant);
                match (name, size) {
                    // Only what is meant: this makes more of it defined, where the two
                    // overlap, and then the machine has to do just that.
                    ("llvm.memcpy.p0.p0.i64", Some(n)) => {
                        for (at, size) in chunks(n) {
                            let by = t.number(at, 64);
                            let (to, from) = (t.add(args[0], by), t.add(args[1], by));
                            let v = self.load(t, size as u32 * 8, from);
                            self.store(t, v, to);
                        }
                        return Some(None);
                    }
                    ("llvm.memset.p0.i64", Some(n)) if t.known(args[1]) == Some(0) => {
                        for (at, size) in chunks(n) {
                            let (by, zero) = (t.number(at, 64), t.number(0, size as u32 * 8));
                            let to = t.add(args[0], by);
                            self.store(t, zero, to);
                        }
                        return Some(None);
                    }
                    _ => {}
                }
                let args: Vec<String> = args.iter().map(|a| format!("#{a}")).collect();
                self.act(t, format!("call {name} {}", args.join(" ")));
                self.called = Some(self.world);
                if ty == "void" {
                    return Some(None);
                }
                t.atom(format!("result of #{}", self.world), bits(ty)?)
            }
            _ => return None,
        }))
    }

    /// Goes on to the next branch or the end.
    fn walk(&mut self, f: &Function<'a>, t: &mut Terms) -> Option<End<'a>> {
        loop {
            let lines = f.blocks.get(self.block)?;
            // All of these read their operands before any of them is set.
            let mut met = vec![];
            for line in lines.iter().filter(|l| l.contains(" = phi ")) {
                let (name, rest) = line.split_once(" = phi ")?;
                let label = format!(", %{} ]", self.from);
                let (ty, rest) = rest.split_once(" [ ")?;
                let value = rest.split("[ ").find_map(|p| p.trim_end_matches(", ").strip_suffix(&label))?;
                met.push((name, self.value(t, ty, value)?));
            }
            self.values.extend(met);
            let mut end = None;
            for line in lines.iter().filter(|l| !l.contains(" = phi ")) {
                self.steps += 1;
                if self.steps > MAX_STEPS {
                    return None;
                }
                if let Some(to) = line.strip_prefix("br label %") {
                    end = Some(to);
                } else if let Some(rest) = line.strip_prefix("br i1 ") {
                    let mut parts = rest.split(", label %");
                    let c = self.value(t, "i1", parts.next()?)?;
                    let (yes, no) = (parts.next()?, parts.next()?);
                    match t.known(c) {
                        Some(n) => end = Some(if n == 1 { yes } else { no }),
                        None => return Some(End::Branch(c, [yes, no])),
                    }
                } else if *line == "unreachable" {
                    return Some(End::Undefined);
                } else if let Some(rest) = line.strip_prefix("ret ") {
                    let v = match rest.rsplit_once(' ') {
                        Some((ty, v)) => format!("{ty} #{}", self.value(t, ty, v)?),
                        None => rest.into(),
                    };
                    return Some(End::Return(format!("{v} #{}", self.world)));
                } else {
                    let (name, what) = match line.split_once(" = ") {
                        Some((name, what)) if name.starts_with('%') => (Some(name), what),
                        _ => (None, *line),
                    };
                    if let Some(name) = name && what.starts_with("alloca ") {
                        self.unused.insert(name, what);
                        continue;
                    }
                    let v = self.line(t, f.meant, what)?;
                    if let Some(name) = name {
                        self.values.insert(name, v?);
                    }
                }
            }
            (self.from, self.block) = (self.block, end?);
        }
    }
}

/// Whether the machine code surely does what is meant.
pub fn same(meant: &str, found: &str) -> bool {
    compare(meant, found).unwrap_or(false)
}
fn header(text: &str) -> Option<&str> {
    text.lines().find(|l| l.starts_with("define "))
}
/// Each with its type.
fn parameters(text: &str) -> Option<Vec<&str>> {
    let line = header(text)?;
    Some(line[line.find('(')? + 1..].strip_suffix(") {")?.split(", ").filter(|p| !p.is_empty()).collect())
}
fn compare(a: &str, b: &str) -> Option<bool> {
    if header(a)? != header(b)? {
        return Some(false);
    }
    let mut t = Terms::default();
    let (f, g) = (function(a, true)?, function(b, false)?);
    let world = t.atom("start".into(), 64);
    let mut begin = |text: &'_ str, f: &Function| -> Option<Vec<Id>> {
        let mut ids = vec![];
        for part in parameters(text)? {
            let (ty, name) = part.split_once(' ')?;
            ids.push(t.atom(format!("parameter {name}"), bits(ty)?));
        }
        ids.extend(f.constants.iter().map(|c| t.atom(format!("constant {}", c.1), 64)));
        Some(ids)
    };
    let (p, q) = (begin(a, &f)?, begin(b, &g)?);
    let mut x = Path { block: f.first, world, ..Path::default() };
    let mut y = Path { block: g.first, world, ..Path::default() };
    x.values = parameters(a)?.into_iter().filter_map(|p| Some(p.split_once(' ')?.1)).chain(f.constants.iter().map(|c| c.0)).zip(p).collect();
    y.values = parameters(b)?.into_iter().filter_map(|p| Some(p.split_once(' ')?.1)).chain(g.constants.iter().map(|c| c.0)).zip(q).collect();
    let mut todo = vec![(x, y)];
    while let Some((mut x, mut y)) = todo.pop() {
        let ends = (x.walk(&f, &mut t)?, y.walk(&g, &mut t)?);
        // The program is undefined here, whatever happens. But if it called something
        // before, that may never come back.
        if ends.0 == End::Undefined && x.called.is_none() {
            continue;
        }
        // Loads leave no trace, but they may go wrong.
        if !y.seen.is_subset(&x.seen) {
            return Some(false);
        }
        match ends {
            (End::Undefined, _) if x.world == y.world => {}
            (End::Branch(c, to), End::Branch(d, mut on)) if x.world == y.world => {
                if t.not(c) == d {
                    on.swap(0, 1);
                } else if c != d {
                    return Some(false);
                }
                for (p, q) in to.into_iter().zip(on) {
                    let (mut x, mut y) = (x.clone(), y.clone());
                    (x.from, x.block) = (x.block, p);
                    (y.from, y.block) = (y.block, q);
                    todo.push((x, y));
                }
                if todo.len() > 64 {
                    return None;
                }
            }
            (End::Return(c), End::Return(d)) if c == d => {}
            _ => return Some(false),
        }
    }
    Some(true)
}
