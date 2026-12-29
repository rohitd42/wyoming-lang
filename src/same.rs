//! Recognises two pieces that do the same thing in the same way, without a solver.
//!
//! Goes through both in step, along every path. Each value gets a number, and two values
//! only get the same one if they are the same operation on the same operands. So does
//! the state of the world, which covers memory and output: it is the last state together
//! with what was done to it. If both sides agree on every branch and end with the same
//! numbers, they are equal. If not, nothing is known, and the solver has to look.

#[cfg(test)]
mod tests;

use std::collections::HashMap;

/// More steps than this are left to the solver.
const MAX_STEPS: usize = 4000;

/// Operations that depend on nothing but their operands, and never go wrong.
const PURE: [&str; 15] =
    ["add ", "sub ", "mul ", "and ", "or ", "xor ", "shl ", "lshr ", "ashr ", "icmp ", "zext ", "sext ", "trunc ", "getelementptr ", "extractvalue "];
const ALSO_PURE: [&str; 2] = ["insertvalue ", "call { i"];

/// Numbers for texts, in which the values are numbers already.
#[derive(Default)]
struct Numbers(HashMap<String, usize>);
impl Numbers {
    fn of(&mut self, text: String) -> usize {
        let next = self.0.len();
        *self.0.entry(text).or_insert(next)
    }
}

struct Function<'a> {
    /// The lines of each block.
    blocks: HashMap<&'a str, Vec<&'a str>>,
    first: &'a str,
}
fn function<'a>(text: &'a str, numbers: &mut Numbers) -> Option<(Function<'a>, Path<'a>)> {
    let mut path = Path { values: HashMap::new(), memory: 0, block: "", from: "", world: 0, steps: 0 };
    let mut f = Function { blocks: HashMap::new(), first: "" };
    let mut now = "";
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix('@') {
            // Constants go by their contents.
            if let Some((name, value)) = rest.split_once(" = private constant ") {
                path.values.insert(&line[..=name.len()], format!("#{}", numbers.of(format!("constant {value}"))));
            }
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
    path.block = f.first;
    Some((f, path))
}

/// How far one side is on some path.
#[derive(Clone)]
struct Path<'a> {
    /// What stands for a name: a number as `#1`, or a constant as it is written.
    values: HashMap<&'a str, String>,
    /// How many pieces of memory were made.
    memory: usize,
    block: &'a str,
    from: &'a str,
    world: usize,
    steps: usize,
}

/// How a path goes on, in numbers.
#[derive(PartialEq)]
enum End<'a> {
    Return(String),
    Branch(String, [&'a str; 2]),
    Undefined,
}

/// Names of values and constants: where they start and end.
fn names(text: &str) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut start = None;
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        match start {
            None if c == '%' || c == '@' => start = Some(i),
            Some(s) if !(c.is_ascii_alphanumeric() || c == '.' || c == '_') => {
                out.push((s, i));
                start = None;
            }
            _ => {}
        }
    }
    out
}

impl<'a> Path<'a> {
    /// The text with numbers for names. Names of functions stay.
    fn numbered(&self, text: &str) -> Option<String> {
        let (mut out, mut end) = (String::new(), 0);
        for (from, to) in names(text) {
            let name = &text[from..to];
            out += &text[end..from];
            end = to;
            match self.values.get(name) {
                Some(v) => out += v,
                None if name.starts_with('@') && !name.starts_with("@bytes.") => out += name,
                None => return None,
            }
        }
        Some(out + &text[end..])
    }

    /// Goes on to the next branch or the end.
    fn walk(&mut self, f: &Function<'a>, numbers: &mut Numbers) -> Option<End<'a>> {
        loop {
            let lines = f.blocks.get(self.block)?;
            // All of these read their operands before any of them is set.
            let mut met = vec![];
            for line in lines.iter().filter(|l| l.contains(" = phi ")) {
                let (name, rest) = line.split_once(" = phi ")?;
                let label = format!(", %{} ]", self.from);
                let value = rest.split("[ ").find_map(|p| p.trim_end_matches(", ").strip_suffix(&label))?;
                met.push((name, self.numbered(value)?));
            }
            self.values.extend(met);
            for line in lines.iter().filter(|l| !l.contains(" = phi ")) {
                self.steps += 1;
                if self.steps > MAX_STEPS {
                    return None;
                }
                if let Some(to) = line.strip_prefix("br label %") {
                    (self.from, self.block) = (self.block, to);
                    break;
                }
                if let Some(rest) = line.strip_prefix("br i1 ") {
                    let mut parts = rest.split(", label %");
                    let c = self.numbered(parts.next()?)?;
                    return Some(End::Branch(format!("{c} {}", self.world), [parts.next()?, parts.next()?]));
                }
                if *line == "unreachable" {
                    return Some(End::Undefined);
                }
                if line.starts_with("ret ") {
                    return Some(End::Return(format!("{} {}", self.numbered(line)?, self.world)));
                }
                let (name, what) = match line.split_once(" = ") {
                    Some((name, what)) if name.starts_with('%') => (Some(name), what),
                    _ => (None, *line),
                };
                let n = if what.starts_with("alloca ") {
                    self.memory += 1;
                    numbers.of(format!("{} {what}", self.memory))
                } else {
                    let text = self.numbered(what)?;
                    if PURE.iter().chain(&ALSO_PURE).any(|p| what.starts_with(p)) && (!what.starts_with("call ") || what.contains(".with.overflow.")) {
                        numbers.of(text)
                    } else if what.starts_with("load ") {
                        numbers.of(format!("{text} in {}", self.world))
                    } else {
                        // Also divisions, which may be undefined.
                        self.world = numbers.of(format!("{text} after {}", self.world));
                        numbers.of(format!("result of {}", self.world))
                    }
                };
                if let Some(name) = name {
                    self.values.insert(name, format!("#{n}"));
                }
            }
        }
    }
}

/// Whether both texts are surely the same function.
pub fn same(a: &str, b: &str) -> bool {
    compare(a, b).unwrap_or(false)
}
fn compare(a: &str, b: &str) -> Option<bool> {
    let line = |t: &str| t.lines().find(|l| l.starts_with("define ")).map(String::from);
    let header = line(a)?;
    if line(b)? != header {
        return Some(false);
    }
    let mut numbers = Numbers::default();
    let start = numbers.of("start".into());
    let ((f, mut x), (g, mut y)) = (function(a, &mut numbers)?, function(b, &mut numbers)?);
    let params = &header[header.find('(')?..];
    for (from, to) in names(params) {
        let n = format!("#{}", numbers.of(format!("parameter {}", &params[from..to])));
        let find = |t: &'_ str| t.find(&params[from..to]).map(|i| (i, i + to - from));
        let ((i, j), (k, l)) = (find(a)?, find(b)?);
        x.values.insert(&a[i..j], n.clone());
        y.values.insert(&b[k..l], n);
    }
    (x.world, y.world) = (start, start);
    let mut todo = vec![(x, y)];
    while let Some((mut x, mut y)) = todo.pop() {
        match (x.walk(&f, &mut numbers)?, y.walk(&g, &mut numbers)?) {
            (End::Branch(c, to), End::Branch(d, on)) if c == d => {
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
            // Whatever happened before, the program is undefined here.
            (End::Undefined, End::Undefined) => {}
            _ => return Some(false),
        }
    }
    Some(true)
}
