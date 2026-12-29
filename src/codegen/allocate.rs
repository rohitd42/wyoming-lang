//! Decides which words live in registers. The most used ones choose first.

use crate::layout::{Home, is_bulky};
use crate::lift::Cell;
use crate::llvm::words;
use crate::mir::{Act, End, Function, Local, Operand, Place, Program, RESULT, Rvalue, Stmt, Ty};
use crate::pieces::{Pieces, What, backwards, backwards_end};
use crate::x64::{ARGUMENTS, RDI, RSI, Reg, preserved};
use std::collections::{BTreeMap, BTreeSet};

/// Those that callees may change. `rax`, `rcx` and `rdx` are for work in progress.
const SHORT: [Reg; 6] = [Reg(8), Reg(9), Reg(10), Reg(11), RSI, RDI];

/// The words that need a place: of values, and the addresses of memory of the caller.
struct Words<'a> {
    f: &'a Function,
    pieces: &'a Pieces,
}
impl Words<'_> {
    fn of(&self, l: Local) -> Vec<What> {
        match self.pieces.homes[l] {
            Home::Word => vec![What::Word(l, 0)],
            Home::Pair => vec![What::Word(l, 0), What::Word(l, 1)],
            Home::Memory(_) if !self.pieces.is_own(self.f, l) => vec![What::Memory(l)],
            _ => vec![],
        }
    }
    fn all(&self, ls: &BTreeSet<Local>) -> Vec<What> {
        ls.iter().flat_map(|l| self.of(*l)).collect()
    }
}

#[derive(Default)]
struct Wishes {
    apart: BTreeMap<What, BTreeSet<What>>,
    never: BTreeMap<What, BTreeSet<Reg>>,
    /// Better in the same register, as one is copied to the other.
    together: Vec<(What, What)>,
    liked: BTreeMap<What, Vec<Reg>>,
    weight: BTreeMap<What, u64>,
}
impl Wishes {
    fn conflict(&mut self, a: What, b: What) {
        if a != b {
            self.apart.entry(a).or_default().insert(b);
            self.apart.entry(b).or_default().insert(a);
        }
    }
    fn avoid(&mut self, all: &[What], registers: &[Reg]) {
        for w in all {
            self.never.entry(*w).or_default().extend(registers);
        }
    }
}

/// The word that a plain copy reads.
fn source(r: &Rvalue) -> Option<Local> {
    match r {
        Rvalue::Use(Operand::Move(l)) => Some(*l),
        Rvalue::Use(Operand::Copy(Place { local, proj })) if proj.is_empty() => Some(*local),
        _ => None,
    }
}
/// Whether this may use `rsi` and `rdi` on the way.
fn is_large(p: &Program, f: &Function, s: &Stmt) -> bool {
    match s {
        Stmt::Assign(place, _) => is_bulky(&p.place_ty(f, place)),
        Stmt::Unpack(_, _, to) => to.iter().any(|t| is_bulky(&f.locals[t.1].ty)),
        _ => false,
    }
}

/// How many loops each block is in.
pub fn depths(f: &Function) -> Vec<u32> {
    let mut before = vec![vec![]; f.blocks.len()];
    for (b, block) in f.blocks.iter().enumerate() {
        block.end.1.successors().into_iter().for_each(|n| before[n].push(b));
    }
    let mut depth = vec![0; f.blocks.len()];
    // Depth first. An edge to a block that is still open closes a loop.
    let (mut open, mut seen) = (BTreeSet::new(), BTreeSet::new());
    let mut stack = vec![(0, false)];
    let mut loops: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    while let Some((b, done)) = stack.pop() {
        if done {
            open.remove(&b);
        } else if seen.insert(b) {
            open.insert(b);
            stack.push((b, true));
            for n in f.blocks[b].end.1.successors() {
                if open.contains(&n) {
                    let inside = loops.entry(n).or_insert_with(|| BTreeSet::from([n]));
                    let mut todo = vec![b];
                    while let Some(x) = todo.pop() {
                        if inside.insert(x) {
                            todo.extend(&before[x]);
                        }
                    }
                } else {
                    stack.push((n, false));
                }
            }
        }
    }
    loops.values().flatten().for_each(|b| depth[*b] += 1);
    depth
}

/// A place for every word that is ever used. `slot` makes new ones in the frame.
pub fn allocate(p: &Program, f: &Function, pieces: &Pieces, skip: &BTreeSet<Local>, mut slot: impl FnMut() -> i32) -> BTreeMap<What, Cell> {
    let ws = Words { f, pieces };
    let mut w = Wishes::default();
    let depths = depths(f);
    let bulky_result = is_bulky(&f.locals[RESULT].ty);
    let used = |w: &mut Wishes, read: &BTreeSet<Local>, ds: &[Local], cost: u64| {
        for x in ws.all(read).into_iter().chain(ds.iter().flat_map(|l| ws.of(*l))) {
            *w.weight.entry(x).or_default() += cost;
        }
    };
    for (b, block) in f.blocks.iter().enumerate() {
        let cost = 10u64.pow(depths[b].min(6));
        let mut now: BTreeSet<Local> = block.end.1.successors().iter().flat_map(|n| pieces.needed(*n).iter().copied()).collect();
        let after = ws.all(&now);
        let mut reads = BTreeSet::new();
        backwards_end(&block.end.1, &pieces.homes, &mut reads);
        match &block.end.1 {
            End::Call { function, args, to, .. } => {
                let across: Vec<What> = after.iter().copied().filter(|x| !matches!(x, What::Word(l, _) if l == to)).collect();
                w.avoid(&across, &SHORT);
                let callee = &p.functions[*function];
                let kept: Vec<Reg> = preserved(callee).collect();
                w.avoid(&across, &preserved(f).filter(|r| !kept.contains(r)).collect::<Vec<_>>());
                let result = &callee.locals[RESULT].ty;
                if is_bulky(result) || args.iter().any(|a| is_bulky(&p.operand_ty(f, a))) {
                    w.avoid(&ws.all(&reads), &[RSI, RDI]);
                }
                for d in ws.of(*to) {
                    across.iter().for_each(|x| w.conflict(d, *x));
                    ws.of(*to).iter().for_each(|x| w.conflict(d, *x));
                }
                let mut next = usize::from(is_bulky(result));
                for a in args {
                    let count = words(&p.operand_ty(f, a)).len();
                    if let Some(l) = source(&Rvalue::Use(a.clone())) {
                        for (k, x) in ws.of(l).into_iter().enumerate() {
                            w.liked.entry(x).or_default().extend(ARGUMENTS.get(next + k));
                        }
                    }
                    next += count;
                }
            }
            End::Print(..) => w.avoid(&after, &SHORT),
            End::Act { act, to, .. } => {
                let across: Vec<What> = after.iter().copied().filter(|x| !matches!(x, What::Word(l, _) if l == to)).collect();
                w.avoid(&across, &SHORT);
                // Apart from the runtime, some use their arguments again after its call.
                let around = if *act == Act::Read { vec![] } else { ws.all(&reads) };
                w.avoid(&around, &SHORT);
                if *act == Act::Take {
                    // This has its value before the memory is given back.
                    w.avoid(&ws.of(*to), &SHORT);
                }
                for d in ws.of(*to) {
                    across.iter().chain(&around).chain(&ws.of(*to)).for_each(|x| w.conflict(d, *x));
                }
            }
            End::Return if bulky_result => w.avoid(&ws.all(&reads), &[RSI, RDI]),
            _ => {}
        }
        backwards_end(&block.end.1, &pieces.homes, &mut now);
        used(&mut w, &reads, &[], cost);
        for (_, s) in block.stmts.iter().rev() {
            let after = now.clone();
            backwards(s, &pieces.homes, &mut now);
            let mut reads = BTreeSet::new();
            backwards(s, &pieces.homes, &mut reads);
            let (sets, from): (Vec<Local>, Option<Local>) = match s {
                Stmt::Assign(place, r) if place.proj.is_empty() => (vec![place.local], source(r)),
                Stmt::Unpack(_, _, to) => (to.iter().map(|t| t.1).collect(), None),
                _ => (vec![], None),
            };
            used(&mut w, &reads, &sets, cost);
            let mut others = ws.all(&after);
            if matches!(s, Stmt::Unpack(..)) {
                // One is set before the next one is read.
                others.extend(ws.all(&reads));
            }
            let defined: Vec<What> = sets.iter().flat_map(|l| ws.of(*l)).collect();
            for d in &defined {
                for x in others.iter().chain(&defined) {
                    let copied = matches!((d, x), (What::Word(_, i), What::Word(l, j)) if i == j && Some(*l) == from);
                    if copied {
                        w.together.push((*d, *x));
                    } else {
                        w.conflict(*d, *x);
                    }
                }
                if let Some(l) = from {
                    let same = ws.of(l).into_iter().filter(|x| matches!((d, x), (What::Word(_, i), What::Word(_, j)) if i == j));
                    w.together.extend(same.map(|x| (*d, x)));
                }
            }
            if is_large(p, f, s) {
                let all: Vec<What> = ws.all(&after).into_iter().chain(ws.all(&reads)).collect();
                w.avoid(&all, &[RSI, RDI]);
            }
        }
    }

    // At a cut, every word is looked at by itself.
    for c in &pieces.cuts {
        let all = ws.all(pieces.needed(*c));
        all.iter().for_each(|x| all.iter().for_each(|y| w.conflict(*x, *y)));
    }

    // Parameters arrive all at once.
    let given = Pieces::given(f);
    let mut arriving: Vec<What> = given.iter().map(|g| g.0).collect();
    arriving.retain(|x| !matches!(x, What::Word(l, _) if matches!(pieces.homes[*l], Home::Memory(_))));
    let first = ws.all(pieces.needed(0));
    for x in &arriving {
        arriving.iter().chain(&first).for_each(|y| w.conflict(*x, *y));
    }
    for ((x, _), r) in given.iter().zip(ARGUMENTS) {
        w.liked.entry(*x).or_default().push(r);
    }
    if bulky_result {
        // Its address is needed until the end.
        let all: Vec<What> = w.weight.keys().copied().collect();
        all.iter().for_each(|x| w.conflict(What::Result, *x));
        w.weight.insert(What::Result, 1);
        w.avoid(&[What::Result], &SHORT);
    }

    let own: Vec<Reg> = preserved(f).collect();
    let mut order: Vec<(u64, What)> = w.weight.iter().map(|(x, n)| (*n, *x)).filter(|x| !matches!(x.1, What::Word(l, _) if skip.contains(&l))).collect();
    order.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let mut out: BTreeMap<What, Cell> = BTreeMap::new();
    let mut opened: BTreeSet<Reg> = BTreeSet::new();
    for (weight, x) in order {
        let taken: BTreeSet<Reg> = w.apart.get(&x).into_iter().flatten().filter_map(|y| if let Some(Cell::Register(r)) = out.get(y) { Some(*r) } else { None }).collect();
        let never = w.never.get(&x).cloned().unwrap_or_default();
        let fine = |r: &Reg| !taken.contains(r) && !never.contains(r);
        let friends = w.together.iter().filter_map(|(a, b)| if *a == x { Some(b) } else if *b == x { Some(a) } else { None });
        let friends = friends.filter_map(|y| if let Some(Cell::Register(r)) = out.get(y) { Some(*r) } else { None });
        let liked = w.liked.get(&x).into_iter().flatten().copied();
        // Using another register of the caller means to save it.
        let own = own.iter().copied().filter(|r| opened.contains(r) || weight > 3);
        let usable: Vec<Reg> = SHORT.into_iter().chain(own).collect();
        let choice = friends.chain(liked).filter(|r| usable.contains(r)).chain(usable.iter().copied()).find(fine);
        out.insert(x, match choice {
            Some(r) => {
                opened.insert(r);
                Cell::Register(r)
            }
            None => Cell::Slot(slot()),
        });
    }
    out
}

/// Locals that always hold the same number, and that no cut needs.
pub fn fixed(p: &Program, f: &Function, pieces: &Pieces) -> BTreeMap<Local, u64> {
    let mut sets = vec![0; f.locals.len()];
    let mut out = BTreeMap::new();
    f.param_locals().for_each(|l| sets[l] += 2);
    for b in &f.blocks {
        for (_, s) in &b.stmts {
            match s {
                Stmt::Assign(place, r) if place.proj.is_empty() => {
                    let l = place.local;
                    sets[l] += 1;
                    let n = match r {
                        Rvalue::Use(Operand::Int(n, _)) => Some(*n as i64 as u64),
                        Rvalue::Use(Operand::Bool(b)) => Some(u64::from(*b)),
                        Rvalue::Use(Operand::Float(b, _)) => Some(*b),
                        Rvalue::Len(q) => if let Ty::Array(_, n) = p.place_ty(f, q) { Some(n) } else { None },
                        _ => None,
                    };
                    if let (Some(n), Home::Word) = (n, pieces.homes[l]) {
                        out.insert(l, n);
                    }
                }
                Stmt::Unpack(_, _, to) => to.iter().for_each(|t| sets[t.1] += 1),
                _ => {}
            }
        }
        if let End::Call { to, .. } | End::Act { to, .. } = &b.end.1 {
            sets[*to] += 1;
        }
    }
    let needed: BTreeSet<Local> = pieces.cuts.iter().flat_map(|c| pieces.needed(*c).iter().copied()).collect();
    out.retain(|l, _| sets[*l] == 1 && *l != RESULT && !needed.contains(l));
    out
}
