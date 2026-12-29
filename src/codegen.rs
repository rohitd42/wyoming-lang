//! Generates x86-64 from MIR. Words live in registers as far as there are enough, and
//! else in the stack frame. Nothing here is trusted: a mistake means that the check of
//! the finished bytes fails.
//!
//! In registers and slots, integers fill all 64 bits, by their sign if they have one.
//! No word lives in `rax`, `rcx` or `rdx`: they hold what is needed for a moment. `rsi`
//! and `rdi` are free while something bulky is moved.

mod allocate;
mod branch;
mod heap;
mod value;
#[cfg(test)]
mod tests;

use crate::layout::{COUNT, Home, ROOM, MAX_FRAME, chunks, homes, is_bulky};
use crate::lift::{Cell, Cut};
use crate::llvm::{Word, signature, words};
use crate::mir::{Act, End, Function, IntTy, Local, Operand, Place, Program, Proj, RESULT, Ty};
use crate::pieces::{Pieces, What, usual_cuts};
use crate::same::SMALL;
use crate::syntax::{Res, err};
use crate::x64::{ARGUMENTS, Alu, Cond, Inst, Mem, RAX, RBP, RCX, RDI, RDX, RSI, RSP, Reg, preserved};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Target {
    Function(usize),
    Print,
    Read,
    Panic,
    New,
    Free,
    Grow,
    /// What the runtime calls itself to start a thread.
    Spawn,
    Join,
}

#[derive(Clone, Debug)]
pub enum Item {
    Inst(Inst),
    Label(usize),
    Jump(usize),
    Branch(Cond, usize),
    Call(Target),
    /// Loads the address of the constant with this number.
    Constant(Reg, usize),
    /// The same for a function. Only for the runtime.
    Function(Reg, usize),
}
impl From<Inst> for Item {
    fn from(i: Inst) -> Item {
        Item::Inst(i)
    }
}

/// Part of a frame that pointers may lead to: where it starts, seen from `rbp`, and its
/// size.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Region {
    pub at: i32,
    pub size: u64,
}

/// One function, before it has an address.
#[derive(Clone, Debug, Default)]
pub struct Code {
    pub items: Vec<Item>,
    pub constants: Vec<Rc<[u8]>>,
    pub regions: Vec<Region>,
    /// The region of each local in memory.
    pub owners: Vec<(Local, usize)>,
    /// Hints for the check: where the cuts are. The label is the number of the block.
    pub cuts: Vec<Cut>,
}

/// Where a local is.
#[derive(Clone, Copy, Debug)]
enum Spot {
    Nothing,
    Word(Cell),
    Pair(Cell, Cell),
    /// It always holds this number, so it needs no place.
    Fixed(u64),
    /// In a region of this frame.
    Here(i32),
    /// This holds the address of memory that the caller provides.
    There(Cell),
}

/// Something that can be brought into a register without another one.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Source {
    Cell(Cell),
    Region(i32),
    Number(u64),
}

struct Generator<'a> {
    p: &'a Program,
    f: &'a Function,
    pieces: Pieces,
    out: Code,
    spots: Vec<Spot>,
    /// How much of the frame is in use.
    used: u64,
    labels: usize,
    /// Slots for the words of a call.
    spare: Vec<i32>,
    /// Where the address for a bulky result is kept.
    result: Option<Cell>,
    /// Registers of the caller that are used here, and where they wait.
    saved: Vec<(Reg, i32)>,
    /// Statements that were done along with something before them.
    done: BTreeSet<(usize, usize)>,
    /// The block whose code comes next.
    next: Option<usize>,
    /// Some elements are too large to count with.
    huge: bool,
}

pub fn function(p: &Program, id: usize) -> Res<Code> {
    let f = &p.functions[id];
    let takes = signature(f).0.len();
    if takes > ARGUMENTS.len() {
        return err(f.line, format!("the parameters of '{}' take {takes} registers, but only {} are supported so far", f.name, ARGUMENTS.len()));
    }
    let pieces = Pieces::new(p, f, usual_cuts(f));
    let mut g = Generator {
        p,
        f,
        pieces,
        out: Code::default(),
        spots: vec![],
        used: 0,
        labels: f.blocks.len(),
        spare: vec![],
        result: None,
        saved: vec![],
        done: BTreeSet::new(),
        next: None,
        huge: false,
    };
    g.prologue();
    let order = order(f);
    for (k, b) in order.iter().enumerate() {
        g.next = order.get(k + 1).copied();
        g.out.items.push(Item::Label(*b));
        g.block(*b);
    }
    // A block without instructions starts where the next one does, and only one of them
    // can be a cut. The code gets to the last one anyway.
    let is_next = |i: usize, l: usize| next_is(&g.out.items, i, l);
    let mut cuts = std::mem::take(&mut g.pieces.cuts);
    cuts.retain(|b| order.contains(b));
    let mut here: Option<usize> = None;
    for (i, item) in g.out.items.iter().enumerate() {
        match item {
            Item::Label(l) if cuts.contains(l) => {
                if let Some(old) = here.replace(*l) {
                    cuts.remove(&old);
                }
            }
            Item::Label(_) => {}
            Item::Jump(l) if is_next(i, *l) => {}
            _ => here = None,
        }
    }
    g.out.cuts = cuts.iter().map(|b| g.cut(*b)).collect();
    let frame = g.used.next_multiple_of(16);
    if frame > MAX_FRAME {
        return err(f.line, format!("the variables of '{}' take {frame} bytes, and at most {MAX_FRAME} are supported", f.name));
    }
    if g.huge {
        return err(f.line, format!("'{}' uses values that are too large", f.name));
    }
    let mut code = g.out;
    let start = [Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, frame as i32, true)];
    code.items.splice(0..0, start.map(Item::from));
    // A jump to what comes next anyway does nothing.
    let kept = (0..code.items.len()).filter(|i| !matches!(code.items[*i], Item::Jump(l) if next_is(&code.items, *i, l)));
    code.items = kept.map(|i| code.items[i].clone()).collect();
    Ok(code)
}

/// Whether this label comes right after an item.
fn next_is(items: &[Item], i: usize, label: usize) -> bool {
    items[i + 1..].iter().take_while(|x| matches!(x, Item::Label(_))).any(|x| matches!(x, Item::Label(m) if *m == label))
}

/// The blocks that can be reached, so that most go on with the next one. Those that end
/// the program come last.
fn order(f: &Function) -> Vec<usize> {
    let ends = |b: usize| matches!(f.blocks[b].end.1, End::Panic);
    let (mut out, mut last, mut todo) = (vec![], vec![], vec![0]);
    let mut seen = BTreeSet::new();
    while let Some(b) = todo.pop() {
        if seen.insert(b) {
            if ends(b) { last.push(b) } else { out.push(b) }
            todo.extend(f.blocks[b].end.1.successors().into_iter().rev());
        }
    }
    out.extend(last);
    out
}

fn slot(at: i32) -> Mem {
    Mem::at(RBP, at)
}

impl Generator<'_> {
    fn put(&mut self, i: Inst) {
        self.out.items.push(i.into());
    }
    fn label(&mut self) -> usize {
        self.labels += 1;
        self.labels - 1
    }

    /// Takes part of the frame. Too large ones are refused at the end.
    fn space(&mut self, size: u64) -> i32 {
        self.used = self.used.saturating_add(size.max(1).checked_next_multiple_of(8).unwrap_or(u64::MAX)).min(1 << 30);
        -(self.used as i32)
    }
    fn region(&mut self, size: u64) -> i32 {
        let at = self.space(size);
        self.out.regions.push(Region { at, size: size.max(1) });
        at
    }

    /// Where everything is that is needed from this block on.
    fn cut(&self, block: usize) -> Cut {
        let place = |what| match what {
            What::Result => self.result,
            What::Word(l, k) => match (self.spots[l], k) {
                (Spot::Word(at), _) | (Spot::Pair(at, _), 0) | (Spot::Pair(_, at), _) => Some(at),
                spot => unreachable!("word {k} of {spot:?}"),
            },
            What::Memory(l) => if let Spot::There(at) = self.spots[l] { Some(at) } else { None },
        };
        let words = self.pieces.takes(self.f, Some(block)).into_iter().filter_map(|t| Some((t.0, place(t.0)?))).collect();
        let home = |r: Reg| self.saved.iter().find(|s| s.0 == r).map_or(Cell::Register(r), |s| Cell::Slot(s.1));
        Cut { address: 0, block, words, before: preserved(self.f).map(|r| (r, home(r))).collect() }
    }

    /// Makes room for all locals and puts the parameters there.
    fn prologue(&mut self) {
        let (p, f) = (self.p, self.f);
        let fixed = allocate::fixed(p, f, &self.pieces);
        let skip: BTreeSet<Local> = fixed.keys().copied().chain(branch::only_tested(f, &self.pieces)).collect();
        let mut used = self.used;
        let cells = allocate::allocate(p, f, &self.pieces, &skip, || {
            used += 8;
            -(used as i32)
        });
        self.used = used;
        // Calls with many arguments use registers that belong to the caller.
        let calls = f.blocks.iter().filter_map(|b| if let End::Call { function, .. } = &b.end.1 { Some(*function) } else { None });
        let most = calls.map(|id| signature(&p.functions[id]).0.len()).max().unwrap_or(0);
        let changed = |r: &Reg| ARGUMENTS[..most].contains(r) || cells.values().any(|c| *c == Cell::Register(*r));
        for r in preserved(f).filter(changed).collect::<Vec<_>>() {
            let at = self.space(8);
            self.save(at, r);
            self.saved.push((r, at));
        }
        self.result = cells.get(&What::Result).copied();
        for (l, home) in homes(p, f).into_iter().enumerate() {
            let cell = |k| cells.get(&What::Word(l, k)).copied();
            let spot = match home {
                Home::Nothing => Spot::Nothing,
                Home::Word => match (fixed.get(&l), cell(0)) {
                    (Some(n), _) => Spot::Fixed(*n),
                    (_, Some(c)) => Spot::Word(c),
                    _ => Spot::Nothing,
                },
                Home::Pair => match (cell(0), cell(1)) {
                    (Some(a), Some(n)) => Spot::Pair(a, n),
                    _ => Spot::Nothing,
                },
                Home::Memory(_) if !self.pieces.is_own(f, l) => cells.get(&What::Memory(l)).map_or(Spot::Nothing, |c| Spot::There(*c)),
                Home::Memory(size) => {
                    let at = self.region(size);
                    self.out.owners.push((l, self.out.regions.len() - 1));
                    Spot::Here(at)
                }
            };
            self.spots.push(spot);
        }
        let mut moves = vec![];
        for ((what, _), r) in Pieces::given(f).into_iter().zip(ARGUMENTS) {
            match what {
                What::Word(l, _) if let Spot::Here(at) = self.spots[l] => self.put(Inst::Store { to: slot(at), from: r, size: p.layout(&f.locals[l].ty).0 as u8 }),
                _ => moves.extend(cells.get(&what).map(|c| (*c, Source::Cell(Cell::Register(r))))),
            }
        }
        self.all_at_once(moves);
    }

    fn save(&mut self, at: i32, from: Reg) {
        self.put(Inst::Store { to: slot(at), from, size: 8 });
    }
    fn fetch(&mut self, to: Reg, at: i32) {
        self.put(Inst::Load { to, from: slot(at), size: 8, signed: false });
    }
    fn bring(&mut self, to: Reg, from: Source) {
        match from {
            Source::Cell(Cell::Register(r)) if r == to => {}
            Source::Cell(Cell::Register(r)) => self.put(Inst::Move(to, r)),
            Source::Cell(Cell::Slot(at)) => self.fetch(to, at),
            Source::Region(at) => self.put(Inst::Address(to, slot(at))),
            Source::Number(n) => self.put(Inst::Set(to, n)),
        }
    }
    /// The register that a cell is, or another one that it is loaded to.
    fn held(&mut self, c: Cell, other: Reg) -> Reg {
        match c {
            Cell::Register(r) => r,
            Cell::Slot(at) => {
                self.fetch(other, at);
                other
            }
        }
    }

    /// Moves words so that none is overwritten before it is read. Changes `rax`.
    fn all_at_once(&mut self, moves: Vec<(Cell, Source)>) {
        let mut between = vec![];
        let mut rest = vec![];
        for (to, from) in moves {
            match (to, from) {
                _ if from == Source::Cell(to) => {}
                (Cell::Slot(at), Source::Cell(Cell::Register(r))) => self.save(at, r),
                (Cell::Register(to), Source::Cell(Cell::Register(from))) => between.push((to, from)),
                _ => rest.push((to, from)),
            }
        }
        // `rax` may hold a word itself, which then nobody else waits for.
        for (to, from) in rest.extract_if(.., |m| matches!(m.0, Cell::Slot(_))).collect::<Vec<_>>() {
            self.bring(RAX, from);
            let Cell::Slot(at) = to else { unreachable!() };
            self.save(at, RAX);
        }
        while !between.is_empty() {
            let free = between.iter().position(|(to, _)| between.iter().all(|m| m.1 != *to));
            match free {
                Some(i) => {
                    let (to, from) = between.remove(i);
                    self.put(Inst::Move(to, from));
                }
                None => {
                    // Everybody waits for somebody, so one steps aside.
                    let first = between[0].0;
                    self.put(Inst::Move(RAX, first));
                    between.iter_mut().filter(|m| m.1 == first).for_each(|m| m.1 = RAX);
                }
            }
        }
        for (to, from) in rest {
            let Cell::Register(to) = to else { unreachable!() };
            self.bring(to, from);
        }
    }

    /// Where a place in memory is, and the length of a slice. Uses the two registers if
    /// it has to, the second only for the index of the result.
    fn at(&mut self, place: &Place, base: Reg, index: Reg) -> (Mem, Option<Source>, Ty) {
        let mut ty = self.f.locals[place.local].ty.clone();
        let mut steps = place.proj.as_slice();
        let mut length = None;
        let mut m = match self.spots[place.local] {
            Spot::Here(at) => slot(at),
            Spot::There(c) => Mem::at(self.held(c, base), 0),
            Spot::Nothing | Spot::Fixed(_) => unreachable!("nothing leads to this local"),
            Spot::Word(c) | Spot::Pair(c, _) => {
                if let Spot::Pair(_, n) = self.spots[place.local] {
                    length = Some(Source::Cell(n));
                }
                ty = self.p.project(&ty, &steps[0]);
                steps = &steps[1..];
                Mem::at(self.held(c, base), 0)
            }
        };
        for (k, step) in steps.iter().enumerate() {
            let inner = self.p.project(&ty, step);
            match step {
                Proj::Field(v, i) => m.plus = self.further(m.plus, self.p.offset(&ty, *v, *i)),
                Proj::Index(i) => m = self.element(m, self.spots[*i], &ty, &inner, base, index),
                Proj::Open => {
                    let vec = matches!(ty, Ty::Vec(_));
                    if vec && k + 1 == steps.len() {
                        // The length goes where part of the address might still be.
                        if m.index.is_some_and(|(r, _)| r == index) {
                            self.address(base, m);
                            m = Mem::at(base, 0);
                        }
                        self.put(Inst::Load { to: index, from: Mem { plus: m.plus + COUNT as i32, ..m }, size: 8, signed: false });
                    }
                    self.put(Inst::Load { to: base, from: m, size: 8, signed: false });
                    m = Mem::at(base, 0);
                    (ty, length) = (inner, vec.then_some(Source::Cell(Cell::Register(index))));
                    continue;
                }
                Proj::Deref => unreachable!("this is only the first step"),
            }
            (ty, length) = (inner, None);
        }
        if let Ty::Array(_, n) = &ty {
            length = Some(Source::Number(*n));
        }
        (m, length, ty)
    }
    fn further(&mut self, plus: i32, by: u64) -> i32 {
        i32::try_from(by).ok().and_then(|n| plus.checked_add(n)).unwrap_or_else(|| {
            self.huge = true;
            0
        })
    }
    fn element(&mut self, mut m: Mem, i: Spot, of: &Ty, one: &Ty, base: Reg, index: Reg) -> Mem {
        let size = self.p.layout(one).0;
        let inside = |n: u64| if let Ty::Array(_, len) = of { n < *len } else { n < 1 << 20 };
        if let Spot::Fixed(n) = i && inside(n) {
            m.plus = self.further(m.plus, n.saturating_mul(size));
            return m;
        }
        if m.index.is_some() {
            self.address(base, m);
            m = Mem::at(base, 0);
        }
        let r = match i {
            Spot::Word(c) => self.held(c, index),
            Spot::Fixed(n) => {
                self.put(Inst::Set(index, n));
                index
            }
            _ => unreachable!("an index is a word"),
        };
        m.index = Some(if [1, 2, 4, 8].contains(&size) {
            (r, size as u8)
        } else {
            let size = self.further(0, size);
            self.put(Inst::MultiplyBy(index, r, size, true));
            (index, 1)
        });
        m
    }
    fn address(&mut self, to: Reg, m: Mem) {
        if m.index.is_some() || m.plus != 0 {
            self.put(Inst::Address(to, m));
        } else if m.base != to {
            self.put(Inst::Move(to, m.base));
        }
    }

    fn word_of(&self, o: &Operand) -> Word {
        words(&self.p.operand_ty(self.f, o))[0]
    }
    fn number(&self, o: &Operand) -> Option<u64> {
        match o {
            Operand::Int(n, _) => Some(*n as i64 as u64),
            Operand::Bool(b) => Some(u64::from(*b)),
            Operand::Float(b, _) => Some(*b),
            Operand::Move(l) if let Spot::Fixed(n) = self.spots[*l] => Some(n),
            Operand::Copy(p) if p.proj.is_empty() && let Spot::Fixed(n) = self.spots[p.local] => Some(n),
            _ => None,
        }
    }
    /// The place of a word, unless it is in memory or a number.
    fn cell(&self, o: &Operand) -> Option<Cell> {
        let l = match o {
            Operand::Move(l) => *l,
            Operand::Copy(p) if p.proj.is_empty() => p.local,
            _ => return None,
        };
        if let Spot::Word(c) = self.spots[l] { Some(c) } else { None }
    }
    /// Whether finding this value reads a register.
    fn uses(&self, o: &Operand, r: Reg) -> bool {
        let is = |c: Cell| c == Cell::Register(r);
        let reads = |l: Local| match self.spots[l] {
            Spot::Word(c) | Spot::There(c) => is(c),
            Spot::Pair(a, n) => is(a) || is(n),
            _ => false,
        };
        match o {
            Operand::Move(l) => reads(*l),
            Operand::Copy(p) => reads(p.local) || p.proj.iter().any(|s| matches!(s, Proj::Index(i) if reads(*i))),
            _ => false,
        }
    }

    /// Loads the only word of a value. Might change `rcx` and `rdx`.
    fn word(&mut self, to: Reg, o: &Operand) {
        if let Some(n) = self.number(o) {
            self.put(Inst::Set(to, n));
        } else if let Some(c) = self.cell(o) {
            self.bring(to, Source::Cell(c));
        } else {
            let place = match o {
                Operand::Copy(place) => place.clone(),
                Operand::Move(l) => (*l).into(),
                _ => unreachable!(),
            };
            let (m, _, ty) = self.at(&place, RDX, RCX);
            self.load(to, m, &ty);
        }
    }
    /// A register with the only word of a value: its own, or this one.
    fn word_in(&mut self, o: &Operand, other: Reg) -> Reg {
        if let Some(Cell::Register(r)) = self.cell(o) {
            return r;
        }
        self.word(other, o);
        other
    }
    fn load(&mut self, to: Reg, from: Mem, ty: &Ty) {
        match ty {
            Ty::Int(t) => self.put(Inst::Load { to, from, size: t.bytes() as u8, signed: t.signed && t.bits < 64 }),
            Ty::Float(wide) => self.put(Inst::Load { to, from, size: if *wide { 8 } else { 4 }, signed: false }),
            Ty::Bool => {
                self.put(Inst::Load { to, from, size: 1, signed: false });
                self.put(Inst::With(Alu::And, to, 1, false));
            }
            Ty::Ref(..) | Ty::Box(_) | Ty::Thread(_) => self.put(Inst::Load { to, from, size: 8, signed: false }),
            _ => unreachable!("{ty:?} is not a word"),
        }
    }
    /// Both words of a slice.
    fn pair(&self, o: &Operand) -> (Cell, Cell) {
        match o {
            Operand::Copy(Place { local, .. }) | Operand::Move(local) => match self.spots[*local] {
                Spot::Pair(a, n) => (a, n),
                _ => unreachable!("not a slice"),
            },
            _ => unreachable!("not a slice"),
        }
    }

    /// Puts a word where it belongs. It is in its register already, or else in `rax`, or
    /// in the register of another word.
    fn assign(&mut self, place: &Place, from: Reg) {
        match (self.spots[place.local], place.proj.is_empty()) {
            (Spot::Word(Cell::Register(r)), true) => self.bring(r, Source::Cell(Cell::Register(from))),
            (Spot::Word(Cell::Slot(at)), true) => self.save(at, from),
            (Spot::Nothing | Spot::Fixed(_), true) => {}
            _ => {
                let (to, _, ty) = self.at(place, RDX, RCX);
                self.put(Inst::Store { to, from, size: self.p.layout(&ty).0 as u8 });
            }
        }
    }
    fn assign_pair(&mut self, place: &Place, a: Source, n: Source) {
        if place.proj.is_empty() {
            if let Spot::Pair(to, count) = self.spots[place.local] {
                self.all_at_once(vec![(to, a), (count, n)]);
            }
            return;
        }
        // Finding the place needs the registers that the words may be in.
        let waiting = [a, n].map(|s| match s {
            Source::Cell(Cell::Register(r)) if [RAX, RCX, RDX].contains(&r) => {
                let at = self.space(8);
                self.save(at, r);
                Source::Cell(Cell::Slot(at))
            }
            s => s,
        });
        let to = self.at(place, RDX, RCX).0;
        self.store_pair(to, waiting);
    }
    /// Uses `rax`.
    fn store_pair(&mut self, to: Mem, words: [Source; 2]) {
        for (k, s) in words.into_iter().enumerate() {
            let from = if let Source::Cell(c) = s { self.held(c, RAX) } else { RAX };
            if from == RAX && !matches!(s, Source::Cell(_)) {
                self.bring(RAX, s);
            }
            self.put(Inst::Store { to: Mem { plus: to.plus + 8 * k as i32, ..to }, from, size: 8 });
        }
    }

    /// Where a bulky value is that will be copied. Uses `rsi` and `rcx`, but afterwards
    /// `rcx` is free.
    fn bulk(&mut self, o: &Operand) -> Mem {
        let place = match o {
            Operand::Copy(p) => p.clone(),
            Operand::Move(l) => (*l).into(),
            _ => unreachable!("not in memory"),
        };
        let m = self.at(&place, RSI, RCX).0;
        if m.index.is_some_and(|i| i.0 == RCX) {
            self.address(RSI, m);
            return Mem::at(RSI, 0);
        }
        m
    }
    /// Copies bytes. Uses `rax`, `rcx`, `rsi` and `rdi`.
    fn copy(&mut self, to: Mem, from: Mem, size: u64) {
        if size <= SMALL {
            for (at, size) in chunks(size) {
                let part = |m: Mem| Mem { plus: m.plus + at as i32, ..m };
                self.put(Inst::Load { to: RAX, from: part(from), size: size as u8, signed: false });
                self.put(Inst::Store { to: part(to), from: RAX, size: size as u8 });
            }
            return;
        }
        self.address(RDI, to);
        self.address(RSI, from);
        self.put(Inst::Set(RCX, size));
        self.put(Inst::CopyBytes);
    }
    /// Fills memory with zeros. Uses `rax`, `rcx`, `rdx` and `rdi`.
    fn clear(&mut self, to: Source, size: u64) {
        if size == 0 {
            return;
        }
        self.put(Inst::Set(RAX, 0));
        if size <= SMALL {
            let to = self.memory(to);
            for (at, size) in chunks(size) {
                self.put(Inst::Store { to: Mem { plus: to.plus + at as i32, ..to }, from: RAX, size: size as u8 });
            }
            return;
        }
        self.repeated(to, 1, size);
    }
    fn repeated(&mut self, to: Source, one: u64, count: u64) {
        self.bring(RDI, to);
        self.put(Inst::Set(RCX, count));
        self.put(Inst::Fill(one as u8));
    }
    /// The memory that a bulky local is in. Uses `rdx`.
    fn memory(&mut self, of: Source) -> Mem {
        match of {
            Source::Region(at) => slot(at),
            Source::Cell(c) => Mem::at(self.held(c, RDX), 0),
            Source::Number(_) => unreachable!("a number is not memory"),
        }
    }

    fn block(&mut self, b: usize) {
        let block = &self.f.blocks[b];
        let test = branch::test_at_end(self.f, &self.pieces, b);
        for (i, (_, s)) in block.stmts.iter().enumerate() {
            if test.is_none_or(|t| t.0 != i) && !self.done.contains(&(b, i)) {
                self.stmt(s);
            }
        }
        match (&block.end.1, test) {
            (End::If(_, yes, no), Some((_, r))) => self.branch(r, *yes, *no),
            (end, _) => self.end(end),
        }
    }

    fn end(&mut self, end: &End) {
        match end {
            End::Goto(b) => self.out.items.push(Item::Jump(*b)),
            End::If(c, yes, no) => match self.number(c) {
                Some(n) => self.out.items.push(Item::Jump(if n == 1 { *yes } else { *no })),
                None => {
                    let r = self.word_in(c, RAX);
                    self.put(Inst::With(Alu::Compare, r, 0, false));
                    self.jump(Cond::NotEqual, *yes, *no);
                }
            },
            End::Switch(x, cases, other) => {
                let r = self.word_in(x, RAX);
                let t = self.word_of(x);
                for (n, b) in cases {
                    self.compare(r, *n as i64 as u64, t);
                    self.out.items.push(Item::Branch(Cond::Equal, *b));
                }
                self.out.items.push(Item::Jump(*other));
            }
            End::Call { function, args, to, next } => {
                self.call(*function, args, *to);
                self.out.items.push(Item::Jump(*next));
            }
            End::Print(x, next) => {
                let (a, n) = self.pair(x);
                self.all_at_once(vec![(Cell::Register(RDI), Source::Cell(a)), (Cell::Register(RSI), Source::Cell(n))]);
                self.out.items.extend([Item::Call(Target::Print), Item::Jump(*next)]);
            }
            End::Act { act, args, to, next } => {
                self.act(*act, args, *to);
                self.out.items.push(Item::Jump(*next));
            }
            End::Return => {
                let result = Operand::Copy(RESULT.into());
                match (self.result, self.spots[RESULT]) {
                    (Some(at), _) => {
                        let size = self.p.layout(&self.f.locals[RESULT].ty).0;
                        let from = self.bulk(&result);
                        let to = Mem::at(self.held(at, RDI), 0);
                        self.copy(to, from, size);
                    }
                    (_, Spot::Nothing) => {}
                    (_, Spot::Pair(a, n)) => {
                        self.bring(RAX, Source::Cell(a));
                        self.bring(RDX, Source::Cell(n));
                    }
                    _ => self.word(RAX, &result),
                }
                for (r, at) in self.saved.clone() {
                    self.fetch(r, at);
                }
                [Inst::Move(RSP, RBP), Inst::Pop(RBP), Inst::Return].into_iter().for_each(|i| self.put(i));
            }
            End::Panic => self.out.items.push(Item::Call(Target::Panic)),
            End::Unreachable => self.put(Inst::Trap),
        }
    }

    fn act(&mut self, act: Act, args: &[Operand], to: Local) {
        match act {
            Act::Read => {
                let (a, n) = self.pair(&args[0]);
                self.all_at_once(vec![(Cell::Register(RDI), Source::Cell(a)), (Cell::Register(RSI), Source::Cell(n))]);
                self.out.items.push(Item::Call(Target::Read));
                self.assign(&to.into(), RAX);
            }
            _ => self.on_heap(act, args, &to.into()),
        }
    }

    fn call(&mut self, id: usize, args: &[Operand], to: Local) {
        let result = self.p.functions[id].locals[RESULT].ty.clone();
        let mut from = vec![];
        if is_bulky(&result) {
            let to = self.source_of(to);
            self.clear(to, self.p.layout(&result).0);
            from.push(to);
        }
        // What has to be loaded waits in slots until all of it is there.
        for a in args {
            let ty = self.p.operand_ty(self.f, a);
            match (words(&ty).len(), a) {
                // It has no contents.
                (0, _) => {}
                (2, _) => {
                    let (x, n) = self.pair(a);
                    from.extend([Source::Cell(x), Source::Cell(n)]);
                }
                (_, Operand::Move(l)) if is_bulky(&ty) => from.push(self.source_of(*l)),
                _ if is_bulky(&ty) => {
                    let size = self.p.layout(&ty).0;
                    let at = self.region(size);
                    let bulk = self.bulk(a);
                    self.copy(slot(at), bulk, size);
                    from.push(Source::Region(at));
                }
                _ => from.push(if let Some(n) = self.number(a) {
                    Source::Number(n)
                } else if let Some(c) = self.cell(a) {
                    Source::Cell(c)
                } else {
                    self.word(RAX, a);
                    let k = from.len();
                    while self.spare.len() <= k {
                        let at = self.space(8);
                        self.spare.push(at);
                    }
                    self.save(self.spare[k], RAX);
                    Source::Cell(Cell::Slot(self.spare[k]))
                }),
            }
        }
        self.all_at_once(ARGUMENTS.into_iter().map(Cell::Register).zip(from).collect());
        self.out.items.push(Item::Call(Target::Function(id)));
        let result = |r| Source::Cell(Cell::Register(r));
        match self.spots[to] {
            Spot::Pair(..) => self.assign_pair(&to.into(), result(RAX), result(RDX)),
            _ if is_bulky(&self.f.locals[to].ty) || self.f.locals[to].ty == Ty::Unit => {}
            _ => self.assign(&to.into(), RAX),
        }
    }
    /// The address of a bulky local.
    fn source_of(&self, l: Local) -> Source {
        match self.spots[l] {
            Spot::Here(at) => Source::Region(at),
            Spot::There(c) => Source::Cell(c),
            _ => unreachable!("not in memory"),
        }
    }
}
