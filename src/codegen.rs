//! Generates x86-64 from MIR. Every local lives in the stack frame and is loaded where
//! it is used, so the result is slow but regular. Nothing here is trusted: a mistake
//! means that the check of the finished bytes fails.
//!
//! In registers and slots, integers fill all 64 bits, by their sign if they have one.

mod value;

use crate::layout::{Home, MAX_FRAME, builds_in_place, homes, is_bulky};
use crate::lift::{Cell, Cut};
use crate::llvm::{Word, signature, words};
use crate::mir::{End, Function, IntTy, Local, Operand, Place, Program, Proj, RESULT, Ty};
use crate::pieces::{Pieces, What, usual_cuts};
use crate::syntax::{Res, err};
use crate::x64::{ARGUMENTS, Alu, Cond, Inst, Mem, RAX, RBP, RCX, RDI, RDX, RSI, RSP, Reg, preserved};
use std::rc::Rc;

/// Holds an address while it is worked out.
const BASE: Reg = Reg(8);
const INDEX: Reg = Reg(9);
const SIZE: Reg = Reg(10);
const COUNT: Reg = Reg(11);

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Target {
    Function(usize),
    Print,
    Panic,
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

/// Where a local is. Numbers are offsets from `rbp`.
#[derive(Clone, Copy, Debug)]
enum Spot {
    Nothing,
    Word(i32),
    Pair(i32, i32),
    /// In a region of this frame.
    Here(i32),
    /// The slot holds the address of memory that the caller provides.
    There(i32),
}

/// Something that can be loaded into a register at the very end.
#[derive(Clone, Copy, Debug)]
enum Source {
    Slot(i32),
    Region(i32),
    Number(u64),
}

struct Generator<'a> {
    p: &'a Program,
    f: &'a Function,
    out: Code,
    spots: Vec<Spot>,
    /// How much of the frame is in use.
    used: u64,
    labels: usize,
    /// Slots for the words of a call.
    spare: Vec<i32>,
    /// Where the address for a bulky result is kept.
    result: Option<i32>,
    /// Registers of the caller that are used here, and where they wait.
    saved: Vec<(Reg, i32)>,
}

pub fn function(p: &Program, id: usize) -> Res<Code> {
    let f = &p.functions[id];
    let takes = signature(f).0.len();
    if takes > ARGUMENTS.len() {
        return err(f.line, format!("the parameters of '{}' take {takes} registers, but only {} are supported so far", f.name, ARGUMENTS.len()));
    }
    let mut g = Generator { p, f, out: Code::default(), spots: vec![], used: 0, labels: f.blocks.len(), spare: vec![], result: None, saved: vec![] };
    g.prologue();
    for (b, block) in f.blocks.iter().enumerate() {
        g.out.items.push(Item::Label(b));
        for (_, s) in &block.stmts {
            g.stmt(s);
        }
        g.end(&block.end.1);
    }
    // A block without instructions starts where the next one does, and only one of them
    // can be a cut. The code gets to the last one anyway.
    let is_next = |i: usize, l: usize| next_is(&g.out.items, i, l);
    let mut cuts = usual_cuts(f);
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
    let pieces = Pieces::new(p, f, cuts);
    g.out.cuts = pieces.cuts.iter().map(|b| g.cut(&pieces, *b)).collect();
    let frame = g.used.next_multiple_of(16);
    if frame > MAX_FRAME {
        return err(f.line, format!("the variables of '{}' take {frame} bytes, and at most {MAX_FRAME} are supported", f.name));
    }
    let mut code = g.out;
    let start = [Inst::Push(RBP), Inst::Move(RBP, RSP), Inst::With(Alu::Sub, RSP, frame as i32)];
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

fn slot(at: i32) -> Mem {
    Mem { base: RBP, plus: at }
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
    fn cut(&self, pieces: &Pieces, block: usize) -> Cut {
        let place = |what| match what {
            What::Result => Some(self.result.unwrap()),
            What::Word(l, k) => match (self.spots[l], k) {
                (Spot::Word(at), _) | (Spot::Pair(at, _), 0) | (Spot::Pair(_, at), _) => Some(at),
                spot => unreachable!("word {k} of {spot:?}"),
            },
            What::Memory(l) => if let Spot::There(at) = self.spots[l] { Some(at) } else { None },
        };
        let words = pieces.takes(self.f, Some(block)).into_iter().filter_map(|t| Some((t.0, Cell::Slot(place(t.0)?)))).collect();
        let home = |r: Reg| self.saved.iter().find(|s| s.0 == r).map_or(Cell::Register(r), |s| Cell::Slot(s.1));
        Cut { address: 0, block, words, before: preserved(self.f).map(|r| (r, home(r))).collect() }
    }

    /// Makes room for all locals and stores the parameters.
    fn prologue(&mut self) {
        // Calls with many arguments use registers that belong to the caller.
        let calls = self.f.blocks.iter().filter_map(|b| if let End::Call { function, .. } = &b.end.1 { Some(*function) } else { None });
        let most = calls.map(|id| signature(&self.p.functions[id]).0.len()).max().unwrap_or(0);
        for r in preserved(self.f).filter(|r| ARGUMENTS[..most].contains(r)).collect::<Vec<_>>() {
            let at = self.space(8);
            self.save(at, r);
            self.saved.push((r, at));
        }
        let mut registers = ARGUMENTS.into_iter();
        if is_bulky(&self.f.locals[RESULT].ty) {
            let at = self.space(8);
            self.save(at, registers.next().unwrap());
            self.result = Some(at);
        }
        for (l, home) in homes(self.p, self.f).into_iter().enumerate() {
            let ty = &self.f.locals[l].ty;
            let given = self.f.param_locals().contains(&l);
            let count = if given { words(ty).len() } else { 0 };
            let from: Vec<Reg> = registers.by_ref().take(count).collect();
            let spot = match home {
                Home::Nothing => Spot::Nothing,
                Home::Word => Spot::Word(self.space(8)),
                Home::Pair => Spot::Pair(self.space(8), self.space(8)),
                Home::Memory(_) if given && is_bulky(ty) => Spot::There(self.space(8)),
                Home::Memory(size) => {
                    let at = self.region(size);
                    self.out.owners.push((l, self.out.regions.len() - 1));
                    Spot::Here(at)
                }
            };
            match (spot, from.as_slice()) {
                (Spot::Word(at) | Spot::There(at), [r]) => self.save(at, *r),
                (Spot::Pair(a, n), [r, s]) => {
                    self.save(a, *r);
                    self.save(n, *s);
                }
                (Spot::Here(at), [r]) => self.put(Inst::Store { to: slot(at), from: *r, size: self.p.layout(ty).0 as u8 }),
                _ => {}
            }
            self.spots.push(spot);
        }
    }

    fn save(&mut self, at: i32, from: Reg) {
        self.put(Inst::Store { to: slot(at), from, size: 8 });
    }
    fn fetch(&mut self, to: Reg, at: i32) {
        self.put(Inst::Load { to, from: slot(at), size: 8, signed: false });
    }
    fn bring(&mut self, to: Reg, from: Source) {
        match from {
            Source::Slot(at) => self.fetch(to, at),
            Source::Region(at) => self.put(Inst::Address(to, slot(at))),
            Source::Number(n) => self.put(Inst::Set(to, n)),
        }
    }

    /// Where a place in memory is, and the length of a slice. Uses `BASE`, `INDEX` and
    /// `SIZE`.
    fn at(&mut self, place: &Place) -> (Mem, Option<Source>, Ty) {
        let mut ty = self.f.locals[place.local].ty.clone();
        let mut steps = place.proj.as_slice();
        let mut length = None;
        let mut m = Mem { base: BASE, plus: 0 };
        match self.spots[place.local] {
            Spot::Here(at) => m = slot(at),
            Spot::There(at) => self.fetch(BASE, at),
            Spot::Nothing => unreachable!("nothing leads to this local"),
            Spot::Word(at) | Spot::Pair(at, _) => {
                self.fetch(BASE, at);
                if let Spot::Pair(_, n) = self.spots[place.local] {
                    length = Some(Source::Slot(n));
                }
                ty = self.p.project(&ty, &Proj::Deref);
                steps = &steps[1..];
            }
        }
        for step in steps {
            let inner = self.p.project(&ty, step);
            match step {
                Proj::Field(v, i) => m.plus += self.p.offset(&ty, *v, *i) as i32,
                Proj::Index(i) => {
                    let Spot::Word(i) = self.spots[*i] else { unreachable!("an index is in a slot") };
                    self.address(BASE, m);
                    self.fetch(INDEX, i);
                    self.advance(BASE, INDEX, &inner);
                    m = Mem { base: BASE, plus: 0 };
                }
                Proj::Deref => unreachable!("references are not inside of anything"),
            }
            (ty, length) = (inner, None);
        }
        if let Ty::Array(_, n) = &ty {
            length = Some(Source::Number(*n));
        }
        (m, length, ty)
    }
    /// `to += count * size`
    fn advance(&mut self, to: Reg, count: Reg, ty: &Ty) {
        self.put(Inst::Set(SIZE, self.p.layout(ty).0));
        self.put(Inst::Multiply(count, SIZE));
        self.put(Inst::Binary(Alu::Add, to, count));
    }
    fn address(&mut self, to: Reg, m: Mem) {
        if m != (Mem { base: to, plus: 0 }) {
            self.put(if m.plus == 0 { Inst::Move(to, m.base) } else { Inst::Address(to, m) });
        }
    }

    fn word_of(&self, o: &Operand) -> Word {
        words(&self.p.operand_ty(self.f, o))[0]
    }

    /// Loads the only word of a value.
    fn word(&mut self, to: Reg, o: &Operand) {
        match o {
            Operand::Int(n, _) => self.put(Inst::Set(to, *n as i64 as u64)),
            Operand::Bool(b) => self.put(Inst::Set(to, u64::from(*b))),
            Operand::Unit => unreachable!(),
            Operand::Copy(place) => match (self.spots[place.local], place.proj.is_empty()) {
                (Spot::Word(at), true) => self.fetch(to, at),
                _ => {
                    let (m, _, ty) = self.at(place);
                    self.load(to, m, &ty);
                }
            },
            Operand::Move(l) => self.word(to, &Operand::Copy((*l).into())),
        }
    }
    fn load(&mut self, to: Reg, from: Mem, ty: &Ty) {
        match ty {
            Ty::Int(t) => self.put(Inst::Load { to, from, size: t.bytes() as u8, signed: t.signed && t.bits < 64 }),
            Ty::Bool => {
                self.put(Inst::Load { to, from, size: 1, signed: false });
                self.put(Inst::With(Alu::And, to, 1));
            }
            _ => unreachable!("{ty:?} is not a word"),
        }
    }
    /// Both words of a slice.
    fn pair(&self, o: &Operand) -> (i32, i32) {
        match o {
            Operand::Copy(Place { local, .. }) | Operand::Move(local) => match self.spots[*local] {
                Spot::Pair(a, n) => (a, n),
                _ => unreachable!("not a slice"),
            },
            _ => unreachable!("not a slice"),
        }
    }

    /// The address of a bulky value.
    fn bulk(&mut self, to: Reg, o: &Operand) {
        let place = match o {
            Operand::Copy(p) => p.clone(),
            Operand::Move(l) => (*l).into(),
            _ => unreachable!("not in memory"),
        };
        let m = self.at(&place).0;
        self.address(to, m);
    }

    /// Stores `rax`, and for slices `rdx`.
    fn assign(&mut self, place: &Place) {
        match (self.spots[place.local], place.proj.is_empty()) {
            (Spot::Word(at), true) => self.save(at, RAX),
            (Spot::Pair(a, n), true) => {
                self.save(a, RAX);
                self.save(n, RDX);
            }
            (Spot::Nothing, true) => {}
            _ => {
                let (to, _, ty) = self.at(place);
                self.put(Inst::Store { to, from: RAX, size: self.p.layout(&ty).0 as u8 });
            }
        }
    }

    /// Copies a bulky value to an address.
    fn copy(&mut self, to: Mem, from: &Operand, size: u64) {
        if size > 0 {
            // `to` may be in `BASE`, which finding the other address would overwrite.
            self.address(RDI, to);
            self.bulk(RSI, from);
            self.put(Inst::Set(RCX, size));
            self.put(Inst::CopyBytes);
        }
    }

    fn end(&mut self, end: &End) {
        match end {
            End::Goto(b) => self.out.items.push(Item::Jump(*b)),
            End::If(c, yes, no) => {
                self.word(RAX, c);
                self.put(Inst::With(Alu::Compare, RAX, 0));
                self.out.items.extend([Item::Branch(Cond::NotEqual, *yes), Item::Jump(*no)]);
            }
            End::Switch(x, cases, other) => {
                self.word(RAX, x);
                for (n, b) in cases {
                    self.put(Inst::Set(RCX, *n as i64 as u64));
                    self.put(Inst::Binary(Alu::Compare, RAX, RCX));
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
                self.fetch(RDI, a);
                self.fetch(RSI, n);
                self.out.items.extend([Item::Call(Target::Print), Item::Jump(*next)]);
            }
            End::Return => {
                let result = Operand::Copy(RESULT.into());
                match (self.result, self.spots[RESULT]) {
                    (Some(at), _) => {
                        let size = self.p.layout(&self.f.locals[RESULT].ty).0;
                        self.fetch(COUNT, at);
                        self.copy(Mem { base: COUNT, plus: 0 }, &result, size);
                    }
                    (_, Spot::Nothing) => {}
                    (_, Spot::Pair(a, n)) => {
                        self.fetch(RAX, a);
                        self.fetch(RDX, n);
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

    fn call(&mut self, id: usize, args: &[Operand], to: Local) {
        let result = self.p.functions[id].locals[RESULT].ty.clone();
        let mut from = vec![];
        if is_bulky(&result) {
            let (to, size) = (self.source_of(to), self.p.layout(&result).0);
            if size > 0 {
                self.put(Inst::Set(RAX, 0));
                self.fill(to, size);
            }
            from.push(to);
        }
        // What has to be worked out waits in slots until all of it is there.
        for a in args {
            let ty = self.p.operand_ty(self.f, a);
            match (words(&ty).len(), a) {
                // It has no contents.
                (0, _) => {}
                (2, _) => {
                    let (x, n) = self.pair(a);
                    from.extend([Source::Slot(x), Source::Slot(n)]);
                }
                (_, Operand::Move(l)) if is_bulky(&ty) => from.push(self.source_of(*l)),
                _ if is_bulky(&ty) => {
                    let size = self.p.layout(&ty).0;
                    let at = self.region(size);
                    self.copy(slot(at), a, size);
                    from.push(Source::Region(at));
                }
                _ => {
                    self.word(RAX, a);
                    let k = from.len();
                    while self.spare.len() <= k {
                        let at = self.space(8);
                        self.spare.push(at);
                    }
                    self.save(self.spare[k], RAX);
                    from.push(Source::Slot(self.spare[k]));
                }
            }
        }
        for (r, s) in ARGUMENTS.into_iter().zip(from) {
            self.bring(r, s);
        }
        self.out.items.push(Item::Call(Target::Function(id)));
        if !is_bulky(&result) && result != Ty::Unit {
            self.assign(&to.into());
        }
    }
    /// The address of a bulky local.
    fn source_of(&self, l: Local) -> Source {
        match self.spots[l] {
            Spot::Here(at) => Source::Region(at),
            Spot::There(at) => Source::Slot(at),
            _ => unreachable!("not in memory"),
        }
    }
}
