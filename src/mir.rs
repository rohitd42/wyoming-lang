//! What a program means. The surface language is only a way to write this down, and
//! contracts, proofs, the interpreter and both translations all speak about it.
//!
//! A function is a graph of blocks over local variables. Some statements can fault, such
//! as `Bin(Add, ..)` when the sum does not fit. A checked program never faults.

mod show;

use crate::float::FloatOp;
use crate::syntax::{BinOp, Expr, ProofStmt, UnOp};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntTy {
    pub signed: bool,
    pub bits: u32,
    /// `usize` and `isize` are types of their own.
    pub size: bool,
}

pub const USIZE: IntTy = IntTy { signed: false, bits: 64, size: true };
pub const U8: IntTy = IntTy { signed: false, bits: 8, size: false };
pub const U32: IntTy = IntTy { signed: false, bits: 32, size: false };
pub const U64: IntTy = IntTy { signed: false, bits: 64, size: false };
pub const I64: IntTy = IntTy { signed: true, bits: 64, size: false };
pub const I32: IntTy = IntTy { signed: true, bits: 32, size: false };

impl IntTy {
    pub fn named(name: &str) -> Option<IntTy> {
        let signed = name.starts_with('i');
        if name == "usize" || name == "isize" {
            return Some(IntTy { signed, bits: 64, size: true });
        }
        let bits = name.strip_prefix(['u', 'i'])?.parse().ok()?;
        [8, 16, 32, 64].contains(&bits).then_some(IntTy { signed, bits, size: false })
    }
    pub fn min(self) -> i128 {
        if self.signed { -(1 << (self.bits - 1)) } else { 0 }
    }
    pub fn max(self) -> i128 {
        (1 << (self.bits - u32::from(self.signed))) - 1
    }
    pub fn holds(self, n: i128) -> bool {
        (self.min()..=self.max()).contains(&n)
    }
    /// The number with the same lowest bits that fits.
    pub fn wrap(self, n: i128) -> i128 {
        (n - self.min()).rem_euclid(1 << self.bits) + self.min()
    }
    pub fn bytes(self) -> u64 {
        u64::from(self.bits / 8)
    }
}

/// Mutable references only occur as the whole type of a local, a parameter or a result.
/// Shared ones may also be inside of other types, but not lead to references directly.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int(IntTy),
    Bool,
    /// With 64 bits, or else 32.
    Float(bool),
    Unit,
    /// An instance of a struct, an enum or a closure.
    Adt(u32),
    Array(Rc<Ty>, u64),
    /// Only behind a reference.
    Slice(Rc<Ty>),
    Ref(bool, Rc<Ty>),
    /// Owns a value on the heap. Neither this nor a `Vec` leads to references.
    Box(Rc<Ty>),
    /// A thread, which has the value that it will give.
    Thread(Rc<Ty>),
    /// Owns any number of elements on the heap.
    Vec(Rc<Ty>),
}

/// The most elements of a `Vec`. The runtime ends the program before there are more.
pub const MAX_ELEMENTS: u64 = 1 << 40;

impl Ty {
    pub fn is_mut_ref(&self) -> bool {
        matches!(self, Ty::Ref(true, _))
    }
    pub fn is_ref(&self) -> bool {
        matches!(self, Ty::Ref(..))
    }
    /// What a reference points to, or the type itself.
    pub fn target(&self) -> &Ty {
        if let Ty::Ref(_, t) = self { t } else { self }
    }
}

#[derive(Clone, Debug)]
pub struct Adt {
    pub name: String,
    pub is_enum: bool,
    pub variants: Vec<(String, Vec<(String, Ty)>)>,
    pub copy: bool,
    /// Whether a value may be forgotten. If not, something has to consume it.
    pub droppable: bool,
    /// Whether there are references inside.
    pub has_refs: bool,
    /// About `self`.
    pub invariants: Vec<Rc<Expr>>,
}

pub type Local = usize;
/// The local that holds the result.
pub const RESULT: Local = 0;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Proj {
    /// Only as the first step.
    Deref,
    /// What a `Box` holds, or all elements of a `Vec`.
    Open,
    Field(u32, u32),
    Index(Local),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub local: Local,
    pub proj: Vec<Proj>,
}

impl From<Local> for Place {
    fn from(local: Local) -> Place {
        Place { local, proj: vec![] }
    }
}
impl Place {
    pub fn then(&self, p: Proj) -> Place {
        let proj = self.proj.iter().cloned().chain([p]).collect();
        Place { local: self.local, proj }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Operand {
    Copy(Place),
    /// Afterwards the local holds nothing.
    Move(Local),
    Int(i128, IntTy),
    Bool(bool),
    /// Its bits, and whether there are 64.
    Float(u64, bool),
    Unit,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Rvalue {
    Use(Operand),
    /// Faults if the exact result does not fit, or on a bad divisor or shift.
    Bin(BinOp, Operand, Operand),
    /// Keeps the lowest bits.
    Wrapping(BinOp, Operand, Operand),
    /// Whether `Bin` would work.
    Fits(BinOp, Operand, Operand),
    Un(UnOp, Operand),
    Ref(bool, Place),
    /// A part of a slice or array. Faults unless `from <= to <= len`.
    Slice(bool, Place, Operand, Operand),
    Len(Place),
    Cast(Operand, IntTy),
    Float(FloatOp, bool, Vec<Operand>),
    Aggregate(u32, u32, Vec<Operand>),
    Array(Ty, Vec<Operand>),
    Repeat(Operand, u64),
    /// Which variant an enum holds, as an `i32`.
    Discr(Place),
    Bytes(Rc<[u8]>),
    /// A `Vec` without elements of this type.
    Empty(Ty),
}

/// What a name means at some point of the program, for contracts and proofs.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Named {
    Local(Local),
    /// Defined in a `proof` block.
    Ghost(u32),
}
pub type Scope = Rc<HashMap<String, Named>>;

#[derive(Clone, Debug)]
pub struct Spec {
    pub expr: Rc<Expr>,
    pub scope: Scope,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Assign(Place, Rvalue),
    /// Takes a value apart: field `i` of the variant goes to the local. Consumes the
    /// value, and faults if it is of another variant.
    Unpack(Local, u32, Vec<(u32, Local)>),
    /// The local goes out of scope.
    Dead(Local),
    /// Leaves no trace in the program. The numbers are for its definitions, in order.
    Proof(Rc<Vec<ProofStmt>>, Scope, u32),
}

/// What the runtime does for a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    /// Fills the first part of some bytes from the standard input, and gives its length.
    /// That is zero at the end of the input, and if there is no room.
    Read,
    /// Puts a value on the heap.
    New,
    /// Takes it off again, which uses up the `Box`.
    Take,
    /// Adds an element at the end of a `Vec`.
    Push,
    /// Takes the last element off. Faults if there is none.
    Pop,
    /// Uses up a `Vec`. Faults if elements are left that may not be forgotten.
    Free,
    /// Puts a new value into a place, and gives the old one.
    Replace,
    /// Waits for a thread, and gives the `Box` with its result.
    Join,
}

#[derive(Clone, Debug)]
pub enum End {
    Goto(usize),
    If(Operand, usize, usize),
    Switch(Operand, Vec<(i128, usize)>, usize),
    Call { function: usize, args: Vec<Operand>, to: Local, next: usize },
    /// Writes bytes to the standard output.
    Print(Operand, usize),
    Act { act: Act, args: Vec<Operand>, to: Local, next: usize },
    Return,
    Panic,
    /// Control cannot get here, or this faults.
    Unreachable,
}

impl End {
    pub fn successors(&self) -> Vec<usize> {
        match self {
            End::Goto(b) | End::Print(_, b) | End::Call { next: b, .. } | End::Act { next: b, .. } => vec![*b],
            End::If(_, a, b) => vec![*a, *b],
            End::Switch(_, cases, other) => cases.iter().map(|c| c.1).chain([*other]).collect(),
            End::Return | End::Panic | End::Unreachable => vec![],
        }
    }
}

/// What holds each time control reaches the start of a loop.
#[derive(Clone, Debug, Default)]
pub struct Loop {
    pub line: u32,
    pub invariants: Vec<Spec>,
    pub decreases: Option<Spec>,
    /// Of a `for` loop: the counter, where it starts, and where it stops.
    pub range: Option<(Local, Local, Local)>,
}

#[derive(Clone, Debug)]
pub struct Block {
    /// With their lines.
    pub stmts: Vec<(u32, Stmt)>,
    pub end: (u32, End),
    pub head: Option<Rc<Loop>>,
}

#[derive(Clone, Debug)]
pub struct Decl {
    /// Empty for intermediate results.
    pub name: String,
    pub ty: Ty,
    pub mutable: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Promises {
    pub never_panics: bool,
    pub total: bool,
    pub io: bool,
}

/// Formulas about the parameters, and in `ensures` also about `result`.
#[derive(Clone, Debug, Default)]
pub struct Contract {
    pub requires: Vec<Rc<Expr>>,
    pub ensures: Vec<Rc<Expr>>,
    pub decreases: Option<Rc<Expr>>,
}

/// The most that is compared with machine code at a time.
pub const MAX_WEIGHT: usize = 16;

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub line: u32,
    /// The result, then the parameters, then everything else.
    pub locals: Vec<Decl>,
    pub params: usize,
    pub contract: Contract,
    pub promises: Promises,
    /// Calls start this in a thread of its own, and give a `Thread` where it gives a `Box`.
    /// The meaning is the same: nobody can tell when it runs.
    pub in_thread: bool,
    pub blocks: Vec<Block>,
}

impl Function {
    /// Splits long blocks, so that no part of a program gets too large to be compared with
    /// its machine code.
    pub fn split_blocks(&mut self) {
        let mut b = 0;
        while b < self.blocks.len() {
            let mut sum = 0;
            let mut fits = |(_, s): &(u32, Stmt)| {
                sum += self.weight(s);
                sum <= MAX_WEIGHT
            };
            let n = self.blocks[b].stmts.iter().take_while(|s| fits(s)).count().max(1);
            if n < self.blocks[b].stmts.len() {
                let stmts = self.blocks[b].stmts.split_off(n);
                let next = self.blocks.len();
                let end = std::mem::replace(&mut self.blocks[b].end, (stmts[0].0, End::Goto(next)));
                self.blocks.push(Block { stmts, end, head: None });
            }
            b += 1;
        }
    }
    /// How much work a statement is for the solver, most of all what goes on in memory.
    pub fn weight(&self, s: &Stmt) -> usize {
        match s {
            Stmt::Assign(p, _) if p.proj.is_empty() && matches!(self.locals[p.local].ty, Ty::Adt(_) | Ty::Array(..) | Ty::Vec(_)) => 4,
            Stmt::Assign(p, _) if !p.proj.is_empty() => 2,
            Stmt::Unpack(..) => 2,
            Stmt::Assign(..) => 1,
            Stmt::Dead(_) | Stmt::Proof(..) => 0,
        }
    }
    pub fn param_locals(&self) -> std::ops::RangeInclusive<Local> {
        1..=self.params
    }
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub adts: Vec<Adt>,
    pub functions: Vec<Function>,
}

impl Program {
    pub fn is_copy(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(_) | Ty::Bool | Ty::Float(_) | Ty::Unit | Ty::Ref(false, _) => true,
            Ty::Adt(id) => self.adts[*id as usize].copy,
            Ty::Array(t, _) => self.is_copy(t),
            Ty::Slice(_) | Ty::Ref(true, _) | Ty::Box(_) | Ty::Vec(_) | Ty::Thread(_) => false,
        }
    }
    /// Whether a value of this type may go out of scope unused.
    pub fn is_droppable(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Adt(id) => self.adts[*id as usize].copy || self.adts[*id as usize].droppable,
            Ty::Array(t, _) => self.is_droppable(t),
            Ty::Box(_) | Ty::Vec(_) | Ty::Thread(_) => false,
            _ => true,
        }
    }
    /// Whether a value is a reference, or has some inside.
    pub fn has_refs(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(_) | Ty::Bool | Ty::Float(_) | Ty::Unit | Ty::Box(_) | Ty::Vec(_) | Ty::Thread(_) => false,
            Ty::Ref(..) => true,
            Ty::Adt(id) => self.adts[*id as usize].has_refs,
            Ty::Array(t, _) | Ty::Slice(t) => self.has_refs(t),
        }
    }
    /// The types that a value may have inside of it.
    fn inside(&self, ty: &Ty, seen: &mut BTreeSet<u32>) {
        match ty {
            Ty::Int(_) | Ty::Bool | Ty::Float(_) | Ty::Unit => {}
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Ref(_, t) | Ty::Box(t) | Ty::Vec(t) | Ty::Thread(t) => self.inside(t, seen),
            Ty::Adt(id) => {
                if seen.insert(*id) {
                    self.adts[*id as usize].variants.iter().flat_map(|v| &v.1).for_each(|f| self.inside(&f.1, seen));
                }
            }
        }
    }
    /// The types that a value of this one can have inside at any depth, which does not count
    /// itself unless it can be there.
    pub fn parts(&self, id: u32) -> BTreeSet<u32> {
        self.parts_from(id, BTreeSet::new())
    }
    /// Those that are not only inside of this other type.
    pub fn parts_without(&self, id: u32, other: u32) -> BTreeSet<u32> {
        self.parts_from(id, BTreeSet::from([other]))
    }
    fn parts_from(&self, id: u32, mut seen: BTreeSet<u32>) -> BTreeSet<u32> {
        self.adts[id as usize].variants.iter().flat_map(|v| &v.1).for_each(|f| self.inside(&f.1, &mut seen));
        seen
    }
    pub fn field(&self, ty: &Ty, variant: u32, field: u32) -> &Ty {
        let Ty::Adt(id) = ty else { panic!("a field of {ty:?}") };
        &self.adts[*id as usize].variants[variant as usize].1[field as usize].1
    }
    pub fn place_ty(&self, f: &Function, place: &Place) -> Ty {
        place.proj.iter().fold(f.locals[place.local].ty.clone(), |t, p| self.project(&t, p))
    }
    pub fn project(&self, ty: &Ty, p: &Proj) -> Ty {
        match (p, ty) {
            (Proj::Open, Ty::Vec(t)) => Ty::Slice(t.clone()),
            (Proj::Deref, Ty::Ref(_, t)) | (Proj::Open, Ty::Box(t)) | (Proj::Index(_), Ty::Array(t, _) | Ty::Slice(t)) => (**t).clone(),
            (Proj::Field(v, i), _) => self.field(ty, *v, *i).clone(),
            _ => panic!("{p:?} of {ty:?}"),
        }
    }
    pub fn operand_ty(&self, f: &Function, o: &Operand) -> Ty {
        match o {
            Operand::Copy(p) => self.place_ty(f, p),
            Operand::Move(l) => f.locals[*l].ty.clone(),
            Operand::Int(_, t) => Ty::Int(*t),
            Operand::Bool(_) => Ty::Bool,
            Operand::Float(_, wide) => Ty::Float(*wide),
            Operand::Unit => Ty::Unit,
        }
    }
    pub fn find(&self, name: &str) -> Option<&Function> {
        self.functions.iter().find(|f| f.name == name)
    }
}
