//! Where the parts of a value are in memory. Both translations use this.

use crate::mir::{Function, Local, Operand, Place, Program, Proj, Rvalue, Stmt, Ty};
use std::collections::BTreeSet;

/// Where a `Vec` keeps for how many elements it has room, and how many there are. It starts
/// with their address.
pub const ROOM: u64 = 8;
pub const COUNT: u64 = 16;

/// Larger frames could jump over the guard area at the end of the stack.
pub const MAX_FRAME: u64 = 512 << 10;

impl Program {
    /// Size and alignment in bytes.
    pub fn layout(&self, ty: &Ty) -> (u64, u64) {
        match ty {
            Ty::Int(t) => (t.bytes(), t.bytes()),
            Ty::Bool => (1, 1),
            Ty::Float(wide) => (if *wide { 8 } else { 4 }, if *wide { 8 } else { 4 }),
            Ty::Unit => (0, 1),
            Ty::Array(of, n) => {
                let (size, align) = self.layout(of);
                (size.saturating_mul(*n), align)
            }
            Ty::Adt(id) => {
                let adt = &self.adts[*id as usize];
                // An enum starts with the number of its variant.
                let start = if adt.is_enum { 4 } else { 0 };
                let (mut size, mut align) = (start, start.max(1));
                for (_, fields) in &adt.variants {
                    let mut at: u64 = start;
                    for (_, t) in fields {
                        let (s, a) = self.layout(t);
                        at = up(at, a).saturating_add(s);
                        align = align.max(a);
                    }
                    size = size.max(at);
                }
                (up(size, align), align)
            }
            Ty::Ref(_, t) if matches!(**t, Ty::Slice(_)) => (16, 8),
            Ty::Ref(..) | Ty::Box(_) | Ty::Thread(_) => (8, 8),
            // An address, for how many elements there is room, and how many there are.
            Ty::Vec(_) => (24, 8),
            Ty::Slice(_) => panic!("a slice has no fixed size"),
        }
    }

    /// How far into a value a field starts.
    pub fn offset(&self, ty: &Ty, variant: u32, field: u32) -> u64 {
        let Ty::Adt(id) = ty else { panic!("a field of {ty:?}") };
        let adt = &self.adts[*id as usize];
        let mut at: u64 = if adt.is_enum { 4 } else { 0 };
        for (i, (_, t)) in adt.variants[variant as usize].1.iter().enumerate() {
            let (s, a) = self.layout(t);
            at = up(at, a);
            if i as u32 == field {
                return at;
            }
            at = at.saturating_add(s);
        }
        panic!("field {field} of {ty:?}")
    }
}

/// The next multiple. Sizes that are too large stay so.
fn up(n: u64, a: u64) -> u64 {
    n.checked_next_multiple_of(a).unwrap_or(u64::MAX)
}

/// How a local is kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    /// It has no contents.
    Nothing,
    /// One machine word.
    Word,
    /// An address and a length.
    Pair,
    /// Memory of this size, which references may lead to.
    Memory(u64),
}

/// Whether values of a type are copied as bytes rather than kept in registers.
pub fn is_bulky(ty: &Ty) -> bool {
    matches!(ty, Ty::Adt(_) | Ty::Array(..) | Ty::Vec(_))
}

pub fn homes(p: &Program, f: &Function) -> Vec<Home> {
    let borrowed = borrowed(f);
    let home = |(l, t): (Local, &Ty)| match t {
        Ty::Unit if !borrowed.contains(&l) => Home::Nothing,
        Ty::Ref(_, t) if matches!(**t, Ty::Slice(_)) => Home::Pair,
        t if is_bulky(t) || borrowed.contains(&l) => Home::Memory(p.layout(t).0),
        _ => Home::Word,
    };
    f.locals.iter().map(|d| &d.ty).enumerate().map(home).collect()
}

/// Whether a place is not in the memory of its local.
fn leads_away(p: &Place) -> bool {
    p.proj.iter().any(|s| matches!(s, Proj::Deref | Proj::Open))
}

/// Locals whose own memory some reference leads into.
fn borrowed(f: &Function) -> BTreeSet<Local> {
    let own = |p: &Place| (!leads_away(p)).then_some(p.local);
    let stmts = f.blocks.iter().flat_map(|b| &b.stmts);
    stmts
        .filter_map(|(_, s)| match s {
            Stmt::Assign(_, Rvalue::Ref(_, p) | Rvalue::Slice(_, p, ..)) => own(p),
            _ => None,
        })
        .collect()
}

/// A name for the machine code and for LLVM: the same for plain functions, and unique.
pub fn symbol(p: &Program, id: usize) -> String {
    let name = &p.functions[id].name;
    let plain = |s: &str| s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if plain(name) {
        return name.clone();
    }
    let clean: String = name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '.' }).collect();
    format!("{clean}.{id}")
}

/// Whether the parts can be written straight to a local, because none is read after the
/// first is written. Words are all read before.
pub fn builds_in_place(p: &Program, f: &Function, place: &Place, parts: &[Operand]) -> bool {
    let apart = |o: &Operand| match o {
        _ if !is_bulky(&p.operand_ty(f, o)) => true,
        Operand::Copy(from) => from.local != place.local && !leads_away(from),
        Operand::Move(l) => *l != place.local,
        _ => true,
    };
    place.proj.is_empty() && parts.iter().all(apart)
}

/// How a small copy or fill is done: where each load or store is, and its size.
pub fn chunks(size: u64) -> impl Iterator<Item = (u64, u64)> {
    let mut at = 0;
    std::iter::from_fn(move || {
        let chunk = [8, 4, 2, 1].into_iter().find(|c| at + c <= size)?;
        at += chunk;
        Some((at - chunk, chunk))
    })
}
