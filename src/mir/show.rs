//! MIR as text, for people.

use super::*;
use std::fmt::{Display, Formatter, Result, Write};

fn list(items: &[impl Display]) -> String {
    items.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(", ")
}

impl Display for IntTy {
    fn fmt(&self, f: &mut Formatter) -> Result {
        f.write_char(if self.signed { 'i' } else { 'u' })?;
        if self.size { f.write_str("size") } else { write!(f, "{}", self.bits) }
    }
}

impl Program {
    pub fn show_ty(&self, ty: &Ty) -> String {
        match ty {
            Ty::Int(t) => t.to_string(),
            Ty::Bool => "bool".into(),
            Ty::Float(wide) => if *wide { "f64" } else { "f32" }.into(),
            Ty::Unit => "()".into(),
            Ty::Adt(id) => self.adts[*id as usize].name.clone(),
            Ty::Array(t, n) => format!("[{}; {n}]", self.show_ty(t)),
            Ty::Slice(t) => format!("[{}]", self.show_ty(t)),
            Ty::Thread(t) => format!("Thread<{}>", self.show_ty(t)),
            Ty::Box(t) => format!("Box<{}>", self.show_ty(t)),
            Ty::Vec(t) => format!("Vec<{}>", self.show_ty(t)),
            Ty::Ref(m, t) => format!("&{}{}", if *m { "mut " } else { "" }, self.show_ty(t)),
        }
    }

    pub fn show(&self, g: &Function) -> String {
        let mut out = String::new();
        let params: Vec<String> = g.param_locals().map(|l| format!("_{l}: {}", self.show_ty(&g.locals[l].ty))).collect();
        let _ = writeln!(out, "fn {}({}) -> {} {{", g.name, params.join(", "), self.show_ty(&g.locals[0].ty));
        for (l, d) in g.locals.iter().enumerate().skip(g.params + 1) {
            let _ = writeln!(out, "    let _{l}: {};{}", self.show_ty(&d.ty), if d.name.is_empty() { String::new() } else { format!(" // {}", d.name) });
        }
        for (i, b) in g.blocks.iter().enumerate() {
            let _ = writeln!(out, "  bb{i}:{}", if b.head.is_some() { " // loop" } else { "" });
            for (_, s) in &b.stmts {
                let _ = match s {
                    Stmt::Assign(p, r) => writeln!(out, "    {p} = {r}"),
                    Stmt::Unpack(l, v, to) => {
                        let to: Vec<String> = to.iter().map(|(i, l)| format!("_{l} = .{i}")).collect();
                        writeln!(out, "    unpack _{l}.{v} [{}]", to.join(", "))
                    }
                    Stmt::Dead(l) => writeln!(out, "    dead _{l}"),
                    Stmt::Proof(..) => writeln!(out, "    proof"),
                };
            }
            let _ = match &b.end.1 {
                End::Goto(b) => writeln!(out, "    goto bb{b}"),
                End::If(c, a, b) => writeln!(out, "    if {c} goto bb{a} else bb{b}"),
                End::Switch(v, cases, other) => {
                    let cases: Vec<String> = cases.iter().map(|(n, b)| format!("{n}: bb{b}")).collect();
                    writeln!(out, "    switch {v} [{}] else bb{other}", cases.join(", "))
                }
                End::Call { function, args, to, next } => writeln!(out, "    _{to} = {}({}) then bb{next}", self.functions[*function].name, list(args)),
                End::Act { act, args, to, next } => writeln!(out, "    _{to} = {act:?}({}) then bb{next}", list(args)),
                End::Print(v, b) => writeln!(out, "    print {v} then bb{b}"),
                End::Return => writeln!(out, "    return"),
                End::Panic => writeln!(out, "    panic"),
                End::Unreachable => writeln!(out, "    unreachable"),
            };
        }
        out + "}\n"
    }
}

impl Display for Place {
    fn fmt(&self, f: &mut Formatter) -> Result {
        write!(f, "_{}", self.local)?;
        self.proj.iter().try_for_each(|p| match p {
            Proj::Deref => f.write_str(".*"),
            Proj::Open => f.write_str(".[]"),
            Proj::Field(v, i) => write!(f, ".{v}.{i}"),
            Proj::Index(l) => write!(f, "[_{l}]"),
        })
    }
}

impl Display for Operand {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match self {
            Operand::Copy(p) => write!(f, "{p}"),
            Operand::Move(l) => write!(f, "move _{l}"),
            Operand::Int(n, t) => write!(f, "{n}{t}"),
            Operand::Bool(b) => write!(f, "{b}"),
            Operand::Float(b, true) => write!(f, "{:?}f64", f64::from_bits(*b)),
            Operand::Float(b, false) => write!(f, "{:?}f32", f32::from_bits(*b as u32)),
            Operand::Unit => f.write_str("()"),
        }
    }
}

impl Display for Rvalue {
    fn fmt(&self, f: &mut Formatter) -> Result {
        let word = |m: &bool| if *m { "mut " } else { "" };
        match self {
            Rvalue::Use(o) => write!(f, "{o}"),
            Rvalue::Bin(op, a, b) => write!(f, "{op:?}({a}, {b})"),
            Rvalue::Wrapping(op, a, b) => write!(f, "Wrapping{op:?}({a}, {b})"),
            Rvalue::Fits(op, a, b) => write!(f, "Fits{op:?}({a}, {b})"),
            Rvalue::Un(op, a) => write!(f, "{op:?}({a})"),
            Rvalue::Ref(m, p) => write!(f, "&{}{p}", word(m)),
            Rvalue::Slice(m, p, a, b) => write!(f, "&{}{p}[{a}..{b}]", word(m)),
            Rvalue::Len(p) => write!(f, "Len({p})"),
            Rvalue::Float(op, wide, xs) => {
                let xs: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
                write!(f, "{op:?}{}({})", if *wide { 64 } else { 32 }, xs.join(", "))
            }
            Rvalue::Cast(a, t) => write!(f, "{a} as {t}"),
            Rvalue::Aggregate(id, v, fields) => write!(f, "adt{id}.{v}({})", list(fields)),
            Rvalue::Array(_, items) => write!(f, "[{}]", list(items)),
            Rvalue::Repeat(x, n) => write!(f, "[{x}; {n}]"),
            Rvalue::Discr(p) => write!(f, "Discr({p})"),
            Rvalue::Empty(_) => f.write_str("Empty"),
            Rvalue::Bytes(b) => write!(f, "{:?}", String::from_utf8_lossy(b)),
        }
    }
}
