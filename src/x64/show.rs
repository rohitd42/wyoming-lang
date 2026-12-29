//! Instructions as text, in the style of `objdump -M intel`.

use super::*;

const NAMES: [&str; 8] = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];

impl Reg {
    /// Its lowest bytes.
    pub fn part(self, size: u8) -> String {
        let n = self.0 as usize;
        match (size, n) {
            (8, 0..8) => format!("r{}", NAMES[n]),
            (4, 0..8) => format!("e{}", NAMES[n]),
            (2, 0..8) => NAMES[n].into(),
            (_, 0..4) => format!("{}l", &NAMES[n][..1]),
            (_, 4..8) => format!("{}l", NAMES[n]),
            (8, _) => format!("r{n}"),
            (4, _) => format!("r{n}d"),
            (2, _) => format!("r{n}w"),
            _ => format!("r{n}b"),
        }
    }
}
impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.part(8))
    }
}
impl fmt::Debug for Reg {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self}")
    }
}

fn plus(n: i32) -> String {
    format!("{}{:#x}", if n < 0 { '-' } else { '+' }, n.unsigned_abs())
}
fn at(m: Mem, size: u8) -> String {
    let what = match size {
        1 => "BYTE",
        2 => "WORD",
        4 => "DWORD",
        _ => "QWORD",
    };
    format!("{what} PTR {}", address(m))
}
fn address(m: Mem) -> String {
    let index = m.index.map_or(String::new(), |(i, scale)| format!("+{i}*{scale}"));
    // Only `rbp` and `r13` need a number.
    let plus = if m.plus == 0 && m.base.0 & 7 != 5 { String::new() } else { plus(m.plus) };
    format!("[{}{index}{plus}]", m.base)
}
fn number(n: i32, wide: bool) -> String {
    if wide { format!("{:#x}", i64::from(n)) } else { format!("{n:#x}") }
}

impl fmt::Display for Inst {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        // A plain `mov` to half a register clears the other half.
        let load = |size: u8, signed: bool| match (size, signed) {
            (8, _) => ("mov", 8),
            (4, false) => ("mov", 4),
            (4, true) => ("movsxd", 8),
            (_, false) => ("movzx", 4),
            _ => ("movsx", 8),
        };
        let half = |wide: bool| if wide { 8 } else { 4 };
        match *self {
            Inst::Move(to, from) => write!(f, "mov {to},{from}"),
            Inst::Set(to, n) if n <= u64::from(u32::MAX) => write!(f, "mov {},{n:#x}", to.part(4)),
            Inst::Set(to, n) => write!(f, "movabs {to},{n:#x}"),
            Inst::Load { to, from, size, signed } => {
                let (name, wide) = load(size, signed);
                write!(f, "{name} {},{}", to.part(wide), at(from, size))
            }
            Inst::Extend { to, from, size, signed } => {
                let (name, wide) = load(size, signed);
                write!(f, "{name} {},{}", to.part(wide), from.part(size))
            }
            Inst::Store { to, from, size } => write!(f, "mov {},{}", at(to, size), from.part(size)),
            Inst::Address(to, m) => write!(f, "lea {to},{}", address(m)),
            Inst::Here(to, n) => write!(f, "lea {to},[rip+{:#x}]", i64::from(n)),
            Inst::Binary(op, to, from, wide) => write!(f, "{} {},{}", ALU.iter().find(|a| a.0 == op).unwrap().2, to.part(half(wide)), from.part(half(wide))),
            Inst::With(op, to, n, wide) => write!(f, "{} {},{}", ALU.iter().find(|a| a.0 == op).unwrap().2, to.part(half(wide)), number(n, wide)),
            Inst::Multiply(to, from, wide) => write!(f, "imul {},{}", to.part(half(wide)), from.part(half(wide))),
            Inst::MultiplyBy(to, from, n, wide) => write!(f, "imul {},{},{}", to.part(half(wide)), from.part(half(wide)), number(n, wide)),
            Inst::ShiftBy(how, to, n) => write!(f, "{} {to},{n:#x}", SHIFTS.iter().find(|s| s.0 == how).unwrap().2),
            Inst::MultiplyWide(by) => write!(f, "mul {by}"),
            Inst::Shift(how, to) => write!(f, "{} {to},cl", SHIFTS.iter().find(|s| s.0 == how).unwrap().2),
            Inst::Sign { wide } => f.write_str(if wide { "cqo" } else { "cdq" }),
            Inst::Divide { by, signed, wide } => write!(f, "{} {}", if signed { "idiv" } else { "div" }, by.part(if wide { 8 } else { 4 })),
            Inst::Flag(c, to) => write!(f, "set{} {}", CONDS.iter().find(|x| x.0 == c).unwrap().2, to.part(1)),
            Inst::Jump(n) => write!(f, "jmp {n}"),
            Inst::Branch(c, n) => write!(f, "j{} {n}", CONDS.iter().find(|x| x.0 == c).unwrap().2),
            Inst::Call(n) => write!(f, "call {n}"),
            Inst::Return => f.write_str("ret"),
            Inst::Swap(m, r) => write!(f, "xchg {},{r}", at(m, 8)),
            Inst::CallAt(r) => write!(f, "call {r}"),
            Inst::Push(r) => write!(f, "push {r}"),
            Inst::Pop(r) => write!(f, "pop {r}"),
            Inst::CopyBytes => f.write_str("rep movs BYTE PTR [rdi],BYTE PTR [rsi]"),
            Inst::Fill(size) => write!(f, "rep stos {},{}", at(Mem::at(RDI, 0), size), RAX.part(size)),
            Inst::Syscall => f.write_str("syscall"),
            Inst::Float(op, wide) => write!(f, "{op:?}{} rax,rcx", if wide { 64 } else { 32 }),
            Inst::Trap => f.write_str("ud2"),
        }
    }
}
