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
    format!("{what} PTR [{}{}]", m.base, plus(m.plus))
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
            Inst::Address(to, m) => write!(f, "lea {to},[{}{}]", m.base, plus(m.plus)),
            Inst::Here(to, n) => write!(f, "lea {to},[rip+{:#x}]", i64::from(n)),
            Inst::Binary(op, to, from) => write!(f, "{} {to},{from}", ALU.iter().find(|a| a.0 == op).unwrap().2),
            Inst::With(op, to, n) => write!(f, "{} {to},{:#x}", ALU.iter().find(|a| a.0 == op).unwrap().2, i64::from(n)),
            Inst::Multiply(to, from) => write!(f, "imul {to},{from}"),
            Inst::MultiplyWide(by) => write!(f, "mul {by}"),
            Inst::Shift(how, to) => write!(f, "{} {to},cl", SHIFTS.iter().find(|s| s.0 == how).unwrap().2),
            Inst::Sign { wide } => f.write_str(if wide { "cqo" } else { "cdq" }),
            Inst::Divide { by, signed, wide } => write!(f, "{} {}", if signed { "idiv" } else { "div" }, by.part(if wide { 8 } else { 4 })),
            Inst::Flag(c, to) => write!(f, "set{} {}", CONDS.iter().find(|x| x.0 == c).unwrap().2, to.part(1)),
            Inst::Jump(n) => write!(f, "jmp {n}"),
            Inst::Branch(c, n) => write!(f, "j{} {n}", CONDS.iter().find(|x| x.0 == c).unwrap().2),
            Inst::Call(n) => write!(f, "call {n}"),
            Inst::Return => f.write_str("ret"),
            Inst::Push(r) => write!(f, "push {r}"),
            Inst::Pop(r) => write!(f, "pop {r}"),
            Inst::CopyBytes => f.write_str("rep movs BYTE PTR [rdi],BYTE PTR [rsi]"),
            Inst::Fill(size) => write!(f, "rep stos {},{}", at(Mem { base: RDI, plus: 0 }, size).replace("+0x0", ""), RAX.part(size)),
            Inst::Syscall => f.write_str("syscall"),
            Inst::Trap => f.write_str("ud2"),
        }
    }
}
