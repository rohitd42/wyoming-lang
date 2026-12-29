//! Runs MIR directly and notices every fault. Slow, but it says exactly what MIR means,
//! so the other parts are tested against it.

#[cfg(test)]
pub mod tests;

use crate::mir::{Act, End, Function, IntTy, Local, Operand, Place, Program, Proj, RESULT, Rvalue, Stmt, Ty};
use crate::syntax::{BinOp, UnOp};

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Int(i128),
    Bool(bool),
    /// Its bits.
    Float(u64),
    Unit,
    /// The variant and its fields.
    Adt(u32, Vec<Value>),
    Seq(Vec<Value>),
    Ref(Pointer),
}

/// Leads to a local of some call, or into it.
#[derive(Clone, Debug, PartialEq)]
pub struct Pointer {
    frame: usize,
    local: Local,
    path: Vec<Step>,
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    Field(u32, u32),
    Element(usize),
    /// Some elements, from and to.
    Part(usize, usize),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stop {
    Panic,
    /// Something the program must never do, with the line.
    Fault(u32, String),
    TooLong,
}

pub struct Machine<'a> {
    p: &'a Program,
    /// The first one holds constants and arguments from outside.
    frames: Vec<Vec<Option<Value>>>,
    /// What was printed, unless it went elsewhere at once.
    pub output: Vec<u8>,
    pub show: Option<Box<dyn std::io::Write>>,
    /// Where input comes from. Without it there is none.
    pub input: Box<dyn std::io::Read>,
    /// How many blocks may still run.
    pub fuel: u64,
    line: u32,
}
type Run<T> = Result<T, Stop>;

/// What a pointer leads to.
enum Target<'a> {
    One(&'a mut Value),
    Many(&'a mut [Value]),
}

impl<'a> Machine<'a> {
    pub fn new(p: &'a Program, fuel: u64) -> Machine<'a> {
        Machine { p, frames: vec![vec![]], output: vec![], show: None, input: Box::new(std::io::empty()), fuel, line: 0 }
    }

    /// Stores a value and gives a reference to it.
    pub fn lend(&mut self, v: Value) -> Value {
        self.frames[0].push(Some(v));
        Value::Ref(Pointer { frame: 0, local: self.frames[0].len() - 1, path: vec![] })
    }
    /// Reads through a reference.
    pub fn load(&mut self, r: &Value) -> Run<Value> {
        let Value::Ref(p) = r else { return self.fault("this is not a reference") };
        self.at(p, |t| match t {
            Target::One(v) => v.clone(),
            Target::Many(vs) => Value::Seq(vs.to_vec()),
        })
    }

    fn fault<T>(&self, text: impl Into<String>) -> Run<T> {
        Err(Stop::Fault(self.line, text.into()))
    }

    fn at<T>(&mut self, p: &Pointer, f: impl FnOnce(Target) -> T) -> Run<T> {
        let line = self.line;
        let fault = |text: &str| Err(Stop::Fault(line, text.into()));
        let Some(Some(v)) = self.frames.get_mut(p.frame).and_then(|f| f.get_mut(p.local)) else { return fault("this memory holds no value") };
        let mut at = Target::One(v);
        for s in &p.path {
            // An array works like a slice of all its elements.
            at = match (s, at) {
                (Step::Element(_) | Step::Part(..), Target::One(v)) => match v {
                    Value::Seq(vs) => Target::Many(vs),
                    _ => Target::One(v),
                },
                (_, at) => at,
            };
            at = match (s, at) {
                (Step::Field(v, i), Target::One(Value::Adt(w, fields))) => {
                    if v != w {
                        return fault("wrong variant");
                    }
                    Target::One(&mut fields[*i as usize])
                }
                (Step::Element(i), Target::Many(vs)) if *i < vs.len() => Target::One(&mut vs[*i]),
                (Step::Part(a, b), Target::Many(vs)) if a <= b && *b <= vs.len() => Target::Many(&mut vs[*a..*b]),
                _ => return fault("out of bounds"),
            };
        }
        Ok(f(at))
    }

    /// Where a place is, following references.
    fn locate(&mut self, place: &Place) -> Run<Pointer> {
        let frame = self.frames.len() - 1;
        let mut p = Pointer { frame, local: place.local, path: vec![] };
        for step in &place.proj {
            match step {
                Proj::Deref => {
                    let v = self.at(&p, |t| if let Target::One(Value::Ref(p)) = t { Some(p.clone()) } else { None })?;
                    p = v.map_or_else(|| self.fault("this is not a reference"), Ok)?;
                }
                // The interpreter keeps what is on the heap where its owner is.
                Proj::Open => {}
                Proj::Field(v, i) => p.path.push(Step::Field(*v, *i)),
                Proj::Index(i) => {
                    let Some(Value::Int(i)) = self.frames[frame][*i] else { return self.fault("an index without a value") };
                    p.path.push(Step::Element(i as usize));
                }
            }
        }
        Ok(p)
    }

    fn operand(&mut self, o: &Operand) -> Run<Value> {
        Ok(match o {
            Operand::Copy(p) => {
                let p = self.locate(p)?;
                self.load(&Value::Ref(p))?
            }
            Operand::Move(l) => match self.frames.last_mut().unwrap()[*l].take() {
                Some(v) => v,
                None => return self.fault("this local holds no value"),
            },
            Operand::Int(n, _) => Value::Int(*n),
            Operand::Bool(b) => Value::Bool(*b),
            Operand::Float(b, _) => Value::Float(*b),
            Operand::Unit => Value::Unit,
        })
    }
    fn int(&mut self, o: &Operand) -> Run<i128> {
        match self.operand(o)? {
            Value::Int(n) => Ok(n),
            Value::Bool(b) => Ok(i128::from(b)),
            _ => self.fault("this is not a number"),
        }
    }

    pub fn call(&mut self, id: usize, args: Vec<Value>) -> Run<Value> {
        let f = &self.p.functions[id];
        // Deep recursion here would end the interpreter itself.
        if self.frames.len() > 2000 {
            return Err(Stop::TooLong);
        }
        let mut locals = vec![None; f.locals.len()];
        for (l, a) in f.param_locals().zip(args) {
            locals[l] = Some(a);
        }
        self.frames.push(locals);
        let mut b = 0;
        loop {
            self.fuel = self.fuel.checked_sub(1).ok_or(Stop::TooLong)?;
            for (line, s) in &f.blocks[b].stmts {
                self.line = *line;
                self.stmt(f, s)?;
            }
            let (line, end) = &f.blocks[b].end;
            self.line = *line;
            b = match end {
                End::Goto(b) => *b,
                End::If(c, yes, no) => if self.int(c)? == 1 { *yes } else { *no },
                End::Switch(x, cases, other) => {
                    let x = self.int(x)?;
                    cases.iter().find(|c| c.0 == x).map_or(*other, |c| c.1)
                }
                End::Call { function, args, to, next } => {
                    let args = args.iter().map(|a| self.operand(a)).collect::<Run<_>>()?;
                    let v = self.call(*function, args)?;
                    self.frames.last_mut().unwrap()[*to] = Some(v);
                    *next
                }
                End::Act { act, args, to, next } => {
                    let args = args.iter().map(|a| self.operand(a)).collect::<Run<Vec<_>>>()?;
                    let v = self.act(*act, args)?;
                    self.store(&(*to).into(), v)?;
                    *next
                }
                End::Print(x, next) => {
                    let x = self.operand(x)?;
                    let Value::Seq(bytes) = self.load(&x)? else { return self.fault("these are not bytes") };
                    let bytes: Vec<u8> = bytes.iter().map(|b| if let Value::Int(n) = b { *n as u8 } else { 0 }).collect();
                    match &mut self.show {
                        Some(to) => if to.write_all(&bytes).and_then(|()| to.flush()).is_err() {
                            return self.fault("the output cannot be written");
                        },
                        None => self.output.extend(bytes),
                    }
                    *next
                }
                End::Return => {
                    let result = self.operand(&Operand::Move(RESULT))?;
                    self.frames.pop();
                    return Ok(result);
                }
                End::Panic => return Err(Stop::Panic),
                End::Unreachable => return self.fault("control got to a place it should not"),
            }
        }
    }

    fn act(&mut self, act: Act, args: Vec<Value>) -> Run<Value> {
        match (act, args.as_slice()) {
            (Act::Read, [Value::Ref(p)]) => {
                let mut bytes = vec![0; self.length(p)?];
                let Ok(n) = self.input.read(&mut bytes) else { return self.fault("the input cannot be read") };
                self.at(p, |t| {
                    let vs = match t {
                        Target::Many(vs) => vs,
                        Target::One(Value::Seq(vs)) => vs,
                        Target::One(_) => unreachable!("this has a length"),
                    };
                    vs.iter_mut().zip(&bytes[..n]).for_each(|(v, b)| *v = Value::Int(i128::from(*b)));
                })?;
                Ok(Value::Int(n as i128))
            }
            (Act::New | Act::Take | Act::Join, [v]) => Ok(v.clone()),
            (Act::Free, _) => Ok(Value::Unit),
            (Act::Push, [Value::Ref(p), v]) => self.at(p, |t| {
                if let Target::One(Value::Seq(vs)) = t {
                    vs.push(v.clone());
                }
                Value::Unit
            }),
            (Act::Pop, [Value::Ref(p)]) => {
                let last = self.at(p, |t| if let Target::One(Value::Seq(vs)) = t { vs.pop() } else { None })?;
                last.map_or_else(|| self.fault("this is empty"), Ok)
            }
            (Act::Replace, [Value::Ref(p), v]) => {
                let old = self.load(&args[0])?;
                self.at(p, |t| if let Target::One(place) = t { *place = v.clone() })?;
                Ok(old)
            }
            _ => self.fault("the runtime cannot do this"),
        }
    }

    fn stmt(&mut self, f: &Function, s: &Stmt) -> Run<()> {
        match s {
            Stmt::Assign(to, r) => {
                let v = self.rvalue(f, r)?;
                self.store(to, v)
            }
            Stmt::Unpack(from, variant, to) => {
                let Value::Adt(v, fields) = self.operand(&Operand::Move(*from))? else { return self.fault("this cannot be taken apart") };
                if v != *variant {
                    return self.fault("wrong variant");
                }
                for (i, l) in to {
                    self.store(&(*l).into(), fields[*i as usize].clone())?;
                }
                Ok(())
            }
            Stmt::Dead(l) => {
                self.frames.last_mut().unwrap()[*l] = None;
                Ok(())
            }
            Stmt::Proof(..) => Ok(()),
        }
    }

    fn store(&mut self, to: &Place, v: Value) -> Run<()> {
        if to.proj.is_empty() {
            self.frames.last_mut().unwrap()[to.local] = Some(v);
            return Ok(());
        }
        let p = self.locate(to)?;
        self.at(&p, |t| match (t, v) {
            (Target::One(old), v) => *old = v,
            (Target::Many(old), Value::Seq(v)) => old.clone_from_slice(&v),
            _ => unreachable!("a slice of something else"),
        })
    }

    fn length(&mut self, p: &Pointer) -> Run<usize> {
        let n = self.at(p, |t| match t {
            Target::One(Value::Seq(v)) => Some(v.len()),
            Target::Many(v) => Some(v.len()),
            _ => None,
        })?;
        n.map_or_else(|| self.fault("this has no length"), Ok)
    }

    fn rvalue(&mut self, f: &Function, r: &Rvalue) -> Run<Value> {
        let int_ty = |o: &Operand| if let Ty::Int(t) = self.p.operand_ty(f, o) { Some(t) } else { None };
        Ok(match r {
            Rvalue::Use(o) => self.operand(o)?,
            Rvalue::Bin(op, a, b) => {
                let t = int_ty(a);
                let (a, b) = (self.int(a)?, self.int(b)?);
                match compute(*op, a, b, t) {
                    Some(v) => v,
                    None => return self.fault(format!("{op:?} of {a} and {b} has no result")),
                }
            }
            Rvalue::Fits(op, a, b) => {
                let t = int_ty(a);
                let (a, b) = (self.int(a)?, self.int(b)?);
                Value::Bool(compute(*op, a, b, t).is_some())
            }
            Rvalue::Wrapping(op, a, b) => {
                let t = int_ty(a).unwrap();
                let (a, b) = (self.int(a)?, self.int(b)?);
                let exact = match op {
                    BinOp::Add => a + b,
                    BinOp::Sub => a - b,
                    // Only the lowest bits matter, and this product keeps them.
                    _ => a.wrapping_mul(b),
                };
                Value::Int(t.wrap_bits(exact))
            }
            Rvalue::Un(UnOp::Not, a) => {
                let t = int_ty(a);
                let a = self.int(a)?;
                t.map_or(Value::Bool(a == 0), |t| Value::Int(t.wrap_bits(!a)))
            }
            Rvalue::Un(..) => return self.fault("an operator that does not exist here"),
            Rvalue::Ref(_, p) => {
                let p = self.locate(p)?;
                self.at(&p, |_| ())?;
                Value::Ref(p)
            }
            Rvalue::Slice(_, p, from, to) => {
                let mut p = self.locate(p)?;
                let (from, to) = (self.int(from)?, self.int(to)?);
                if from > to || to > self.length(&p)? as i128 {
                    return self.fault("range out of bounds");
                }
                p.path.push(Step::Part(from as usize, to as usize));
                Value::Ref(p)
            }
            Rvalue::Len(p) => {
                let p = self.locate(p)?;
                Value::Int(self.length(&p)? as i128)
            }
            Rvalue::Cast(a, t) => Value::Int(t.wrap_bits(self.int(a)?)),
            Rvalue::Float(op, wide, xs) => {
                let mut bits = [0; 2];
                for (b, x) in bits.iter_mut().zip(xs) {
                    *b = if let Value::Float(b) = self.operand(x)? { b } else { self.int(x)? as u64 };
                }
                let v = op.run(*wide, bits[0], bits[1]);
                match op.result(*wide) {
                    Ty::Float(_) => Value::Float(v),
                    Ty::Bool => Value::Bool(v != 0),
                    Ty::Int(t) => Value::Int(t.wrap_bits(i128::from(v))),
                    _ => unreachable!("no operation gives this"),
                }
            }
            Rvalue::Aggregate(_, v, fields) => Value::Adt(*v, fields.iter().map(|o| self.operand(o)).collect::<Run<_>>()?),
            Rvalue::Array(_, items) => Value::Seq(items.iter().map(|o| self.operand(o)).collect::<Run<_>>()?),
            Rvalue::Repeat(x, n) => Value::Seq(vec![self.operand(x)?; *n as usize]),
            Rvalue::Discr(p) => {
                let p = self.locate(p)?;
                let v = self.at(&p, |t| if let Target::One(Value::Adt(v, _)) = t { Some(*v) } else { None })?;
                v.map_or_else(|| self.fault("this has no variant"), |v| Ok(Value::Int(i128::from(v))))?
            }
            Rvalue::Empty(_) => Value::Seq(vec![]),
            Rvalue::Bytes(b) => self.lend(Value::Seq(b.iter().map(|b| Value::Int(i128::from(*b))).collect())),
        })
    }
}

impl IntTy {
    /// Like `wrap`, for any `i128`.
    fn wrap_bits(self, n: i128) -> i128 {
        let unused = 128 - self.bits;
        if self.signed { n << unused >> unused } else { ((n as u128) << unused >> unused) as i128 }
    }
}

/// The result of an operator, if it has one. Bools are 0 and 1 here.
pub fn compute(op: BinOp, a: i128, b: i128, t: Option<IntTy>) -> Option<Value> {
    let truth = |b| Some(Value::Bool(b));
    let number = match op {
        BinOp::Eq => return truth(a == b),
        BinOp::Ne => return truth(a != b),
        BinOp::Lt => return truth(a < b),
        BinOp::Le => return truth(a <= b),
        BinOp::Gt => return truth(a > b),
        BinOp::Ge => return truth(a >= b),
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        BinOp::Add => a.checked_add(b)?,
        BinOp::Sub => a.checked_sub(b)?,
        BinOp::Mul => a.checked_mul(b)?,
        BinOp::Div => a.checked_div(b)?,
        // The remainder of the least number and -1 faults too, as on the machine.
        BinOp::Rem => (t?.holds(a.checked_div(b)?)).then(|| a % b)?,
        BinOp::Shl | BinOp::Shr => {
            let t = t?;
            let n = u32::try_from(b).ok().filter(|n| *n < t.bits)?;
            if op == BinOp::Shl { t.wrap_bits(a << n) } else { a >> n }
        }
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Join => return None,
    };
    match t {
        Some(t) => t.holds(number).then_some(Value::Int(number)),
        None => truth(number != 0),
    }
}
