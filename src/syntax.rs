//! The surface language as a tree.

pub mod lexer;
pub mod parser;
mod walk;
#[cfg(test)]
mod tests;

use crate::mir::Promises;
use std::fmt::{Display, Formatter};
use std::rc::Rc;

/// A mistake in the source, with its line.
#[derive(Clone, Debug, PartialEq)]
pub struct Error {
    pub line: u32,
    pub text: String,
}
pub type Res<T> = Result<T, Error>;

pub fn err<T>(line: u32, text: impl Into<String>) -> Res<T> {
    Err(Error { line, text: text.into() })
}

impl Display for Error {
    fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.text)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum TyExpr {
    Name(String, Vec<TyExpr>),
    Ref(bool, Box<TyExpr>),
    Slice(Box<TyExpr>),
    Array(Box<TyExpr>, Rc<Expr>),
    Unit,
    Never,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// Only in specifications.
    Implies,
    Join,
}
impl BinOp {
    /// The comparison that says the same with its sides swapped.
    pub fn mirrored(self) -> BinOp {
        match self {
            BinOp::Lt => BinOp::Gt,
            BinOp::Gt => BinOp::Lt,
            BinOp::Le => BinOp::Ge,
            BinOp::Ge => BinOp::Le,
            op => op,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
    Deref,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub line: u32,
    pub kind: Kind,
}
type Sub = Rc<Expr>;

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    /// With the type it names at the end, as in `1u8`.
    Int(i128, Option<String>),
    /// As it is written, so that it is rounded only once.
    Float(String, Option<String>),
    Bool(bool),
    Bytes(Vec<u8>),
    /// `a`, `Enum::Variant` or `function::<T>`.
    Path(Vec<String>, Vec<TyExpr>),
    Call(Sub, Vec<Expr>),
    Method(Sub, String, Vec<Expr>),
    Field(Sub, String),
    Index(Sub, Sub),
    /// `s[a..b]`, where both ends are optional.
    Range(Sub, Option<Sub>, Option<Sub>),
    Unary(UnOp, Sub),
    Binary(BinOp, Sub, Sub),
    Ref(bool, Sub),
    Cast(Sub, TyExpr),
    Assign(Sub, Sub),
    AssignOp(BinOp, Sub, Sub),
    Block(Block),
    Unsafe(Block),
    /// Waits for an async function, in another one or with `block_on`.
    Await(Rc<Expr>),
    If(Sub, Block, Option<Sub>),
    While(Sub, LoopSpec, Block),
    Loop(LoopSpec, Block),
    For(String, Sub, Sub, LoopSpec, Block),
    Match(Sub, Vec<Arm>),
    Return(Option<Sub>),
    Break,
    Continue,
    Struct(String, Vec<TyExpr>, Vec<(String, Expr)>),
    Array(Vec<Expr>),
    Repeat(Sub, Sub),
    Panic,
    /// Tested at run time.
    Assert(Sub),
    Print(Sub),
    Read(Sub),
    Closure(Rc<Closure>),
    // Only in specifications.
    Forall(String, TyExpr, Sub),
    Exists(String, TyExpr, Sub),
    Is(Sub, String),
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct LoopSpec {
    pub invariants: Vec<Expr>,
    pub decreases: Option<Sub>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub line: u32,
    pub pattern: Pattern,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    /// `_`
    Any,
    Name(String),
    Int(i128),
    Bool(bool),
    /// `Enum::Variant(a, _)`, or just the variant.
    Variant(String, Vec<Option<String>>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Closure {
    pub params: Vec<Param>,
    pub ret: Option<TyExpr>,
    pub contract: Contract,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// The value of the block.
    pub last: Option<Sub>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Let { line: u32, name: String, mutable: bool, ty: Option<TyExpr>, init: Option<Expr> },
    /// `let S { a, b } = s;` takes a value apart.
    Unpack { line: u32, name: String, fields: Vec<(String, Option<String>)>, init: Expr },
    Expr(Expr),
    /// `proof { ... }`, which leaves no trace in the program.
    Proof(Vec<ProofStmt>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum ProofStmt {
    /// Has to be proven, and may then be used.
    Assert(Expr),
    /// `assert { a } by { ... }`, where only the last part sees what comes out of the
    /// proof. If it is a `forall`, the proof is about any one value.
    AssertBy(Expr, Vec<ProofStmt>),
    Lemma(u32, String, Vec<Expr>),
    Let(u32, String, Expr),
    If(Expr, Vec<ProofStmt>, Vec<ProofStmt>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: String,
    pub mutable: bool,
    pub ty: TyExpr,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Contract {
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
}

/// A type parameter and what it has to provide.
#[derive(Clone, Debug, PartialEq)]
pub struct Generic {
    pub name: String,
    pub bounds: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    pub line: u32,
    pub name: String,
    pub generics: Vec<Generic>,
    pub params: Vec<Param>,
    pub ret: TyExpr,
    pub contract: Contract,
    pub promises: Promises,
    /// Callers have to say `unsafe`, or `await`.
    pub is_unsafe: bool,
    pub is_async: bool,
    /// Missing in a trait.
    pub body: Option<Block>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SpecFunction {
    pub line: u32,
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TyExpr,
    pub decreases: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Lemma {
    pub line: u32,
    pub name: String,
    pub params: Vec<Param>,
    pub contract: Contract,
    pub body: Vec<ProofStmt>,
}

/// A struct is a type with one variant of its own name.
#[derive(Clone, Debug, PartialEq)]
pub struct TypeDef {
    pub line: u32,
    pub name: String,
    pub generics: Vec<Generic>,
    pub is_enum: bool,
    pub variants: Vec<(String, Vec<(String, TyExpr)>)>,
    pub invariants: Vec<Expr>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Impl {
    pub line: u32,
    pub generics: Vec<Generic>,
    pub of: Option<String>,
    pub target: TyExpr,
    pub functions: Vec<Rc<Function>>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Function(Rc<Function>),
    Spec(Rc<SpecFunction>),
    Lemma(Rc<Lemma>),
    Type(Rc<TypeDef>),
    Impl(Rc<Impl>),
    Trait(u32, String, Vec<Rc<Function>>),
    Const(u32, String, TyExpr, Expr),
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct File {
    /// Overflow and bad indices panic instead of having to be ruled out.
    pub checked: bool,
    pub items: Vec<Item>,
}
