//! Checks whole files.

use crate::lower::{Module, lower};
use crate::spec::{Obligation, Specs};
use crate::mir::{RESULT, Ty};
use crate::syntax::{Error, Res, err, parser::parse};
use crate::validate::{self, Doubt};
use crate::{borrow, codegen, elf, goals, llvm, logic, prover};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// Terms are taken apart recursively, so threads that work on them need room.
const STACK: usize = 512 << 20;

#[derive(Clone, Copy)]
pub struct Options {
    /// For each goal.
    pub limit: Duration,
    pub threads: usize,
}
impl Default for Options {
    fn default() -> Options {
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
        Options { limit: Duration::from_secs(10), threads }
    }
}

/// A goal without a proof.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Failure {
    pub line: u32,
    pub function: String,
    pub what: String,
    pub claim: String,
    /// What was known where the search got stuck.
    pub known: Vec<String>,
    pub out_of_time: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub proven: usize,
    pub failures: Vec<Failure>,
}

/// Runs something with a large stack, and turns a panic into an error.
pub fn with_stack<T: Send>(f: impl FnOnce() -> T + Send) -> Result<T, String> {
    std::thread::scope(|s| {
        let t = std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, f).map_err(|e| e.to_string())?;
        t.join().map_err(|e| {
            let text = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
            text.unwrap_or_else(|| "unknown".into())
        })
    })
}
fn internal(text: String) -> Error {
    Error { line: 0, text: format!("internal error: {text}") }
}

pub fn module(text: &str) -> Res<Module> {
    lower(&parse(text)?)
}

/// Everything about a program except for the proofs: types, ownership and promises.
/// Gives what remains to be proven.
fn obligations(m: &Module, limit: Duration) -> Res<Vec<Obligation>> {
    logic::reset();
    let mut specs = Specs::new(m);
    specs.define_all(&mut |g| prover::find(g, limit).ok())?;
    let mut out = vec![];
    specs.lemmas(&mut out)?;
    for (i, f) in m.program.functions.iter().enumerate() {
        goals::promises(&m.program, f)?;
        let c = borrow::solve(&m.program, f)?;
        borrow::check(&m.program, f, &c)?;
        out.extend(goals::goals(&specs, i, &c)?);
    }
    Ok(out)
}

pub fn check(text: &str, options: Options) -> Res<Report> {
    let next = AtomicUsize::new(0);
    let report = Mutex::new(Ok(Report::default()));
    // Terms belong to one thread, so each makes its own copy of the goals.
    let work = || -> Res<()> {
        let goals = obligations(&module(text)?, options.limit)?;
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(o) = goals.get(i) else { return Ok(()) };
            // Numbers beyond 128 bits end a search, but not the others.
            let search = || prover::prove(&o.goal, options.limit);
            let nothing = |_| Err(prover::Failure { facts: vec![], out_of_time: false });
            let result = catch_unwind(AssertUnwindSafe(search)).unwrap_or_else(nothing);
            let Ok(r) = &mut *report.lock().unwrap() else { return Ok(()) };
            match result {
                Ok(_) => r.proven += 1,
                Err(f) => r.failures.push(Failure {
                    line: o.line,
                    function: o.function.clone(),
                    what: o.what.clone(),
                    claim: o.goal.claim.to_string(),
                    known: f.facts.iter().map(|t| t.to_string()).collect(),
                    out_of_time: f.out_of_time,
                }),
            }
        }
    };
    std::thread::scope(|s| {
        for _ in 0..options.threads.max(1) {
            s.spawn(|| {
                if let Err(e) = with_stack(work).unwrap_or_else(|e| Err(internal(e))) {
                    *report.lock().unwrap() = Err(e);
                }
            });
        }
    });
    let mut report = report.into_inner().unwrap()?;
    report.failures.sort();
    Ok(report)
}

/// An executable, and the functions whose machine code could not be proven to do what
/// the program says.
pub struct Built {
    pub file: Vec<u8>,
    pub functions: usize,
    pub doubts: Vec<Doubt>,
}

/// Compiles a program that has been checked.
pub fn build(text: &str, options: Options) -> Res<Built> {
    let p = module(text)?.program;
    let main = p.functions.iter().position(|f| f.name == "main");
    let Some(main) = main else { return err(1, "an executable needs a function 'main'") };
    let f = &p.functions[main];
    if f.params > 0 || f.locals[RESULT].ty != Ty::Unit || !f.contract.requires.is_empty() {
        return err(f.line, "'main' takes nothing, returns nothing and requires nothing");
    }
    let codes = (0..p.functions.len()).map(|id| codegen::function(&p, id)).collect::<Res<Vec<_>>>()?;
    let e = elf::executable(&p, &codes, main);
    let doubts = validate::validate(&p, &e, options.limit, options.threads);
    Ok(Built { file: e.file, functions: codes.len(), doubts })
}

/// The program as LLVM IR, under the names it has in the source.
pub fn llvm(text: &str) -> Res<String> {
    Ok(llvm::program(&module(text)?.program, llvm::Names::Source))
}
