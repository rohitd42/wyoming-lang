//! Compares the machine code in an executable with the program it came from, one
//! function at a time.
//!
//! Each function is compared while nothing is known about those it calls, except that a
//! call with the same arguments, memory and output so far does the same on both sides.
//! That this holds for all functions follows by induction on the length of a run.

#[cfg(test)]
mod tests;

use crate::elf::Executable;
use crate::lift;
use crate::llvm::{self, ALONE, Names, constant, declarations};
use crate::mir::Program;
use proof_compiler::equiv::{Options, Report, Side, Verdict};
use proof_compiler::ir::Module;
use proof_compiler::parser::parse_module;
use proof_compiler::suite::check_all;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// Why a function was not proven to be compiled correctly.
#[derive(Clone, Debug, PartialEq)]
pub struct Doubt {
    pub function: String,
    pub why: String,
}

/// Both translations of a function: from MIR, and from the executable.
pub fn both(p: &Program, e: &Executable, id: usize) -> Result<[String; 2], String> {
    let (meant, constants) = llvm::function(p, id, Names::Alone);
    let constants: String = constants.iter().enumerate().map(|(k, b)| constant(&format!("bytes.{id}.{k}"), b)).collect();
    let (found, own) = lift::function(p, e, id, Names::Alone)?;
    let outside = declarations(p, Names::Alone, 0..p.functions.len());
    Ok([format!("{outside}{constants}{meant}"), format!("{outside}{own}{found}")])
}

fn read(text: &str) -> Result<Module, String> {
    let mut m = parse_module(text).map_err(|e| e.to_string())?;
    m.aborting_calls = vec!["abort".into()];
    Ok(m)
}

/// Asks whether two texts from `both` mean the same.
pub fn compare([a, b]: &[String; 2], limit: Duration) -> Result<Report, String> {
    let (a, b) = (read(a)?, read(b)?);
    let side = |label, module| Side { label, module, function: "", library: None };
    let options = Options { timeout: limit, ..Options::default() };
    let mut reports = check_all(side("program", &a), side("machine code", &b), &[(ALONE.into(), ALONE.into())], &options);
    reports.pop().ok_or("no answer".into())
}

/// Assumptions that the text at the top of this file accounts for, or that the runtime
/// takes care of.
fn fine(p: &Program) -> Vec<String> {
    let mut out = vec![
        // If not, the runtime ends the process.
        "writing to a stream succeeds".to_string(),
        // Constants are in memory of their own, that nobody hands out as something else.
        "pointers from the caller do not point into global variables".into(),
    ];
    out.extend((0..p.functions.len()).map(|id| format!("{} does the same when either side calls it", Names::Alone.of(p, id))));
    out
}

fn judge(texts: &[String; 2], fine: &[String], limit: Duration) -> Result<(), String> {
    let report = compare(texts, limit)?;
    match report.verdict {
        Verdict::Proved => match report.assumptions.iter().find(|a| !fine.contains(a)) {
            Some(a) => Err(format!("the proof assumes that {a}")),
            None => Ok(()),
        },
        Verdict::ProvedUpTo(n) => Err(format!("proven only for up to {n} rounds of each loop: {}", report.limit.unwrap_or_default())),
        Verdict::Different(c) => {
            let inputs: Vec<String> = c.inputs.iter().map(|(n, v)| format!("{n} = {v}")).collect();
            Err(format!("the machine code differs for {}: it {}, but should have: {}", inputs.join(", "), c.results[1], c.results[0]))
        }
        Verdict::Unknown(why) => Err(why),
    }
}

fn judge_safely(text: &Result<[String; 2], String>, fine: &[String], limit: Duration) -> Result<(), String> {
    let run = || text.as_ref().map_err(String::clone).and_then(|t| judge(t, fine, limit));
    catch_unwind(AssertUnwindSafe(run)).unwrap_or_else(|_| Err("internal error".into()))
}

/// Checks all functions, some at the same time. Gives those without a proof.
pub fn validate(p: &Program, e: &Executable, limit: Duration, threads: usize) -> Vec<Doubt> {
    let texts: Vec<(usize, Result<[String; 2], String>)> = (0..p.functions.len()).map(|id| (id, both(p, e, id))).collect();
    let fine = fine(p);
    let next = AtomicUsize::new(0);
    let doubts = Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..threads.clamp(1, texts.len().max(1)) {
            s.spawn(|| {
                while let Some((id, text)) = texts.get(next.fetch_add(1, Ordering::Relaxed)).map(|t| (t.0, &t.1)) {
                    if judge_safely(text, &fine, limit).is_err() {
                        doubts.lock().unwrap().push(id);
                    }
                }
            });
        }
    });
    let mut doubts = doubts.into_inner().unwrap();
    doubts.sort();
    // The solver goes by the time of day, so on a busy computer it may give up early. The
    // second try is not shared with others, and takes longer.
    let again = |id: usize| judge_safely(&texts[id].1, &fine, limit * 2).err().map(|why| Doubt { function: p.functions[id].name.clone(), why });
    doubts.into_iter().filter_map(again).collect()
}
