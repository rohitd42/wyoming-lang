//! Compares the machine code in an executable with the program it came from, one piece
//! of a function at a time (see `pieces`).
//!
//! Each piece is compared while nothing is known about those it calls, except that a
//! call with the same arguments, memory and output so far does the same on both sides.
//! That this holds for all pieces follows by induction on the length of a run.

#[cfg(test)]
mod tests;

use crate::elf::Executable;
use crate::float::ALL;
use crate::lift;
use crate::llvm::{self, ALONE, LARGE_COPY, LARGE_FILL, Names, constant};
use crate::mir::Program;
use crate::pieces::{self, Pieces};
use crate::same::same;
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

/// Both translations of each piece of a function: from MIR, and from the executable.
pub fn pieces(p: &Program, e: &Executable, id: usize) -> Result<Vec<[String; 2]>, String> {
    let f = &p.functions[id];
    let pieces = Pieces::new(p, f, e.cuts[id].iter().map(|c| c.block).collect());
    let outside = llvm::piece_declarations(p, f, &pieces);
    let own = lift::constants(e, id)?;
    let starts = std::iter::once(None).chain(pieces.cuts.iter().map(|b| Some(*b)));
    let both = |start| {
        let (meant, constants) = llvm::piece(p, id, &pieces, start)?;
        let constants: String = constants.iter().enumerate().map(|(k, b)| constant(&format!("bytes.{id}.{k}"), b)).collect();
        let found = lift::piece(p, e, id, &pieces, start)?;
        Ok([format!("{outside}{constants}{meant}"), format!("{outside}{own}{found}")])
    };
    starts.map(both).collect()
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
    let mut names = ["read", "heap.new", "heap.free", "heap.grow", "thread.join"].map(String::from).to_vec();
    names.extend((0..p.functions.len()).map(|id| Names::Numbered.of(p, id)));
    names.extend((0..p.functions.iter().map(|f| f.blocks.len()).max().unwrap_or(0)).map(pieces::name));
    names.extend([LARGE_COPY.into(), LARGE_FILL.into()].into_iter().chain([2, 4, 8].map(llvm::repeat_name)));
    names.extend(ALL.into_iter().flat_map(|op| [false, true].map(|wide| llvm::float_name(op, wide))));
    out.extend(names.iter().map(|n| format!("{n} does the same when either side calls it")));
    out
}

fn judge(texts: &[String; 2], fine: &[String], limit: Duration) -> Result<(), String> {
    if same(&texts[0], &texts[1]) {
        return Ok(());
    }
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

fn judge_safely(text: &[String; 2], fine: &[String], limit: Duration) -> Result<(), String> {
    catch_unwind(AssertUnwindSafe(|| judge(text, fine, limit))).unwrap_or_else(|_| Err("internal error".into()))
}

/// Checks all functions, some at the same time. Gives those without a proof.
pub fn validate(p: &Program, e: &Executable, limit: Duration, threads: usize) -> Vec<Doubt> {
    let mut doubts: Vec<(usize, String)> = vec![];
    let mut texts: Vec<(usize, [String; 2])> = vec![];
    for id in 0..p.functions.len() {
        match pieces(p, e, id) {
            Ok(all) => texts.extend(all.into_iter().map(|t| (id, t))),
            Err(why) => doubts.push((id, why)),
        }
    }
    let fine = fine(p);
    let next = AtomicUsize::new(0);
    let open = Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..threads.clamp(1, texts.len().max(1)) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some((_, text)) = texts.get(i) else { break };
                    if judge_safely(text, &fine, limit).is_err() {
                        open.lock().unwrap().push(i);
                    }
                }
            });
        }
    });
    let mut open = open.into_inner().unwrap();
    open.sort();
    // The solver goes by the time of day, so on a busy computer it may give up early. The
    // second try is not shared with others, and takes longer.
    for i in open {
        let (id, text) = &texts[i];
        if doubts.iter().all(|d| d.0 != *id) && let Err(why) = judge_safely(text, &fine, limit * 2) {
            doubts.push((*id, why));
        }
    }
    doubts.sort();
    doubts.into_iter().map(|(id, why)| Doubt { function: p.functions[id].name.clone(), why }).collect()
}
