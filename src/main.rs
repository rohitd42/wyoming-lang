//! The command line.

use std::process::ExitCode;
use std::time::{Duration, Instant};
use wyoming::driver::{self, Options};
use wyoming::interp::{Machine, Stop};

const HELP: &str = "\
wyo: the Wyoming compiler and proof checker

  wyo check FILE    prove that every function keeps its contract
  wyo build FILE    check, compile, and prove that the machine code does the same
  wyo run FILE      interpret main, noticing every fault
  wyo mir FILE      show the program in the form that proofs are about
  wyo llvm FILE     translate to LLVM IR, to compare it with other languages

  -o PATH           where the result goes
  --unproved        build even without proofs; the result promises nothing
  --limit SECONDS   how long to look for each proof (10)
  --explain         show what was known where a proof got stuck
";

fn main() -> ExitCode {
    // Panics become errors, which are shown where they belong.
    std::panic::set_hook(Box::new(|_| {}));
    match run(std::env::args().skip(1).collect()) {
        Ok(ok) => if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE },
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}

fn run(args: Vec<String>) -> Result<bool, String> {
    let mut options = Options::default();
    let (mut explain, mut unproved, mut output) = (false, false, None);
    let mut words = vec![];
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--limit" => {
                let n = args.next().and_then(|n| n.parse::<u64>().ok()).filter(|n| *n > 0);
                options.limit = Duration::from_secs(n.ok_or("--limit needs a number of seconds")?);
            }
            "--explain" => explain = true,
            "--unproved" => unproved = true,
            "-o" => output = Some(args.next().ok_or("-o needs a path")?),
            "--version" => words.push("version".into()),
            "--help" | "-h" => words.push("help".into()),
            a if a.starts_with('-') => return Err(format!("unknown option {a}")),
            _ => words.push(a),
        }
    }
    let words: Vec<&str> = words.iter().map(String::as_str).collect();
    let (command, file) = match words.as_slice() {
        [] | ["help", ..] => {
            print!("{HELP}");
            return Ok(true);
        }
        ["version", ..] => {
            println!("wyo {}", env!("CARGO_PKG_VERSION"));
            return Ok(true);
        }
        [command, file] => (*command, *file),
        _ => return Err("expected a command and a file; see 'wyo help'".into()),
    };
    let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let place = |e: wyoming::syntax::Error| format!("{file}:{}: {}", e.line, e.text);
    match command {
        "check" => check(file, &text, options, explain).map_err(place),
        "build" => {
            let output = output.unwrap_or_else(|| file.strip_suffix(".wyo").map_or(format!("{file}.out"), String::from));
            if !check(file, &text, options, explain).map_err(place)? && !unproved {
                return Err("not everything is proven, so nothing was built".into());
            }
            build(&text, &output, options, unproved, &place)
        }
        "llvm" => {
            let text = driver::with_stack(|| driver::llvm(&text))?.map_err(place)?;
            match output {
                Some(path) => std::fs::write(&path, text).map_err(|e| format!("{path}: {e}"))?,
                None => print!("{text}"),
            }
            Ok(true)
        }
        "mir" => {
            let shown = driver::with_stack(|| {
                let m = driver::module(&text)?;
                Ok(m.program.functions.iter().map(|f| m.program.show(f)).collect::<Vec<_>>().join("\n"))
            })?;
            print!("{}", shown.map_err(place)?);
            Ok(true)
        }
        "run" => driver::with_stack(|| {
            let m = driver::module(&text).map_err(place)?;
            let main = m.program.functions.iter().position(|f| f.name == "main" && f.params == 0).ok_or(format!("{file}: there is no function 'main()'"))?;
            let mut machine = Machine::new(&m.program, u64::MAX);
            machine.input = Box::new(std::io::stdin());
            let result = machine.call(main, vec![]);
            std::io::Write::write_all(&mut std::io::stdout(), &machine.output).map_err(|e| e.to_string())?;
            match result {
                Ok(_) => Ok(true),
                Err(Stop::Panic) => Err("the program panicked".into()),
                Err(Stop::Fault(line, what)) => Err(format!("{file}:{line}: fault: {what}")),
                Err(Stop::TooLong) => Err("the program recursed too deep for the interpreter".into()),
            }
        })?,
        _ => Err(format!("unknown command '{command}'; see 'wyo help'")),
    }
}

fn build(text: &str, output: &str, options: Options, unproved: bool, place: &(dyn Fn(wyoming::syntax::Error) -> String + Sync)) -> Result<bool, String> {
    let start = Instant::now();
    let built = driver::with_stack(|| driver::build(text, options))?.map_err(place)?;
    for d in &built.doubts {
        println!("the machine code of '{}' is not proven to be right: {}", d.function, d.why);
    }
    let good = built.functions - built.doubts.len();
    println!("machine code of {good} of {} functions proven, {:.2?}", built.functions, start.elapsed());
    if !built.doubts.is_empty() && !unproved {
        return Err("the machine code is not proven, so nothing was built".into());
    }
    write_executable(output, &built.file).map_err(|e| format!("{output}: {e}"))?;
    println!("wrote {output}");
    Ok(true)
}

fn write_executable(path: &str, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;
    // A file that is running cannot be written, but it can be replaced.
    let new = format!("{path}.new");
    let _ = std::fs::remove_file(&new);
    let mut file = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o755).open(&new)?;
    file.write_all(bytes)?;
    drop(file);
    std::fs::rename(&new, path)
}

fn check(file: &str, text: &str, options: Options, explain: bool) -> Result<bool, wyoming::syntax::Error> {
    let start = Instant::now();
    let m = driver::module(text)?;
    for (line, name) in &m.unused {
        eprintln!("{file}:{line}: warning: nothing uses the generic function '{name}', so it was not checked");
    }
    let report = driver::check(text, options)?;
    for f in &report.failures {
        let why = if f.out_of_time { " in time" } else { "" };
        println!("{file}:{}: cannot prove{why} in '{}': {}", f.line, f.function, f.what);
        if explain {
            println!("      wanted: {}", f.claim);
            f.known.iter().for_each(|k| println!("      known: {k}"));
        }
    }
    let total = report.proven + report.failures.len();
    println!("{} of {total} goals proven, {} functions, {:.2?}", report.proven, m.program.functions.len(), start.elapsed());
    Ok(report.failures.is_empty())
}
