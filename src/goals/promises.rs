//! Promises that show from the calls alone.

use super::*;

/// Whether one function may end up calling another, directly or not.
pub fn may_call(p: &Program, from: usize, to: usize) -> bool {
    let mut seen = BTreeSet::from([from]);
    let mut todo = vec![from];
    while let Some(f) = todo.pop() {
        for b in &p.functions[f].blocks {
            if let End::Call { function, .. } = b.end.1 {
                if function == to {
                    return true;
                }
                if seen.insert(function) {
                    todo.push(function);
                }
            }
        }
    }
    false
}

/// A function may only call others that promise as much.
pub fn promises(p: &Program, f: &Function) -> Res<()> {
    for b in &f.blocks {
        let line = b.end.0;
        match &b.end.1 {
            End::Call { function, .. } => {
                let g = &p.functions[*function];
                let missing = if f.promises.never_panics && !g.promises.never_panics {
                    "never_panics"
                } else if f.promises.total && !g.promises.total {
                    "total"
                } else if g.promises.io && !f.promises.io {
                    return err(line, format!("'{}' does input or output, so '{}' has to say so with '#[io]'", g.name, f.name));
                } else {
                    continue;
                };
                return err(line, format!("'{}' promises '{missing}', but calls '{}' which does not", f.name, g.name));
            }
            End::Act { act: Act::Read, .. } if !f.promises.io => return err(line, format!("'{}' reads, so it has to say so with '#[io]'", f.name)),
            End::Print(..) if !f.promises.io => return err(line, format!("'{}' prints, so it has to say so with '#[io]'", f.name)),
            _ => {}
        }
    }
    Ok(())
}
