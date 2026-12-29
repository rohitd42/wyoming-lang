//! Finds a certificate. A mistake here can only make `check` refuse a program.

use super::*;

pub fn solve(p: &Program, f: &Function) -> Res<Certificate> {
    let n = f.blocks.len();
    let mut live = vec![BTreeSet::new(); n];
    loop {
        let next: Vec<_> = f.blocks.iter().map(|b| live_in(p, f, b, &live)[0].clone()).collect();
        if next == live {
            break;
        }
        live = next;
    }
    let params: BTreeSet<Local> = f.param_locals().collect();
    let mut states = vec![None; n];
    states[0] = Some(State { sure: params.clone(), maybe: params, loans: BTreeMap::new() });
    let mut todo = vec![0];
    while let Some(b) = todo.pop() {
        let block = &f.blocks[b];
        let out = block_step(p, f, block, states[b].as_ref().unwrap(), &live_in(p, f, block, &live))?;
        for s in block.end.1.successors() {
            let joined = match &states[s] {
                None => out.clone(),
                Some(old) => join(old, &out),
            };
            if states[s].as_ref() != Some(&joined) {
                states[s] = Some(joined);
                todo.push(s);
            }
        }
    }
    Ok(Certificate { states: states.into_iter().map(Option::unwrap_or_default).collect(), live })
}

fn join(a: &State, b: &State) -> State {
    let mut loans = a.loans.clone();
    for (r, l) in &b.loans {
        loans.entry(*r).or_default().extend(l.iter().cloned());
    }
    State { sure: &a.sure & &b.sure, maybe: &a.maybe | &b.maybe, loans }
}
