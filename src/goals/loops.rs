//! Loops, which only rely on their invariants.

use super::state::{Io, Round};
use super::*;
use crate::mir::Loop;
use std::collections::BTreeMap;

/// What a loop may do to a local.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Change {
    /// It is a reference, and only what it leads to changes.
    Through,
    Whole,
}

impl Exec<'_> {
    /// At the head of a loop. False if this path ends here, as it has been around once.
    pub fn at_loop(&mut self, b: usize, head: &Loop, s: &mut State) -> Res<bool> {
        self.line = head.line;
        let before = s.loops.iter().find(|l| l.head == b).cloned();
        self.invariants(s, head, Some(if before.is_some() { "this invariant after a round of the loop" } else { "this invariant before the loop" }))?;
        if let Some(before) = before {
            // The assumptions about the loop are only right if nothing else changed.
            let changes = self.changes(b);
            let same = |l: Local| changes.contains_key(&l) || s.locals[l].is_none() || s.locals[l] == before.locals[l];
            let through = |l: Local| changes.get(&l) != Some(&Change::Through) || s.locals[l].map(|v| v.end) == before.locals[l].map(|v| v.end);
            let io = self.does_io(b) || s.io == before.io;
            if !io || !(0..s.locals.len()).all(|l| same(l) && through(l)) {
                return err(head.line, "internal error: this loop changes more than was thought");
            }
            if let (Some(old), Some(new)) = (before.measure, self.loop_measure(s, head)?) {
                self.line = head.line;
                self.show(s, "that the loop ends", and(le(int(0), old), lt(new, old)));
            }
            return Ok(false);
        }
        for (l, change) in self.changes(b) {
            let sure = self.c.states[b].sure.contains(&l);
            let ty = &self.f.locals[l].ty;
            let old = s.locals[l].take();
            s.discriminants.remove(&l);
            if !sure || ty.is_ref() && !self.c.live[b].contains(&l) {
                continue;
            }
            let mut v = self.unknown(s, &self.f.locals[l].name, ty);
            if change == Change::Through {
                v.end = old.and_then(|v| v.end);
                if let (Some(end), Ty::Slice(_)) = (v.end, ty.target()) {
                    s.learn(eq(len(v.now), len(end)));
                }
            }
            s.finished.remove(&l);
            s.locals[l] = Some(v);
        }
        for l in 0..s.locals.len() {
            if !self.c.states[b].sure.contains(&l) {
                s.locals[l] = None;
            }
        }
        if self.does_io(b) {
            s.io = Io::unknown();
        }
        self.invariants(s, head, None)?;
        let measure = self.loop_measure(s, head)?;
        if measure.is_none() && self.f.promises.total {
            return err(head.line, "in a total function every loop needs a 'decreases'");
        }
        s.loops.push(Round { head: b, measure, locals: s.locals.clone(), io: s.io });
        Ok(true)
    }

    fn does_io(&self, head: usize) -> bool {
        self.inside(head).iter().any(|i| match self.f.blocks[*i].end.1 {
            End::Print(..) | End::Act { act: Act::Read, .. } => true,
            End::Call { function, .. } => self.p.functions[function].promises.io,
            _ => false,
        })
    }

    /// Proves the invariants, or assumes them if there is nothing to call them.
    fn invariants(&mut self, s: &mut State, head: &Loop, what: Option<&str>) -> Res<()> {
        if let Some((i, from, to)) = head.range {
            let [i, from, to] = [i, from, to].map(|l| s.locals[l].expect("set before the loop").now);
            let claim = and(le(from, i), or(le(i, to), eq(i, from)));
            match what {
                Some(_) => self.show(s, "that the counter stays in its range", claim),
                None => s.learn(claim),
            }
        }
        for i in &head.invariants {
            let claim = self.specs.formula(&i.expr, &self.env(s, &i.scope))?;
            match what {
                Some(what) => {
                    self.line = i.expr.line;
                    self.show(s, what, claim);
                }
                None => s.learn(claim),
            }
        }
        Ok(())
    }

    fn loop_measure(&self, s: &State, head: &Loop) -> Res<Option<Term>> {
        if let Some((i, _, to)) = head.range {
            return Ok(Some(sub(s.locals[to].unwrap().now, s.locals[i].unwrap().now)));
        }
        head.decreases.as_ref().map(|m| self.specs.number(&m.expr, &self.env(s, &m.scope))).transpose()
    }

    /// The blocks of a loop: those that every path enters through the head, and from which
    /// it can get back there.
    fn inside(&self, head: usize) -> BTreeSet<usize> {
        let blocks = &self.f.blocks;
        let next = |b: usize| blocks[b].end.1.successors();
        // What can be reached without the head is outside.
        let mut outside = BTreeSet::from([0, head]);
        let mut todo: Vec<usize> = [0].into_iter().filter(|b| *b != head).collect();
        while let Some(b) = todo.pop() {
            todo.extend(next(b).into_iter().filter(|s| outside.insert(*s)));
        }
        let mut back = BTreeSet::from([head]);
        loop {
            let more: Vec<usize> = (0..blocks.len()).filter(|b| !outside.contains(b) && !back.contains(b) && next(*b).iter().any(|s| back.contains(s))).collect();
            if more.is_empty() {
                return back;
            }
            back.extend(more);
        }
    }

    fn changes(&self, head: usize) -> BTreeMap<Local, Change> {
        let mut out = BTreeMap::new();
        let mut add = |p: &Place| {
            let how = if p.proj.first() == Some(&Proj::Deref) { Change::Through } else { Change::Whole };
            let old = out.entry(p.local).or_insert(how);
            if how > *old {
                *old = how;
            }
        };
        for b in self.inside(head) {
            for (_, s) in &self.f.blocks[b].stmts {
                match s {
                    Stmt::Assign(to, r) => {
                        add(to);
                        if let Rvalue::Ref(true, p) | Rvalue::Slice(true, p, ..) = r {
                            add(p);
                        }
                    }
                    Stmt::Unpack(_, _, to) => to.iter().for_each(|(_, l)| add(&(*l).into())),
                    Stmt::Dead(_) | Stmt::Proof(..) => {}
                }
            }
            if let End::Call { to, .. } | End::Act { to, .. } = self.f.blocks[b].end.1 {
                add(&to.into());
            }
        }
        out
    }
}
