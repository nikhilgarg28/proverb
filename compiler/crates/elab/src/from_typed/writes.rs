//! What a path through a body has written so far (`elab.loop.writes`,
//! `elab.join`): for each local, which parts of it and when. The top of a
//! loop and a join point list what the paths that get there wrote on the way
//! to them, so that a place none of those writes keeps its value and what is
//! known of it.

use proverb_core::chapter13 as c;
use std::collections::BTreeMap;

/// The writes of one path, or of several that met.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Writes {
    /// By local, the path of fields to each part written, which is empty for
    /// all of it, with the time of its last write. A part below another one
    /// here was written after it.
    parts: BTreeMap<String, Vec<(Vec<String>, Time)>>,
}

/// When a write was elaborated: a later write has a later time, on whichever
/// path it is.
pub(super) type Time = u64;

impl Writes {
    /// The part of the local `x` that `path` leads to is written.
    pub fn write(&mut self, x: String, path: Vec<String>, time: Time) {
        let parts = self.parts.entry(x).or_default();
        parts.retain(|(q, _)| !q.starts_with(&path));
        parts.push((path, time));
    }

    /// The local `x` has ended.
    pub fn end(&mut self, x: &str) {
        self.parts.remove(x);
    }

    /// Those of another path too, with which this one meets, or which ran
    /// before it.
    pub fn extend(&mut self, other: &Writes) {
        for (x, theirs) in &other.parts {
            let Some(parts) = self.parts.get_mut(x) else {
                self.parts.insert(x.clone(), theirs.clone());
                continue;
            };
            for (path, time) in theirs {
                match parts.iter_mut().find(|(q, _)| q == path) {
                    Some((_, known)) => *known = (*known).max(*time),
                    None => parts.push((path.clone(), *time)),
                }
            }
        }
    }

    pub fn contains(&self, x: &str) -> bool {
        self.parts.contains_key(x)
    }

    /// The parts of the local `x` written since the point whose writes are
    /// `before`, none below another.
    pub fn since(&self, before: &Writes, x: &str) -> Vec<Vec<String>> {
        let old = before.parts.get(x).map_or(&[][..], Vec::as_slice);
        let mut out: Vec<Vec<String>> = vec![];
        for part in self.parts.get(x).into_iter().flatten() {
            let (path, _) = part;
            if !old.contains(part) && !out.iter().any(|q| path.starts_with(q)) {
                out.retain(|q| !q.starts_with(path));
                out.push(path.clone());
            }
        }
        out
    }
}

/// The fields from the local of `p` down to `p`, up to the first step that
/// is not one.
pub(super) fn fields(p: &c::Place) -> Vec<String> {
    let mut steps = vec![];
    let mut at = p;
    loop {
        at = match at {
            c::Place::Loc { .. } | c::Place::Stat { .. } => break,
            c::Place::Field { p, f } => {
                steps.push(f.clone());
                p
            }
            c::Place::Elem { p, .. }
            | c::Place::Fixed { p, .. }
            | c::Place::ElemAt { p, .. }
            | c::Place::Range { p, .. }
            | c::Place::Payload { p, .. }
            | c::Place::AnyPayload { p } => {
                // what is below this step is part of what it is a step of
                steps.clear();
                p
            }
        };
    }
    steps.reverse();
    steps
}

/// The part of `path`, the fields to a place written, that a write changes by
/// itself. The sides of a `Merged` may be one place, so a write in one of them
/// is a write to all of it (`core.check.merged`).
pub(super) fn apart(mut path: Vec<String>) -> Vec<String> {
    if let Some(n) = path.iter().position(|f| c::other_side(f).is_some()) {
        path.truncate(n);
    }
    path
}
