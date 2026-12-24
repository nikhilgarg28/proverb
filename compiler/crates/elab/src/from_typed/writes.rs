//! What a path through a body writes (`elab.join`): for each local of an
//! enclosing scope, which part of it. A join point lists those parts, so
//! that a field no path writes keeps its value and what is known of it.

use proverb_core::chapter13 as c;
use std::collections::BTreeMap;

/// The written parts of each local, none below another: a part is the
/// fields from the local down to it, none for all of the local.
#[derive(Clone, Default)]
pub(super) struct Writes(BTreeMap<String, Vec<Vec<String>>>);

impl Writes {
    /// All of the local `x` is written.
    pub fn whole(&mut self, x: String) {
        self.0.insert(x, vec![vec![]]);
    }

    /// The place `p` is written, a part of the local `x`: a write below a
    /// field, into an element or a variant's payload, writes the field.
    pub fn place(&mut self, x: String, p: &c::Place) {
        self.part(x, fields(p));
    }

    fn part(&mut self, x: String, part: Vec<String>) {
        let parts = self.0.entry(x).or_default();
        if !parts.iter().any(|q| part.starts_with(q)) {
            parts.retain(|q| !q.starts_with(&part));
            parts.push(part);
        }
    }

    pub fn extend(&mut self, other: &Writes) {
        for (x, parts) in &other.0 {
            for part in parts {
                self.part(x.clone(), part.clone());
            }
        }
    }

    pub fn contains(&self, x: &str) -> bool {
        self.0.contains_key(x)
    }

    /// The written parts of the local `x`.
    pub fn parts(&self, x: &str) -> &[Vec<String>] {
        self.0.get(x).map_or(&[], |parts| parts)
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
