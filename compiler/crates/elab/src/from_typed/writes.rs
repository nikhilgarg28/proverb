//! What a path through a body writes (`elab.join`): for each local of an
//! enclosing scope, which part of it. A join point lists those parts, so
//! that a field no path writes keeps its value and what is known of it.

use proverb_core::chapter13 as c;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Default)]
pub(super) struct Writes {
    /// The locals written as a whole.
    whole: BTreeSet<String>,
    /// The locals a field is written of, with the paths to those fields,
    /// none below another. A local may be in `whole` too.
    fields: BTreeMap<String, Vec<Vec<String>>>,
}

/// The path to all of a local.
pub(super) const WHOLE: &[Vec<String>] = &[vec![]];

impl Writes {
    /// All of the local `x` is written.
    pub fn whole(&mut self, x: String) {
        self.whole.insert(x);
    }

    /// The place `p` is written, a part of the local `x`: a write below a
    /// field, into an element or a variant's payload, writes the field.
    pub fn place(&mut self, x: String, p: &c::Place) {
        let path = fields(p);
        if path.is_empty() {
            self.whole(x);
        } else {
            self.field(x, path);
        }
    }

    fn field(&mut self, x: String, path: Vec<String>) {
        let paths = self.fields.entry(x).or_default();
        if !paths.iter().any(|q| path.starts_with(q)) {
            paths.retain(|q| !q.starts_with(&path));
            paths.push(path);
        }
    }

    pub fn extend(&mut self, other: &Writes) {
        self.whole.extend(other.whole.iter().cloned());
        for (x, paths) in &other.fields {
            for path in paths {
                self.field(x.clone(), path.clone());
            }
        }
    }

    pub fn contains(&self, x: &str) -> bool {
        self.whole.contains(x) || self.fields.contains_key(x)
    }

    /// The paths to what is written of the local `x`: [`WHOLE`] where that
    /// is all of it.
    pub fn paths(&self, x: &str) -> &[Vec<String>] {
        if self.whole.contains(x) {
            WHOLE
        } else {
            self.fields.get(x).map_or(&[], |paths| paths)
        }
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
