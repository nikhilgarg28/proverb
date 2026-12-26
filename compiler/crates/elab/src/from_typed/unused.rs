//! RFC 0050 U2 for what only a checked body can tell: a `needs` entry, or
//! a name given to a proof, that no source names is unused unless a proof
//! the search found names it. The checking pass writes those proofs into
//! the program (`fill_holes`, `Checked13::filling`), so this reads the
//! filled program after checking; it finds no proof a second time.

use std::collections::BTreeMap;

use proverb_core::chapter13::{self as c, check::FunctionPositions};
use proverb_core::{intern::FxMap, layered::LayeredVec};
use proverb_store::terms::{Layer, Store, grown};
use proverb_syntax::{Code, Diagnostic, Span};

use super::{FnOrigins, Unwritten, UnwrittenKind};

/// An entry of `needs` that nothing uses (W0004).
pub const UNUSED_NEED: Code = Code::warning(4);

/// The `needs` entries and proof names of a checked, filled program that no
/// proof, written or found, uses (RFC 0050 U2). A session keeps them, and
/// asks again only of the functions that changed.
#[derive(Default)]
pub struct Unused {
    last: Option<Tables>,
    /// The row in the origins of each function that leaves some unwritten.
    rows: FxMap<String, usize>,
    /// By that row, those of its `unwritten` that nothing uses, if any.
    found: BTreeMap<usize, Vec<usize>>,
}

/// What the answers were read from.
struct Tables {
    lineage: Vec<Layer>,
    signatures: c::Signatures,
    bodies: c::Bodies,
    erased: LayeredVec<(String, (c::FnSig, Option<c::Stmt>))>,
    origins: LayeredVec<FnOrigins>,
}

impl Unused {
    /// Follow the program `p`, whose functions stand where `at` says.
    pub fn update(
        &mut self,
        st: &Store,
        p: &c::Program,
        at: &FunctionPositions,
        origins: &LayeredVec<FnOrigins>,
    ) {
        let last = self.last.as_ref();
        let last = last.filter(|last| grown(&last.lineage, &st.lineage()));
        let changes = last.and_then(|last| {
            let origins = origins.client_changes(&last.origins)?;
            let mut names: Vec<&str> = vec![];
            let signatures = p.fns.client_changes(&last.signatures)?;
            let signatures = signatures.into_iter().filter(|&i| i < p.fns.len());
            names.extend(signatures.map(|i| p.fns.name(i).as_str()));
            let bodies = p.bodies.client_changes(&last.bodies)?;
            let bodies = bodies.into_iter().filter(|&i| i < p.bodies.len());
            names.extend(bodies.map(|i| p.bodies.name(i)));
            let erased = p.erased_fns.client_changes(&last.erased)?;
            let erased = erased.into_iter().filter_map(|i| p.erased_fns.get(i));
            names.extend(erased.map(|(name, _)| name.as_str()));
            Some((origins, names))
        });
        let mut rows: Vec<usize> = match (&changes, &self.last) {
            (Some((rows, _)), Some(last)) => {
                for &row in rows {
                    let old = last.origins.get(row).map(|old| old.name.as_str());
                    if let Some(old) = old.filter(|old| self.rows.get(*old) == Some(&row)) {
                        self.rows.remove(old);
                    }
                    self.found.remove(&row);
                }
                rows.clone()
            }
            _ => {
                *self = Self::default();
                (0..origins.len()).collect()
            }
        };
        rows.retain(|&row| {
            let of = origins.get(row).filter(|f| !f.unwritten.is_empty());
            of.is_some_and(|f| {
                self.rows.insert(f.name.clone(), row);
                true
            })
        });
        let names = changes.iter().flat_map(|(_, names)| names);
        rows.extend(names.filter_map(|&name| self.rows.get(name)));
        rows.sort_unstable();
        rows.dedup();
        for row in rows {
            let unused = unused(st, p, at, &origins[row]);
            if unused.is_empty() {
                self.found.remove(&row);
            } else {
                self.found.insert(row, unused);
            }
        }
        self.last = Some(Tables {
            lineage: st.lineage(),
            signatures: p.fns.clone(),
            bodies: p.bodies.clone(),
            erased: p.erased_fns.clone(),
            origins: origins.clone(),
        });
        #[cfg(debug_assertions)]
        if changes.is_some() {
            let mut whole = Self::default();
            whole.update(st, p, at, origins);
            assert_eq!((&self.rows, &self.found), (&whole.rows, &whole.found));
        }
    }

    /// The warnings by file, with the span of each declaring token as `span`
    /// gives it.
    pub fn warnings(&self, span: impl Fn(u32, u32) -> Span) -> Vec<(u32, Diagnostic)> {
        let origins = self.last.as_ref().map(|last| &last.origins);
        let found = self.found.iter().flat_map(|(&row, unused)| {
            let f = &origins.expect("the origins of what was found")[row];
            unused.iter().map(move |&i| (f.file, &f.unwritten[i]))
        });
        let warning = |(file, u): (u32, &Unwritten)| (file, warning(u, span(file, u.node.0)));
        found.map(warning).collect()
    }
}

/// Which of the entries and names that a function leaves unwritten its body
/// and its promises do not mention either.
fn unused(st: &Store, p: &c::Program, at: &FunctionPositions, f: &FnOrigins) -> Vec<usize> {
    let (body, gives) = match at.positions(&f.name) {
        Some((signature, body)) => (
            body.map(|i| p.bodies.read(i)),
            Some(&p.fns[signature].1.gives),
        ),
        None => {
            let erased = at.erased(&f.name).map(|i| &p.erased_fns[i].1);
            (
                erased
                    .and_then(|(_, body)| body.as_ref())
                    .map(c::Reading::Row),
                None,
            )
        }
    };
    let used = |u: &Unwritten| {
        let is = |x: &str| x == u.core;
        body.as_ref().is_some_and(|b| b.mentions(st, &is))
            || gives.is_some_and(|g| g.iter().any(|(_, t)| t.any_var(st, &is)))
    };
    let all = f.unwritten.iter().enumerate();
    all.filter(|(_, u)| !used(u)).map(|(i, _)| i).collect()
}

fn warning(u: &Unwritten, at: Span) -> Diagnostic {
    let name = &u.name;
    let (code, message, label, fix) = match u.kind {
        UnwrittenKind::Need => (
            UNUSED_NEED,
            format!("the `needs` entry `{name}` is never used"),
            "unused entry",
            "begin its name with `_` if callers must still give it, or remove it",
        ),
        UnwrittenKind::Param => (
            proverb_types::codes::UNUSED_PARAMETER,
            format!("the parameter `{name}` is never used"),
            "unused parameter",
            "begin its name with `_` if callers must still pass it, or remove it",
        ),
        UnwrittenKind::Local => (
            proverb_types::codes::UNUSED_LOCAL,
            format!("`{name}` is never used"),
            "unused name",
            "begin the name with `_`, or remove it",
        ),
    };
    Diagnostic::new(code, message, at, label).fix(fix, at, format!("_{name}"))
}
