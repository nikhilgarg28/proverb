//! RFC 0050 U2 for what only a checked body can tell: a `needs` entry, or
//! a name given to a proof, that no source names is unused unless a proof
//! the search found names it. The checking pass writes those proofs into
//! the program (`fill_holes`, `Checked13::filling`), so this reads the
//! filled program once, after checking; it finds nothing a second time.

use proverb_core::{chapter13 as c, intern::FxMap};
use proverb_syntax::{Code, Diagnostic, Span};

use super::{FnOrigins, UnwrittenKind};

/// An entry of `needs` that nothing uses (W0004).
pub const UNUSED_NEED: Code = Code::warning(4);

/// The warnings for the unused entries and proof names of each function
/// of the checked, filled program `p`: by file, with the span of each
/// declaring token as `span` gives it.
pub fn unused_entries<'a>(
    st: &proverb_store::terms::Store,
    p: &c::Program,
    origins: impl IntoIterator<Item = &'a FnOrigins>,
    span: &dyn Fn(u32, u32) -> Span,
) -> Vec<(u32, Diagnostic)> {
    let origins: Vec<_> = (origins.into_iter())
        .filter(|f| !f.unwritten.is_empty())
        .collect();
    if origins.is_empty() {
        return Vec::new();
    }
    // One pass over the program finds the rows of all of them, by name, so
    // that no signature of the library is decoded.
    let mut rows: FxMap<_, _> = (origins.iter())
        .map(|f| (f.name.as_str(), (None, None)))
        .collect();
    for (i, name) in p.bodies.names().enumerate() {
        if let Some((row, _)) = rows.get_mut(name) {
            row.get_or_insert_with(|| &p.bodies[i].1);
        }
    }
    for (name, (_, body)) in &p.erased_fns {
        if let (Some((row, _)), Some(body)) = (rows.get_mut(name.as_str()), body) {
            row.get_or_insert(body);
        }
    }
    for (i, name) in p.fns.names().enumerate() {
        if let Some((_, row)) = rows.get_mut(name.as_str()) {
            row.get_or_insert(i);
        }
    }
    let mut out = Vec::new();
    for f in origins {
        let (body, signature) = rows[f.name.as_str()];
        let gives = signature.map(|i| &p.fns[i].1.gives);
        for u in &f.unwritten {
            let is = |x: &str| x == u.core;
            let used = body.is_some_and(|b| b.mentions(st, &is))
                || gives.is_some_and(|g| g.iter().any(|(_, t)| t.any_var(st, &is)));
            if used {
                continue;
            }
            let at = span(f.file, u.node.0);
            let name = &u.name;
            let d = match u.kind {
                UnwrittenKind::Need => Diagnostic::new(
                    UNUSED_NEED,
                    format!("the `needs` entry `{name}` is never used"),
                    at,
                    "unused entry",
                )
                .fix(
                    "begin its name with `_` if callers must still give it, or remove it",
                    at,
                    format!("_{name}"),
                ),
                UnwrittenKind::Param => Diagnostic::new(
                    proverb_types::codes::UNUSED_PARAMETER,
                    format!("the parameter `{name}` is never used"),
                    at,
                    "unused parameter",
                )
                .fix(
                    "begin its name with `_` if callers must still pass it, or remove it",
                    at,
                    format!("_{name}"),
                ),
                UnwrittenKind::Local => Diagnostic::new(
                    proverb_types::codes::UNUSED_LOCAL,
                    format!("`{name}` is never used"),
                    at,
                    "unused name",
                )
                .fix(
                    "begin the name with `_`, or remove it",
                    at,
                    format!("_{name}"),
                ),
            };
            out.push((f.file, d));
        }
    }
    out
}
