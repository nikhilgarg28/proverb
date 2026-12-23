//! RFC 0091 front end. The caller supplies runtime bindings after excluding
//! erased uses. Resolve each entry against the *outer* environment before
//! installing the returned bindings inside the literal.

use proverb_syntax::{Kind, Node};
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Owned,
    MutableOwned,
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capture {
    pub token: u32,
    pub declaration: u32,
    pub mode: Mode,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEntry(u32),
    MissingBinding(u32),
    Duplicate(u32),
    ParameterConflict(u32),
    ImmutablePlace(u32),
    UnlistedRead(u32),
}

/// Resolve a single runtime literal in source order. The lookup returns
/// declaration identity and place writability. The reads are pairs of use
/// token and enclosing declaration, including nested capture initial uses.
/// Return the offending token for diagnostics.
pub fn resolve(
    closure: Node<'_>,
    source: &str,
    mut lookup: impl FnMut(&str) -> Option<(u32, bool)>,
    mut is_parameter: impl FnMut(&str) -> bool,
    reads: impl IntoIterator<Item = (u32, u32)>,
) -> Result<Vec<Capture>, Error> {
    if closure.kind() != Kind::ClosureExpr || closure.has_error() {
        return Err(Error::InvalidEntry(closure.index()));
    }
    let mut entries = Vec::new();
    let mut seen = HashSet::new();
    if let Some(list) = closure.child(Kind::CaptureList) {
        for entry in list.children().filter(|n| n.kind() == Kind::Capture) {
            let name = entry
                .children()
                .find(|n| matches!(n.kind(), Kind::Ident | Kind::SelfLower))
                .ok_or(Error::InvalidEntry(entry.index()))?;
            let token = name.index();
            let spelling = name.text(source);
            let (declaration, writable) = lookup(spelling).ok_or(Error::MissingBinding(token))?;
            if !seen.insert(declaration) {
                return Err(Error::Duplicate(token));
            }
            if is_parameter(spelling) {
                return Err(Error::ParameterConflict(token));
            }
            let mode = match (entry.child(Kind::Amp), entry.child(Kind::Mut)) {
                (None, None) => Mode::Owned,
                (None, Some(_)) => Mode::MutableOwned,
                (Some(_), None) => Mode::Shared,
                (Some(_), Some(_)) if writable => Mode::Exclusive,
                _ => return Err(Error::ImmutablePlace(token)),
            };
            entries.push(Capture {
                token,
                declaration,
                mode,
            });
        }
    }
    for (token, decl) in reads {
        if !seen.contains(&decl) {
            return Err(Error::UnlistedRead(token));
        }
    }
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_syntax::parse_direct_captures;

    fn captures(expr: &str) -> Result<Vec<Capture>, Error> {
        let src = format!("fn f() {{ {expr} }}");
        let parsed = parse_direct_captures(&src);
        assert!(parsed.diags.is_empty());
        let closure = parsed
            .tree
            .all()
            .find(|n| n.kind() == Kind::ClosureExpr)
            .unwrap();
        resolve(
            closure,
            &src,
            |name| match name {
                "x" => Some((1, false)),
                "self" => Some((2, true)),
                "y" => Some((3, true)),
                "z" => Some((4, false)),
                _ => None,
            },
            |name| {
                closure
                    .child(Kind::Params)
                    .unwrap()
                    .children()
                    .any(|param| param.kind() == Kind::ClosureParam && param.text(&src) == name)
            },
            [(42, 1)],
        )
    }

    #[test]
    fn direct_modes_and_exhaustive_bindings() {
        let entries = captures("[mut x, &mut self, &y, z] || x").unwrap();
        assert_eq!(
            entries
                .iter()
                .map(|e| (e.declaration, e.mode))
                .collect::<Vec<_>>(),
            [
                (1, Mode::MutableOwned),
                (2, Mode::Exclusive),
                (3, Mode::Shared),
                (4, Mode::Owned)
            ]
        );
        for expr in ["|| x", "[] || x", "[y] || x"] {
            assert_eq!(captures(expr), Err(Error::UnlistedRead(42)));
        }
        assert!(matches!(captures("[x, &x] || x"), Err(Error::Duplicate(_))));
        assert!(matches!(
            captures("[&mut x] || x"),
            Err(Error::ImmutablePlace(_))
        ));
        assert!(matches!(
            captures("[x, y] |y| x"),
            Err(Error::ParameterConflict(_))
        ));
        assert!(matches!(
            captures("[missing] || x"),
            Err(Error::MissingBinding(_))
        ));
    }
}
