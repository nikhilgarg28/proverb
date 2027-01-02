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
    /// the name, or the type of an entry by type
    pub token: u32,
    /// the local that the entry names
    pub declaration: Option<u32>,
    pub mode: Mode,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEntry(u32),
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
            // An entry whose name is no local's is a type.
            let local = entry
                .captured_name()
                .and_then(|name| Some((name, lookup(name.text(source))?)));
            let Some((name, (declaration, writable))) = local else {
                let ty = entry.children().find(|n| n.kind().is_type_node());
                let ty = ty.ok_or(Error::InvalidEntry(entry.index()))?;
                let mode = match (entry.child(Kind::Amp), entry.child(Kind::Mut)) {
                    (None, None) => Mode::Owned,
                    (Some(_), None) => Mode::Shared,
                    (Some(_), Some(_)) => Mode::Exclusive,
                    (None, Some(_)) => return Err(Error::InvalidEntry(entry.index())),
                };
                entries.push(Capture {
                    token: ty.index(),
                    declaration: None,
                    mode,
                });
                continue;
            };
            let token = name.index();
            if !seen.insert(declaration) {
                return Err(Error::Duplicate(token));
            }
            if is_parameter(name.text(source)) {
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
                declaration: Some(declaration),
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
        let entries = captures("[mut x, &mut self, &y, z, &T, &mut a::B] || x").unwrap();
        assert_eq!(
            entries
                .iter()
                .map(|e| (e.declaration, e.mode))
                .collect::<Vec<_>>(),
            [
                (Some(1), Mode::MutableOwned),
                (Some(2), Mode::Exclusive),
                (Some(3), Mode::Shared),
                (Some(4), Mode::Owned),
                (None, Mode::Shared),
                (None, Mode::Exclusive)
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
            captures("[x, mut T] || x"),
            Err(Error::InvalidEntry(_))
        ));
    }
}
