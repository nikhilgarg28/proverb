//! Compiler-checked type bounds (RFC 0178). Keep resolved identities,
//! including the subject slot. A class is checked structurally and has
//! no implementation head to search for or dictionary to pass.
use super::{BOUND_LIMIT, omission};
use crate::codes;
use crate::items::{Generic, Reader, Sigs, TraitApplication};
use crate::items::{last_args, last_segment, std_name};
use crate::ty::Types;
use crate::ty::{Kind, Store, Ty};
use proverb_resolve::FileId;
use proverb_syntax::Node;
use proverb_syntax::{Diagnostic, Kind as K, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum Marker {
    Copy,
    Discard,
    Logical,
    Phantom,
    Literal,
    Closed,
}

impl Marker {
    pub(crate) fn of(reader: &Reader<'_>, file: FileId, b: Node<'_>) -> Option<Self> {
        let path = b.child(K::PathType)?;
        if b.child(K::Question).is_some()
            || b.child(K::Bang).is_some()
            || last_args(path).is_some()
            || path.child(K::ValueArgs).is_some()
        {
            return None;
        }
        let def = reader.def(file, last_segment(path)?.index());
        Some(match std_name(def)?.0 {
            "Copy" => Self::Copy,
            "Discard" => Self::Discard,
            "Logical" => Self::Logical,
            "Phantom" => Self::Phantom,
            "Literal" => Self::Literal,
            "Closed" => Self::Closed,
            _ => return None,
        })
    }

    pub(crate) fn apply(self, g: &mut Generic) {
        match self {
            Self::Copy => {
                g.copy = true;
                g.maybe_linear = false;
            }
            Self::Discard => g.maybe_linear = false,
            Self::Logical => g.logical = true,
            Self::Literal => {
                g.literal = true;
                g.maybe_linear = false;
            }
            Self::Phantom => g.phantom = true,
            Self::Closed => g.closed = true,
        }
    }

    pub(crate) fn given(self, g: &Generic) -> bool {
        match self {
            Self::Copy => g.copy,
            Self::Discard => !g.maybe_linear,
            Self::Logical => g.logical,
            Self::Literal => g.literal,
            Self::Phantom => g.phantom || g.logical,
            Self::Closed => g.closed,
        }
    }

    pub(super) const OTHER: [Marker; 4] =
        [Self::Logical, Self::Phantom, Self::Literal, Self::Closed];

    // Reduce non-ownership classes to the parameters which must meet
    // them. Use the fields of a Literal instantiation, never its unused
    // arguments. An unsupported reduction cannot establish emptiness.
    pub(super) fn parameters(
        self,
        sigs: &Sigs,
        store: &mut Types<'_>,
        ty: Ty,
    ) -> Result<Option<Vec<usize>>, &'static str> {
        let mut todo = vec![ty];
        let mut ns = Vec::new();
        let mut remaining = BOUND_LIMIT;
        while let Some(t) = todo.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or("class requirement is too large to check")?;
            let holds = match store.kind(t) {
                Kind::Param(n) => {
                    ns.push(n as usize);
                    true
                }
                Kind::Error | Kind::Unknown | Kind::Var(_) => {
                    return Err("unresolved class requirement");
                }
                Kind::LocalTerm(_) | Kind::ScopeKey(_) | Kind::LocalIndex(..) => false,
                _ if self == Self::Closed => {
                    todo.extend(omission::parts(store, t));
                    true
                }
                Kind::Tuple(l) => {
                    todo.extend_from_slice(store.list(l));
                    true
                }
                Kind::Array(elem, _) if self != Self::Logical => {
                    todo.push(elem);
                    true
                }
                Kind::Slice(elem) if self == Self::Literal => {
                    todo.push(elem);
                    true
                }
                Kind::Adt(id, l) => {
                    let a = sigs.adts.get(&id).ok_or("missing type declaration")?;
                    match self {
                        Self::Logical => a.logical,
                        Self::Phantom => a.logical || a.phantom,
                        Self::Literal if a.literal => {
                            let args = store.list(l).to_vec();
                            for field in
                                a.fields.iter().map(|f| f.ty).chain(
                                    a.variants.iter().flat_map(|v| v.payload.iter().copied()),
                                )
                            {
                                todo.push(store.subst(field, &args));
                            }
                            true
                        }
                        _ => false,
                    }
                }
                Kind::Associated(id, ..) if Some(id) == sigs.model_trait => self != Self::Literal,
                Kind::Never => self == Self::Phantom,
                Kind::Bool if self == Self::Logical => true,
                Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Str => {
                    self == Self::Literal
                }
                k => k.logical() && self != Self::Literal,
            };
            if !holds {
                return Ok(None);
            }
        }
        Ok(Some(ns))
    }

    pub(crate) fn holds(
        self,
        reader: &Reader<'_>,
        sigs: &Sigs,
        store: &mut Types<'_>,
        scope: (FileId, &[Generic], &[TraitApplication]),
        t: Ty,
    ) -> bool {
        if let Kind::Param(n) = store.kind(t) {
            return scope.1.get(n as usize).is_some_and(|p| self.given(p));
        }
        if matches!(self, Self::Copy | Self::Discard) {
            return matches!(
                crate::queries::associated_value_classes(
                    reader,
                    sigs,
                    store,
                    scope,
                    t,
                    self == Self::Copy,
                    self == Self::Discard
                ),
                Ok(None)
            );
        }
        matches!(self.parameters(sigs,store,t),Ok(Some(ns)) if ns.iter().all(|&n|
           scope.1.get(n).is_some_and(|p| self.given(p))))
    }
}

/// Receiver prerequisites are checked at implementations. A query
/// parameter's requirements must additionally hold at every written use.
pub(super) fn check_arguments(
    reader: &Reader<'_>,
    sigs: &Sigs,
    scope: (FileId, &[Generic], &[TraitApplication]),
    at: Span,
    out: &mut Vec<(FileId, Diagnostic)>,
) {
    for b in scope.2 {
        if b.arguments.is_empty() {
            continue;
        }
        let Some(tr) = sigs.traits.get(&b.interface) else {
            continue;
        };
        for &(slot, c) in &tr.classes {
            if slot == 0 {
                continue;
            }
            let Some(&t) = b.arguments.get(slot - 1) else {
                continue;
            };
            let mut store = Types::new(&sigs.interner);
            if !c.holds(reader, sigs, &mut store, scope, t) {
                let ty = crate::show_in(reader, &store, scope.1, t);
                let name = &reader.item(b.interface).name;
                out.push((
                    scope.0,
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("the bound on `{name}` requires `{ty}: {c:?}`"),
                        at,
                        "this type argument lacks the required bound",
                    )
                    .help(format!("supply `{ty}: {c:?}` where this bound is used")),
                ));
            }
        }
    }
}
