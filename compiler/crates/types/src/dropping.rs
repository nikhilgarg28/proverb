//! What may become of a value nobody uses (`values.drop.discard`): whether
//! any code may let it go, only code that has what its `drop` borrows, or
//! none.

use crate::items::Sigs;
use crate::ty::{Kind, List, Std, Store, Ty};

/// How values of a type end, the most permissive first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Ending {
    /// `Discard`: any code may let one go.
    Free,
    /// Its `drop` borrows or gives something, so letting one go is a call
    /// that needs it in scope (`values.drop.call`).
    Called,
    /// Linear: each is used exactly once.
    Linear,
}

/// The most that is followed under one type, which only a type in error
/// passes.
const DEPTH: usize = 64;

/// How values of `t` end. `None`: not known here. A type parameter counts
/// as `Discard`, since one marked `?Discard` does not count
/// (`types.class.discard.param`).
pub(crate) fn ending(store: &mut impl Store, sigs: &Sigs, t: Ty) -> Option<Ending> {
    walk(store, sigs, t, DEPTH)
}

fn walk<S: Store>(store: &mut S, sigs: &Sigs, t: Ty, depth: usize) -> Option<Ending> {
    let depth = depth.checked_sub(1)?;
    match store.kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Str | Kind::Never => {
            Some(Ending::Free)
        }
        Kind::Std(Std::Ptr, _) | Kind::FnPtr(..) => Some(Ending::Free),
        // logical values are copied and dropped freely
        k if k.logical() => Some(Ending::Free),
        Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof | Kind::Arrow(..) => {
            Some(Ending::Free)
        }
        Kind::Tuple(l) => worst(store, sigs, types(store, l), depth),
        Kind::Array(e, _) | Kind::Slice(e) => walk(store, sigs, e, depth),
        Kind::Adt(id, l) => {
            let adt = sigs.adts.get(&id)?;
            if adt.not_discard {
                return Some(Ending::Linear);
            }
            let args = types(store, l);
            if let Some(imp) = sigs.drop_impl(id) {
                // it applies to an instance whose parts can be dropped
                let bounded: Vec<Ty> = (imp.bounds.iter())
                    .filter(|b| Some(b.interface) == sigs.drop_trait)
                    .map(|b| store.subst(b.receiver, &args))
                    .collect();
                if worst(store, sigs, bounded, depth)? == Ending::Linear {
                    return Some(Ending::Linear);
                }
                let free = ["Needs", "NeedsMut", "Gives"].into_iter().all(|name| {
                    imp.associated_value(name).is_none_or(|value| {
                        let value = store.subst(value, &args);
                        partless(store, sigs, value, depth)
                    })
                });
                return Some(if free { Ending::Free } else { Ending::Called });
            }
            // a `?Discard` parameter counts as what it is given
            // (`types.class.discard.param`)
            let open: Vec<Ty> = (args.into_iter().zip(&adt.generics))
                .filter(|(_, g)| g.maybe_linear)
                .map(|(t, _)| t)
                .collect();
            // no `drop` is supplied for it, so one with a part that needs
            // something to end is taken apart (`values.drop.discard`)
            worst(store, sigs, open, depth).map(|end| match end {
                Ending::Free => Ending::Free,
                Ending::Called | Ending::Linear => Ending::Linear,
            })
        }
        Kind::Param(_) => Some(Ending::Free),
        _ => None,
    }
}

/// The types of the parts that a value of `t` has: the components of a tuple,
/// the elements of an array, the fields of a struct and the payloads of an
/// enum.
pub(crate) fn parts(store: &mut impl Store, sigs: &Sigs, t: Ty) -> Vec<Ty> {
    match store.kind(t) {
        Kind::Tuple(l) => types(store, l),
        Kind::Array(e, _) | Kind::Slice(e) => vec![e],
        Kind::Adt(id, l) => {
            let Some(adt) = sigs.adts.get(&id) else {
                return vec![];
            };
            let args = types(store, l);
            let fields = (adt.fields.iter()).filter(|f| !f.proof).map(|f| f.ty);
            let payloads = adt.variants.iter().flat_map(|v| v.payload.iter().copied());
            (fields.chain(payloads))
                .map(|part| store.subst(part, &args))
                .collect()
        }
        _ => vec![],
    }
}

fn types(store: &impl Store, l: List) -> Vec<Ty> {
    (0..store.len(l)).map(|i| store.at(l, i)).collect()
}

/// How a value ends that has a part of each of these types.
fn worst<S: Store>(store: &mut S, sigs: &Sigs, parts: Vec<Ty>, depth: usize) -> Option<Ending> {
    let mut all = Some(Ending::Free);
    for t in parts {
        match walk(store, sigs, t, depth) {
            Some(Ending::Linear) => return Some(Ending::Linear),
            found => all = all.zip(found).map(|(x, y)| x.max(y)),
        }
    }
    all
}

/// Whether a list of permissions has no parts (`perm.tuple.parts`), so that
/// nothing has to be in scope for it. What a type that is let go freely has
/// no `drop` of its own for is such a list.
fn partless<S: Store>(store: &mut S, sigs: &Sigs, t: Ty, depth: usize) -> bool {
    let Some(depth) = depth.checked_sub(1) else {
        return false;
    };
    let kind = store.kind(t);
    match kind {
        Kind::Tuple(l) => (types(store, l).into_iter()).all(|t| partless(store, sigs, t, depth)),
        Kind::Adt(_, l) if sigs.merged(kind) => {
            (types(store, l).into_iter()).all(|t| partless(store, sigs, t, depth))
        }
        Kind::Associated(id, _, l, _) if Some(id) == sigs.drop_trait => {
            // what a parameter needs depends on the type it is given
            types(store, l).first().is_some_and(|&t| {
                !matches!(store.kind(t), Kind::Param(_) | Kind::Associated(..))
                    && walk(store, sigs, t, depth) == Some(Ending::Free)
            })
        }
        _ => false,
    }
}
