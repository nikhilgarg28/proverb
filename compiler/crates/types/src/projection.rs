//! Projections whose implementation is known exactly.

use crate::items::{ImplId, Sigs, TraitApplication};
use crate::ty::{Kind, List, Store, Ty};

/// Each projection in `t` whose implementation is a single non-generic
/// implementation, or `own`, the one being checked, replaced by the value
/// that implementation gives it. The trait solver cannot represent every
/// projection (a logical associated type, a trait whose `Self` must have a
/// model); such a projection still has the value of an exactly known
/// implementation.
pub(crate) fn direct(sigs: &Sigs, store: &mut impl Store, own: Option<ImplId>, t: Ty) -> Ty {
    walk(sigs, store, own, t, 0)
}

fn walk(sigs: &Sigs, store: &mut impl Store, own: Option<ImplId>, t: Ty, depth: usize) -> Ty {
    if depth > 64 {
        return t;
    }
    fn each<S: Store>(
        sigs: &Sigs,
        store: &mut S,
        own: Option<ImplId>,
        l: List,
        depth: usize,
    ) -> List {
        let ts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
        let ts: Vec<Ty> = ts
            .into_iter()
            .map(|t| walk(sigs, store, own, t, depth + 1))
            .collect();
        store.mk_list(&ts)
    }
    match store.kind(t) {
        Kind::Associated(id, member, l) => {
            let l = each(sigs, store, own, l, depth);
            let parts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
            let Some((&receiver, arguments)) = parts.split_first() else {
                return store.mk(Kind::Associated(id, member, l));
            };
            let goal = TraitApplication {
                interface: id,
                receiver,
                arguments: arguments.to_vec(),
            };
            let name = sigs
                .traits
                .get(&id)
                .and_then(|tr| tr.associated.iter().find(|a| a.token == member))
                .map(|a| a.name.as_str());
            // only an implementation of the trait can meet the goal
            let impls = sigs.impls.unrecorded();
            let mut heads = sigs
                .impls_of_trait
                .get(&id)
                .into_iter()
                .flatten()
                .map(|&i| (i.0 as usize, &impls[i.0 as usize]))
                .filter(|(i, imp)| {
                    (imp.generics.is_empty() || own == Some(ImplId(*i as u32)))
                        && imp.application().as_ref() == Some(&goal)
                });
            let value = match (heads.next(), heads.next(), name) {
                (Some((_, imp)), None, Some(name)) => imp
                    .associated
                    .iter()
                    .find(|a| a.name == name)
                    .and_then(|a| a.value),
                _ => None,
            };
            let value = value.or_else(|| {
                if Some(id) != sigs.model_trait || !arguments.is_empty() {
                    return None;
                }
                if replaced_model(sigs, store.kind(receiver)) {
                    uniform_model(sigs, store, receiver, name?)
                } else {
                    structural_model(sigs, store, own, depth, member, receiver)
                }
            });
            match value {
                Some(v) => walk(sigs, store, own, v, depth + 1),
                None => store.mk(Kind::Associated(id, member, l)),
            }
        }
        Kind::Tuple(l) => {
            let l = each(sigs, store, own, l, depth);
            store.mk(Kind::Tuple(l))
        }
        Kind::Adt(id, l) => {
            let l = each(sigs, store, own, l, depth);
            store.mk(Kind::Adt(id, l))
        }
        Kind::Std(s, l) => {
            let l = each(sigs, store, own, l, depth);
            store.mk(Kind::Std(s, l))
        }
        Kind::Array(e, n) => {
            let e = walk(sigs, store, own, e, depth + 1);
            store.mk(Kind::Array(e, n))
        }
        Kind::Slice(e) => {
            let e = walk(sigs, store, own, e, depth + 1);
            store.mk(Kind::Slice(e))
        }
        Kind::Arrow(a, b) => {
            let a = walk(sigs, store, own, a, depth + 1);
            let b = walk(sigs, store, own, b, depth + 1);
            store.mk(Kind::Arrow(a, b))
        }
        Kind::FnPtr(l, r, ext) => {
            let l = each(sigs, store, own, l, depth);
            let r = walk(sigs, store, own, r, depth + 1);
            store.mk(Kind::FnPtr(l, r, ext))
        }
        Kind::Lent(e, m) => {
            let e = walk(sigs, store, own, e, depth + 1);
            store.mk(Kind::Lent(e, m))
        }
        _ => t,
    }
}

/// The structural model of a type that no `Model` implementation replaces
/// (`types.logical.model.structural`): `Nat` for an unsigned integer and a
/// `char`, `Int` for a signed integer, the type itself for `bool` and a
/// logical type, part by part for a tuple, and std's `List` of the
/// elements' models for an array or a slice. `None` where it is not known
/// here: a parameter, a projection, and a runtime struct or enum, whose
/// model stays the projection `<S<A..> as Model>::M` over its runtime
/// arguments (RFC 0044 T6): its fields are read at their models.
fn structural_model(
    sigs: &Sigs,
    store: &mut impl Store,
    own: Option<ImplId>,
    depth: usize,
    member: u32,
    t: Ty,
) -> Option<Ty> {
    let models = |store: &mut _, l: List| -> Option<List> {
        let ts: Vec<Ty> = (0..Store::len(store, l))
            .map(|i| Store::at(store, l, i))
            .collect();
        let ts = ts
            .into_iter()
            .map(|t| model_of(sigs, store, own, depth, member, t))
            .collect::<Option<Vec<_>>>()?;
        Some(Store::mk_list(store, &ts))
    };
    match store.kind(t) {
        Kind::Int(i) if i.signed() => Some(store.mk(Kind::LogicInt)),
        Kind::Int(_) | Kind::Char => Some(store.mk(Kind::Nat)),
        Kind::Bool => Some(t),
        Kind::Tuple(l) => {
            let l = models(store, l)?;
            Some(store.mk(Kind::Tuple(l)))
        }
        Kind::Array(e, _) | Kind::Slice(e) => {
            let list = sigs.list_adt?;
            let e = model_of(sigs, store, own, depth, member, e)?;
            let l = Store::mk_list(store, &[e]);
            Some(store.mk(Kind::Adt(list, l)))
        }
        Kind::Adt(id, _) if sigs.adts.get(&id).is_some_and(|a| a.logical) => Some(t),
        k if k.logical() => Some(t),
        _ => None,
    }
}

/// An unconstrained Model implementation covering every instantiation
/// of one declaration, including its logical indices. For instance,
/// Ref<k, T> has T's model for every k. Require the implementation's
/// parameters once each in declaration order. A specialized head or
/// any extra obligation needs ordinary trait selection.
fn uniform_model(sigs: &Sigs, store: &mut impl Store, receiver: Ty, name: &str) -> Option<Ty> {
    let Kind::Adt(id, args) = store.kind(receiver) else {
        return None;
    };
    let mut candidates = sigs
        .impls_of_trait
        .get(&sigs.model_trait?)?
        .iter()
        .map(|i| &sigs.impls[i.0 as usize])
        .filter_map(|imp| match store.kind(imp.self_ty) {
            Kind::Adt(head, formal) if head == id => Some((imp, formal)),
            _ => None,
        });
    let (imp, formal) = candidates.next()?;
    if candidates.next().is_some()
        || imp.generics.is_empty()
        || imp.generics.len() != store.len(args)
        || store.len(formal) != store.len(args)
        || !imp.bounds.is_empty()
        || !imp.equalities.is_empty()
        || imp.generics.iter().enumerate().any(|(i, g)| {
            store.kind(store.at(formal, i)) != Kind::Param(i as u32)
                || g.copy
                || g.logical
                || g.closed
                || (g.kind == crate::items::GenericKind::Type && !g.maybe_linear)
        })
    {
        return None;
    }
    let ty = imp.associated.iter().find(|a| a.name == name)?.value?;
    let actual = (0..store.len(args))
        .map(|i| store.at(args, i))
        .collect::<Vec<_>>();
    Some(store.subst(ty, &actual))
}

/// A part's model: its written `Model` implementation's `M`, else its
/// structural model, else the projection itself.
fn model_of(
    sigs: &Sigs,
    store: &mut impl Store,
    own: Option<ImplId>,
    depth: usize,
    member: u32,
    t: Ty,
) -> Option<Ty> {
    let model = sigs.model_trait?;
    let args = store.mk_list(&[t]);
    let projection = store.mk(Kind::Associated(model, member, args));
    if replaced_model(sigs, store.kind(t)) {
        return Some(walk(sigs, store, own, projection, depth + 1));
    }
    // a part whose model is not known here, as a parameter's, is its
    // projection: `Option<T>`'s model is `Option<<T as Model>::M>`
    Some(structural_model(sigs, store, own, depth, member, t).unwrap_or(projection))
}

/// Whether some implementation of `Model` is written for the type's head:
/// the same struct or enum, or the same built-in type. Its structural
/// model then does not apply.
pub(super) fn replaced_model(sigs: &Sigs, kind: Kind) -> bool {
    let Some(model) = sigs.model_trait else {
        return false;
    };
    let Some(mine) = model_head(kind) else {
        return false;
    };
    // among `Model`'s implementations alone (RFC 0056)
    sigs.impls_of_trait
        .get(&model)
        .map_or(&[][..], Vec::as_slice)
        .iter()
        .filter_map(|&i| sigs.impls.get(i.0 as usize))
        .any(|imp| {
            imp.application().is_some_and(|a| {
                a.interface == model
                    && model_head(crate::ty::Store::kind(&sigs.interner, a.receiver)) == Some(mine)
            })
        })
}

/// What a `Model` implementation is written for, as far as it decides
/// whether a type keeps its structural model: a struct or enum, or a
/// built-in type with a model of its own.
fn model_head(k: Kind) -> Option<Result<proverb_resolve::ItemId, Kind>> {
    match k {
        Kind::Adt(id, _) => Some(Ok(id)),
        Kind::Int(_) | Kind::Char | Kind::Bool | Kind::Nat | Kind::LogicInt | Kind::Prop => {
            Some(Err(k))
        }
        _ => None,
    }
}
