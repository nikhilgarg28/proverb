//! Projections whose implementation is known exactly.

use crate::items::{ImplId, ImplSig, Sigs};
use crate::ty::{Kind, List, Std, Store, Ty};

/// Whether an equality written on projection `written` fixes the type `t`:
/// when `t` is that projection, or the same member at index arguments the
/// equality does not write. `S: Scope<Inside = u32>` fixes `S::Inside` at
/// every key (`gen.assoc`).
pub(crate) fn equality_fixes(store: &impl Store, written: Ty, t: Ty) -> bool {
    if written == t {
        return true;
    }
    match (store.kind(written), store.kind(t)) {
        (Kind::Associated(i, m, x, none), Kind::Associated(j, n, y, _)) => {
            i == j
                && m == n
                && store.len(none) == 0
                && store.len(x) == store.len(y)
                && (0..store.len(x)).all(|k| store.at(x, k) == store.at(y, k))
        }
        _ => false,
    }
}

/// Resolve only by the complete head. The implementation being checked
/// may be generic in its own parameter space. A sibling implementing a
/// supertrait with the same head can use the same parameter positions.
/// Never infer a substitution from the names of generic parameters.
fn exact<'a>(
    sigs: &'a Sigs,
    own: Option<ImplId>,
    id: proverb_resolve::ItemId,
    receiver: Ty,
    arguments: &[Ty],
) -> Option<&'a ImplSig> {
    let impls = sigs.impls.unrecorded();
    let candidates = sigs.impls_of_trait.get(&id)?;
    // a type of one body alone is no implementation's receiver
    let kind = sigs.interner.shared_kind(receiver)?;
    let mut matches = candidates.matching(kind).filter_map(|i| {
        let imp = &impls[i.0 as usize];
        let same_head = || {
            let Some(owner) = own.map(|id| &impls[id.0 as usize]) else {
                return false;
            };
            // Only direct supertraits, with the same arguments and no
            // additional obligations, are eligible for identity substitution.
            owner.self_ty == receiver
                && owner.interface_args == imp.interface_args
                && owner.generics.len() == imp.generics.len()
                && imp.bounds.is_empty()
                && imp.equalities.is_empty()
                && imp.generics.iter().zip(&owner.generics).all(|(p, q)| {
                    matches!(p.kind, crate::items::GenericKind::Type | crate::items::GenericKind::Const) && q.kind == p.kind
                        && p.maybe_linear == q.maybe_linear && p.maybe_local == q.maybe_local && p.copy == q.copy
                        && p.logical == q.logical && !p.closed && p.bound_nodes.len() == usize::from(p.maybe_linear) + usize::from(p.maybe_local)
                })
                && owner.application().and_then(|a| sigs.traits.get(&a.interface))
                    .is_some_and(|tr| tr.bounds.iter().any(|b| {
                        b.interface == id
                            && matches!(sigs.interner.global_kind(b.receiver), Kind::Param(0))
                            && b.arguments.len() == arguments.len()
                            && b.arguments.iter().enumerate().all(|(k, &arg)|
                                matches!(sigs.interner.global_kind(arg), Kind::Param(i) if i as usize == k + 1))
                    }))
        };
        (imp.self_ty == receiver
            && imp.interface_args.as_deref() == Some(arguments)
            && (imp.generics.is_empty() || own == Some(i) || same_head() || (arguments.is_empty() && own.is_some_and(|current| exact_supertrait(sigs, &impls[current.0 as usize], id, imp)))))
        .then_some(imp)
    });
    let found = matches.next()?;
    matches.next().is_none().then_some(found)
}

/// A required supertrait on Self supplies the evidence for this projection.
/// Only reuse the value directly if the receiver and its binders coincide.
fn exact_supertrait(
    sigs: &Sigs,
    current: &ImplSig,
    id: proverb_resolve::ItemId,
    candidate: &ImplSig,
) -> bool {
    let Some((proverb_resolve::Def::Item(owner), _)) = &current.interface else {
        return false;
    };
    let binder = |p: &crate::items::Generic| (p.kind, p.opaque_index);
    candidate.self_ty == current.self_ty
        && candidate.interface_indices.is_empty()
        && candidate
            .generics
            .iter()
            .map(binder)
            .eq(current.generics.iter().map(binder))
        && sigs.traits.get(owner).is_some_and(|tr| {
            tr.bounds.iter().any(|b| {
                b.interface == id
                    && b.arguments.is_empty()
                    && matches!(sigs.interner.kind(b.receiver), Kind::Param(0))
            })
        })
}

/// A concrete projection can be exported as its type. This lets
/// ownership and drop elaboration see the same classes as typing. Keep
/// dependent, abstract and nested projections for Core to resolve.
pub(crate) fn concrete(
    sigs: &Sigs,
    own: Option<ImplId>,
    id: proverb_resolve::ItemId,
    member: u32,
    parts: &[Ty],
) -> Option<Ty> {
    let (&receiver, arguments) = parts.split_first()?;
    let tr = sigs.traits.get(&id)?;
    let a = tr.associated.iter().find(|a| a.token == member)?;
    if a.indexed || Some(id) == sigs.model_trait || !tr.ordinary_parameters() {
        return None;
    }
    let imp = exact(sigs, own, id, receiver, arguments)?;
    let value = imp.associated_value(&a.name)?;
    // An exact logical output can itself name a parameter's associated
    // type. Export that projection in the implementing member's scope.
    (a.logical || !crate::founded::names_associated(&sigs.interner, value)).then_some(value)
}

/// The solver does not represent logical outputs. Once a call's
/// implementation has been selected, instantiate those outputs with the
/// same arguments. A forwarded output can use the nested evidence that
/// met this implementation's bounds. Never select a new implementation
/// here, or use an unrelated call's evidence. For contract entries also
/// follow ordinary associated types, since a permission may be forwarded
/// through several implementations before reaching the caller's bound.
pub(crate) fn call_output(
    sigs: &Sigs,
    store: &mut impl Store,
    t: Ty,
    evidence: &[crate::check::CallImpl],
    contract: bool,
) -> Ty {
    let Kind::Associated(id, member, parts, _) = store.kind(t) else {
        return t;
    };
    let Some(tr) = sigs.traits.get(&id) else {
        return t;
    };
    if Some(id) == sigs.model_trait || !tr.ordinary_parameters() {
        return t;
    }
    let Some(a) = tr
        .associated
        .iter()
        .find(|a| a.token == member && (contract || a.logical) && !a.indexed)
    else {
        return t;
    };
    for found in evidence {
        let crate::check::CallImpl::Impl {
            id: selected,
            args,
            nested,
        } = found
        else {
            continue;
        };
        let imp = &sigs.impls.unrecorded()[selected.0 as usize];
        let Some(head) = imp.application() else {
            continue;
        };
        if head.interface != id
            || args.len() != imp.generics.len()
            || head.arguments.len() + 1 != store.len(parts)
            || !std::iter::once(head.receiver)
                .chain(head.arguments)
                .enumerate()
                .all(|(i, u)| store.subst(u, args) == store.at(parts, i))
        {
            continue;
        }
        if let Some(value) = imp.associated_value(&a.name) {
            let value = store.subst(value, args);
            return call_output(sigs, store, value, nested, contract);
        }
    }
    t
}

/// Build the same projection as an explicit `ModelOf<T>`. Its caller
/// chooses the normalization context (body inference or a trait header).
pub(crate) fn model_projection(sigs: &Sigs, store: &mut impl Store, t: Ty) -> Option<Ty> {
    let model = sigs.model_trait?;
    let member = sigs.traits.get(&model)?.associated.first()?.token;
    let args = store.mk_list(&[t]);
    let none = store.mk_list(&[]);
    Some(store.mk(Kind::Associated(model, member, args, none)))
}

/// Reduce projections with a single non-generic implementation, a
/// declaration-wide model replacement, the current implementation
/// (`own`), or an exact supertrait of that implementation.
/// The trait solver cannot represent every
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
        Kind::Associated(id, member, l, indices) => {
            let l = each(sigs, store, own, l, depth);
            let indices = each(sigs, store, own, indices, depth);
            let parts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
            let at: Vec<Ty> = (0..store.len(indices))
                .map(|i| store.at(indices, i))
                .collect();
            let Some((&receiver, arguments)) = parts.split_first() else {
                return store.mk(Kind::Associated(id, member, l, indices));
            };
            let value = exact(sigs, own, id, receiver, arguments).and_then(|imp| {
                let a = sigs
                    .traits
                    .get(&id)?
                    .associated
                    .iter()
                    .find(|a| a.token == member)?;
                imp.associated_value_at(store, &a.name, &at)
            });
            let value = value.or_else(|| {
                if Some(id) != sigs.model_trait || !arguments.is_empty() {
                    return None;
                }
                if replaced_model(sigs, store, receiver) {
                    declared_model(sigs, store, id, member, receiver)
                } else {
                    structural_model(sigs, store, own, depth, member, receiver)
                }
            });
            match value {
                Some(v) => walk(sigs, store, own, v, depth + 1),
                None => store.mk(Kind::Associated(id, member, l, indices)),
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
            // a substitution can put a logical type under `Snap`, which is
            // then that type (`types.logical.snapshot`)
            if s == Std::Snap
                && store.len(l) == 1
                && let arg = store.at(l, 0)
                && let Some(t) = crate::snap_reduce(
                    store,
                    |id| sigs.adts.get(&id).is_some_and(|a| a.logical),
                    sigs.model_trait,
                    &[],
                    arg,
                )
            {
                return t;
            }
            store.mk(Kind::Std(s, l))
        }
        Kind::Array(e, n) => {
            let e = walk(sigs, store, own, e, depth + 1);
            let n = walk(sigs, store, own, n, depth + 1);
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
        Kind::Entry(e, g) => {
            let e = walk(sigs, store, own, e, depth + 1);
            store.mk(Kind::Entry(e, g))
        }
        _ => t,
    }
}

/// Model evidence is universal. A replacement defines its value, not
/// another bound for the solver to prove. Instantiate a declaration-wide
/// definition only when its head repeats the type's binders in order and
/// introduces no stronger prerequisites (types.logical.model.replace).
fn declared_model(
    sigs: &Sigs,
    store: &mut impl Store,
    model: proverb_resolve::ItemId,
    member: u32,
    receiver: Ty,
) -> Option<Ty> {
    let Kind::Adt(id, args) = store.kind(receiver) else {
        return None;
    };
    let adt = sigs.adts.get(&id)?;
    let mut candidates = sigs
        .impls_of_trait
        .get(&model)?
        .for_receiver(Kind::Adt(id, args))
        .filter_map(|i| sigs.impls.get(i.0 as usize))
        .filter(|imp| matches!(store.kind(imp.self_ty), Kind::Adt(head, _) if head == id));
    let imp = candidates.next()?;
    if candidates.next().is_some()
        || !imp.equalities.is_empty()
        || imp.interface_args.as_deref() != Some(&[])
        || !imp.interface_indices.is_empty()
        || imp.generics.len() != adt.generics.len()
        || imp.generics.len() != store.len(args)
    {
        return None;
    }
    // The type's own bounds, and what they require, hold of every type that
    // is written.
    if !imp.bounds.is_empty() {
        let mut known = adt.bounds.clone();
        crate::queries::close_bounds(sigs, store, &mut known, crate::queries::CLOSURE_LIMIT)
            .ok()?;
        if imp.bounds.iter().any(|b| !known.contains(b)) {
            return None;
        }
    }
    let Kind::Adt(_, head) = store.kind(imp.self_ty) else {
        return None;
    };
    if store.len(head) != store.len(args) {
        return None;
    }
    for (i, (formal, actual)) in imp.generics.iter().zip(&adt.generics).enumerate() {
        if store.kind(store.at(head, i)) != Kind::Param(i as u32)
            || formal.kind != actual.kind
            || formal.opaque_index != actual.opaque_index
            || (formal.opaque_index.is_none() && formal.kind == crate::items::GenericKind::Logical)
            || (formal.copy && !actual.copy)
            || (formal.logical && !actual.logical)
            || (!formal.maybe_linear && actual.maybe_linear)
            || (!formal.maybe_local && actual.maybe_local)
        {
            return None;
        }
    }
    let name = &sigs
        .traits
        .get(&model)?
        .associated
        .iter()
        .find(|a| a.token == member)?
        .name;
    let value = imp.associated_value(name)?;
    let args = (0..store.len(args))
        .map(|i| store.at(args, i))
        .collect::<Vec<_>>();
    Some(store.subst(value, &args))
}

/// The structural model of a type that no `Model` implementation replaces
/// (`types.logical.model.structural`): `Nat` for an unsigned integer and a
/// `char`, `Int` for a signed integer, the type itself for `bool`, a raw
/// pointer and a logical type, that of `T` for a `Static<T>`, part by part for a tuple, and std's `List` of the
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
        // Text has the model of its UTF-8 bytes (text.str). In particular
        // an array of Static<str> projects to List<List<Nat>>.
        Kind::Str => {
            let list = sigs.list_adt?;
            let byte = store.mk(Kind::Nat);
            let args = Store::mk_list(store, &[byte]);
            Some(store.mk(Kind::Adt(list, args)))
        }
        Kind::Array(e, _) | Kind::Slice(e) => {
            let list = sigs.list_adt?;
            let e = model_of(sigs, store, own, depth, member, e)?;
            let l = Store::mk_list(store, &[e]);
            Some(store.mk(Kind::Adt(list, l)))
        }
        Kind::Adt(id, _) if sigs.adts.get(&id).is_some_and(|a| a.logical) => Some(t),
        // A nominal structural model is already logical (RFC 0044 T6).
        // Do not collapse an arbitrary projection or a replacement model.
        Kind::Associated(_, m, ..)
            if m == member && structural_source(sigs, store, t).is_some() =>
        {
            Some(t)
        }
        k if k.logical() => Some(t),
        // a raw pointer is read as itself: its address and its location
        Kind::Std(Std::Ptr, _) => Some(t),
        // a handle's model is that of the value it leads to (`types.static`)
        Kind::Std(Std::Static, l) => {
            let target = Store::at(store, l, 0);
            model_of(sigs, store, own, depth, member, target)
        }
        _ => None,
    }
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
    let none = store.mk_list(&[]);
    let projection = store.mk(Kind::Associated(model, member, args, none));
    if replaced_model(sigs, store, t) {
        return Some(walk(sigs, store, own, projection, depth + 1));
    }
    // a part whose model is not known here, as a parameter's, is its
    // projection: `Option<T>`'s model is `Option<<T as Model>::M>`
    Some(structural_model(sigs, store, own, depth, member, t).unwrap_or(projection))
}

/// The runtime carrier of a nominal structural model (RFC 0044 T6).
/// Its parameters determine the model and can be recovered from it.
/// A user-supplied replacement is an ordinary, opaque projection.
pub(crate) fn structural_source(sigs: &Sigs, store: &impl Store, t: Ty) -> Option<Ty> {
    let Kind::Associated(tr, _, args, _) = store.kind(t) else {
        return None;
    };
    if Some(tr) != sigs.model_trait || store.len(args) != 1 {
        return None;
    }
    let carrier = store.at(args, 0);
    let Kind::Adt(id, _) = store.kind(carrier) else {
        return None;
    };
    (!sigs.adts.get(&id)?.logical && !replaced_model(sigs, store, carrier)).then_some(carrier)
}

/// Whether some implementation of `Model` is written for the type's head:
/// the same struct or enum, or the same built-in type. Its structural
/// model then does not apply.
pub(crate) fn replaced_model(sigs: &Sigs, store: &impl Store, t: Ty) -> bool {
    let Some(model) = sigs.model_trait else {
        return false;
    };
    let Some(mine) = model_head(store.kind(t)) else {
        return false;
    };
    // among `Model`'s implementations alone (RFC 0056)
    let candidates = sigs.impls_of_trait.get(&model).into_iter();
    candidates
        .flat_map(|all| all.for_receiver(store.kind(t)))
        .filter_map(|i| sigs.impls.get(i.0 as usize))
        .any(|imp| {
            imp.application().is_some_and(|a| {
                a.interface == model && model_head(store.kind(a.receiver)) == Some(mine)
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
