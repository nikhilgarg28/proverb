//! Where a logical struct or enum may mention itself (RFC 0031,
//! `types.logical.recursive`, `.nested`, `.uniform`, `.mutual`): as the
//! whole type of a field or a tuple component, or as an argument of a
//! logical struct or enum at a parameter that declaration uses the same
//! way, always applied to its own parameters, and never through another
//! declaration. Checked once per package over the declarations, before
//! the logic sees a type it could not admit.

use crate::codes;
use crate::items::Sigs;
use crate::ty::{Interner, Kind, Ty};
use proverb_resolve::{FileId, ItemId};
use proverb_syntax::{Diagnostic, Span};
use std::collections::HashMap;

/// A place a type sits in a field's type.
#[derive(Clone, Copy)]
enum Place {
    /// the whole type, or a tuple component of it
    Whole,
    /// an argument of a logical struct or enum, at that parameter
    Argument(ItemId, usize),
    /// inside a logical function type
    Function,
    /// anywhere else: a proof, a snapshot, a runtime type's argument, ..
    Elsewhere,
}

/// The types of a declaration's fields and payloads, with where each is
/// declared.
fn parts(sigs: &Sigs, id: ItemId) -> Vec<(Ty, Span)> {
    let a = &sigs.adts[&id];
    let fields = a.fields.iter().filter(|f| !f.proof).map(|f| (f.ty, f.span));
    let payloads = a
        .variants
        .iter()
        .flat_map(|v| v.payload.iter().map(move |t| (*t, v.span)));
    fields.chain(payloads).collect()
}

/// Every type in `t` with the place it sits in.
fn walk(store: &Interner, sigs: &Sigs, t: Ty, place: Place, f: &mut impl FnMut(Ty, Place)) {
    f(t, place);
    let inner = |p: Place| match p {
        Place::Whole | Place::Argument(..) => Place::Elsewhere,
        p => p,
    };
    match store.global_kind(t) {
        Kind::Tuple(l) => {
            for &c in store.global_list(l) {
                walk(store, sigs, c, place, f);
            }
        }
        Kind::Adt(c, l) if sigs.adts.get(&c).is_some_and(|a| a.logical) => {
            for (j, &arg) in store.global_list(l).iter().enumerate() {
                let at = match place {
                    Place::Whole | Place::Argument(..) => Place::Argument(c, j),
                    p => p,
                };
                walk(store, sigs, arg, at, f);
            }
        }
        Kind::Arrow(a, b) => {
            walk(store, sigs, a, Place::Function, f);
            walk(store, sigs, b, Place::Function, f);
        }
        Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => {
            for &arg in store.global_list(l) {
                walk(store, sigs, arg, inner(place), f);
            }
        }
        Kind::Array(e, _) | Kind::Slice(e) => walk(store, sigs, e, inner(place), f),
        _ => {}
    }
}

/// The P0239 errors of every logical struct and enum still to go through.
pub(crate) fn check(sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let store = &sigs.interner;
    let logical = |id: &ItemId| {
        let a = sigs.adts.get(id);
        a.is_some_and(|a| a.logical && a.kind != crate::items::AdtKind::Union)
    };
    let pending: Vec<ItemId> = sigs.pending_adts().into_iter().filter(logical).collect();
    // with those that they mention, in turn
    let mut parts: HashMap<ItemId, Vec<(Ty, Span)>> = HashMap::new();
    let mut todo = pending.clone();
    while let Some(id) = todo.pop() {
        if parts.contains_key(&id) {
            continue;
        }
        let own = self::parts(sigs, id);
        for &(t, _) in &own {
            walk(store, sigs, t, Place::Whole, &mut |t, _| {
                if let Kind::Adt(c, _) = store.global_kind(t)
                    && logical(&c)
                {
                    todo.push(c);
                }
            });
        }
        parts.insert(id, own);
    }
    let mut adts: Vec<ItemId> = parts.keys().copied().collect();
    adts.sort_unstable_by_key(|id| id.0);

    // which parameters each declaration uses only as a self-reference may
    // be used: the largest such assignment, so that `List<A>` inside
    // `List` keeps `A` usable
    let mut usable: HashMap<ItemId, Vec<bool>> = adts
        .iter()
        .map(|id| (*id, vec![true; sigs.adts[id].generics.len()]))
        .collect();
    loop {
        let mut changed = false;
        for id in &adts {
            let mut bad = Vec::new();
            for &(t, _) in &parts[id] {
                walk(store, sigs, t, Place::Whole, &mut |t, place| {
                    if let Kind::Param(i) = store.global_kind(t) {
                        let ok = match place {
                            Place::Whole => true,
                            Place::Argument(c, j) => {
                                usable.get(&c).is_some_and(|u| u.get(j) == Some(&true))
                            }
                            _ => false,
                        };
                        if !ok {
                            bad.push(i as usize);
                        }
                    }
                });
            }
            let own = usable.get_mut(id).expect("every logical declaration");
            for i in bad {
                if own.get(i) == Some(&true) {
                    own[i] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut out = Vec::new();
    // which logical declarations each mentions, for `.mutual`
    let mut mentions: HashMap<ItemId, Vec<(ItemId, Span)>> = HashMap::new();
    for id in &pending {
        let a = &sigs.adts[id];
        let mut reported = false;
        for &(t, span) in &parts[id] {
            walk(store, sigs, t, Place::Whole, &mut |t, place| {
                let Kind::Adt(c, l) = store.global_kind(t) else {
                    return;
                };
                if c != *id {
                    if sigs.adts.get(&c).is_some_and(|c| c.logical) {
                        mentions.entry(*id).or_default().push((c, span));
                    }
                    return;
                }
                if reported {
                    return;
                }
                let message = match place {
                    Place::Whole => None,
                    Place::Argument(c, j) => (!usable[&c][j]).then(|| {
                        format!(
                            "`{}` cannot appear as an argument of `{}`",
                            a.name, sigs.adts[&c].name
                        )
                    }),
                    Place::Function => {
                        Some(format!("`{}` cannot appear inside a function type", a.name))
                    }
                    Place::Elsewhere => Some(format!("`{}` cannot appear here", a.name)),
                };
                let message = message.or_else(|| {
                    let args = store.global_list(l);
                    let own = args.len() == a.generics.len()
                        && args
                            .iter()
                            .enumerate()
                            .all(|(i, &t)| matches!(store.global_kind(t), Kind::Param(p) if p == i as u32));
                    (!own).then(|| format!("`{}` must be applied to its own parameters", a.name))
                });
                if let Some(message) = message {
                    reported = true;
                    out.push((
                        a.file,
                        Diagnostic::new(
                            codes::RECURSIVE_LOGICAL,
                            message,
                            span,
                            "this field mentions the declaration",
                        )
                        .note("a logical type that contains itself anywhere else could describe a value that does not exist, and the logic could prove anything from it")
                        .help("put the recursive part in a field of its own, applied to the declaration's own parameters"),
                    ));
                }
            });
        }
    }

    // a cycle through other declarations (`types.logical.recursive.mutual`),
    // which name each other, so that all of them are pending
    for id in &pending {
        let a = &sigs.adts[id];
        let Some(first) = mentions.get(id) else {
            continue;
        };
        // the first declaration mentioned that leads back here
        for &(c, span) in first {
            let mut seen = vec![c];
            let mut todo = vec![c];
            let mut back = false;
            while let Some(n) = todo.pop() {
                for &(m, _) in mentions.get(&n).into_iter().flatten() {
                    if m == *id {
                        back = true;
                    } else if !seen.contains(&m) {
                        seen.push(m);
                        todo.push(m);
                    }
                }
            }
            if back {
                out.push((
                    a.file,
                    Diagnostic::new(
                        codes::RECURSIVE_LOGICAL,
                        format!("`{}` and `{}` mention each other", a.name, sigs.adts[&c].name),
                        span,
                        "this field leads back to the declaration",
                    )
                    .note("a logical type may contain itself only directly, never through another declaration")
                    .help("declare the types as one, with a variant for each"),
                ));
                break;
            }
        }
    }
    out
}
