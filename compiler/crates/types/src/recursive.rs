//! Where a logical struct or enum may mention itself or a type of its group
//! (RFC 0031, `types.logical.recursive`, `.nested`, `.uniform`; RFC 0127,
//! `types.group.params`, `types.group.logical`): as the whole type of a field
//! or a tuple component, or as an argument of a logical struct or enum at a
//! parameter that declaration uses the same way, always applied to the
//! parameters of the declaration it stands in. A *group* is the declarations
//! that contain each other. Checked once per package over the declarations,
//! before the logic sees a type it could not admit.

use crate::codes;
use crate::items::{AdtSig, Sigs};
use crate::ty::{Interner, Kind, Std, Ty};
use proverb_resolve::{FileId, ItemId};
use proverb_syntax::{Diagnostic, Span};
use proverb_work::graph::components;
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

/// The type of a field, or of a part of a variant's payload.
struct Part<'a> {
    ty: Ty,
    /// The field's name, or the variant's, and where it is declared.
    name: &'a str,
    span: Span,
}

/// The types that a value of a declaration holds.
fn parts(a: &AdtSig) -> Vec<Part<'_>> {
    let fields = a.fields.iter().filter(|f| !f.proof).map(|f| Part {
        ty: f.ty,
        name: &f.name,
        span: f.span,
    });
    let payloads = a.variants.iter().flat_map(|v| {
        v.payload.iter().map(move |t| Part {
            ty: *t,
            name: &v.name,
            span: v.span,
        })
    });
    fields.chain(payloads).collect()
}

/// The group of each declaration still to go through, by a number that its
/// members share (`types.group`). Those of a group name each other, so all of
/// them are still to go through; another leads to none of these.
fn groups(sigs: &Sigs) -> HashMap<ItemId, usize> {
    let ids = sigs.pending_adts();
    let index: HashMap<ItemId, usize> = ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
    let edges: Vec<Vec<usize>> = ids
        .iter()
        .map(|id| {
            let mut uses = vec![];
            for part in parts(&sigs.adts[id]) {
                walk(&sigs.interner, sigs, part.ty, Place::Whole, &mut |t, _| {
                    if let Kind::Adt(c, _) = sigs.interner.global_kind(t) {
                        uses.extend(index.get(&c));
                    }
                });
            }
            uses
        })
        .collect();
    let mut out = HashMap::new();
    let mut next = 0;
    components(&edges, |group| {
        out.extend(group.iter().map(|&i| (ids[i], next)));
        next += 1;
    });
    out
}

/// Whether two declarations take the same parameters, whatever their names
/// (`types.group.params`).
fn same_params(a: &AdtSig, b: &AdtSig) -> bool {
    let kinds = |a: &AdtSig| a.generics.iter().map(|g| g.kind).collect::<Vec<_>>();
    kinds(a) == kinds(b)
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
        // what a pointer points at is not part of its value
        Kind::Std(Std::Ptr, _) => {}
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
    let mut parts: HashMap<ItemId, Vec<Part<'_>>> = HashMap::new();
    let mut todo = pending.clone();
    while let Some(id) = todo.pop() {
        if parts.contains_key(&id) {
            continue;
        }
        let own = self::parts(&sigs.adts[&id]);
        for part in &own {
            walk(store, sigs, part.ty, Place::Whole, &mut |t, _| {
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
            for part in &parts[id] {
                walk(store, sigs, part.ty, Place::Whole, &mut |t, place| {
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

    let groups = groups(sigs);
    let mut out = Vec::new();
    for id in &pending {
        let a = &sigs.adts[id];
        let mut wrong = None;
        for part in &parts[id] {
            walk(store, sigs, part.ty, Place::Whole, &mut |t, place| {
                let Kind::Adt(c, l) = store.global_kind(t) else {
                    return;
                };
                if wrong.is_some() || groups.get(&c) != Some(&groups[id]) {
                    return;
                }
                let (me, other) = (&a.name, &sigs.adts[&c]);
                let (it, itself) = (&other.name, c == *id);
                if !other.logical {
                    let message =
                        format!("`{me}` holds the value of `{it}`, which contains `{me}`");
                    wrong = Some((message, part.span));
                    return;
                }
                let message = match place {
                    Place::Whole => None,
                    Place::Argument(d, j) => (!usable[&d][j]).then(|| {
                        let d = &sigs.adts[&d].name;
                        match itself {
                            true => format!("`{me}` cannot appear as an argument of `{d}`"),
                            false => format!(
                                "`{it}`, which contains `{me}`, cannot appear as an argument of `{d}`"
                            ),
                        }
                    }),
                    Place::Function if itself => {
                        Some(format!("`{me}` cannot appear inside a function type"))
                    }
                    Place::Function => Some(format!(
                        "`{}` holds a function of `{it}`, which contains `{me}`",
                        part.name
                    )),
                    Place::Elsewhere if itself => Some(format!("`{me}` cannot appear here")),
                    Place::Elsewhere => Some(format!(
                        "`{it}`, which contains `{me}`, cannot appear here"
                    )),
                };
                let message = message.or_else(|| {
                    if !same_params(a, other) {
                        return Some(format!(
                            "`{me}` and `{it}` contain each other and have different parameters"
                        ));
                    }
                    let args = store.global_list(l);
                    let own = args.len() == a.generics.len()
                        && args.iter().enumerate().all(
                            |(i, &t)| matches!(store.global_kind(t), Kind::Param(p) if p == i as u32),
                        );
                    (!own).then(|| match itself {
                        true => format!("`{me}` must be applied to its own parameters"),
                        false => format!("`{it}` must be applied to the parameters of `{me}`"),
                    })
                });
                wrong = message.map(|m| (m, part.span));
            });
        }
        if let Some((message, span)) = wrong {
            out.push((
                a.file,
                Diagnostic::new(
                    codes::RECURSIVE_LOGICAL,
                    message,
                    span,
                    "this field leads back to the declaration",
                )
                .note("a logical type that contains itself anywhere else could describe a value that does not exist, and the logic could prove anything from it")
                .help("put the recursive part in a field of its own, applied to the declaration's own parameters"),
            ));
        }
    }
    out
}
