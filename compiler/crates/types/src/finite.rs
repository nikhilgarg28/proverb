//! Every run-time struct and enum has a finite size (proposed
//! `types.decl.finite`): a value never holds a value of its own type
//! inline, only behind a pointer. Checked once per package over the
//! declarations, with no instantiation: a field's type reaches the structs
//! and enums it holds inline, through the arguments of a struct or enum
//! that holds its parameter inline, and through an associated type to
//! whatever any implementation defines it to hold inline.

use crate::codes;
use crate::items::{Reader, Sigs};
use crate::ty::{Kind, Store, Ty};
use proverb_resolve::{FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K};
use std::collections::HashMap;

/// A node of the graph of what holds what inline.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Adt(ItemId),
    /// an associated type of a trait, by the trait and the member's token
    Associated(ItemId, u32),
}

/// Which parameters each run-time struct and enum holds inline
/// (`types.decl.finite`), by position.
pub(crate) type HeldInline = HashMap<ItemId, Vec<bool>>;

/// The errors of `types.decl.finite`, and what each declaration holds
/// inline, which `gen.any.layout` reads.
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> (Vec<(FileId, Diagnostic)>, HeldInline) {
    let store = &sigs.interner;
    let mut adts: Vec<ItemId> = sigs
        .adts
        .iter()
        .filter(|(_, a)| !a.logical)
        .map(|(id, _)| *id)
        .collect();
    adts.sort_by_key(|id| id.0);
    // the run-time parts of each struct or enum
    let parts: HashMap<ItemId, Vec<Ty>> = adts
        .iter()
        .map(|id| {
            let a = &sigs.adts[id];
            let fields = a.fields.iter().filter(|f| !f.logical).map(|f| f.ty);
            let payloads = a.variants.iter().flat_map(|v| v.payload.iter().copied());
            let ts = fields
                .chain(payloads)
                .filter(|t| !store.kind(*t).logical())
                .collect();
            (*id, ts)
        })
        .collect();
    // which parameters each holds inline, to a fixed point
    let mut inline: HashMap<ItemId, Vec<bool>> = adts
        .iter()
        .map(|id| (*id, vec![false; sigs.adts[id].generics.len()]))
        .collect();
    loop {
        let mut changed = false;
        for id in &adts {
            let mut held = Vec::new();
            for &t in &parts[id] {
                reach(store, &inline, t, &mut |n| {
                    if let Reach::Param(i) = n {
                        held.push(i as usize)
                    }
                });
            }
            let own = inline.get_mut(id).expect("every run-time declaration");
            for i in held {
                if i < own.len() && !own[i] {
                    own[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    // the graph: a struct or enum to what its parts reach, an associated
    // type to what each definition of it reaches
    let mut nodes: Vec<Node> = adts.iter().map(|id| Node::Adt(*id)).collect();
    let mut index: HashMap<Node, usize> = nodes.iter().enumerate().map(|(i, n)| (*n, i)).collect();
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    let mut node_of = |n: Node, nodes: &mut Vec<Node>, edges: &mut Vec<Vec<usize>>| -> usize {
        *index.entry(n).or_insert_with(|| {
            nodes.push(n);
            edges.push(Vec::new());
            nodes.len() - 1
        })
    };
    let mut targets = |t: Ty, nodes: &mut Vec<Node>, edges: &mut Vec<Vec<usize>>| -> Vec<usize> {
        let mut out = Vec::new();
        reach(store, &inline, t, &mut |n| match n {
            Reach::Adt(id) => out.push(Node::Adt(id)),
            Reach::Associated(tr, m) => out.push(Node::Associated(tr, m)),
            Reach::Param(_) => {}
        });
        out.into_iter().map(|n| node_of(n, nodes, edges)).collect()
    };
    for (i, id) in adts.iter().enumerate() {
        for &t in &parts[id] {
            let to = targets(t, &mut nodes, &mut edges);
            edges[i].extend(to);
        }
    }
    // each associated type met, to what its definitions hold inline; a
    // definition met here may meet another associated type
    let mut k = adts.len();
    while k < nodes.len() {
        let Node::Associated(tr, member) = nodes[k] else {
            k += 1;
            continue;
        };
        let name = sigs
            .traits
            .get(&tr)
            .and_then(|t| t.associated.iter().find(|a| a.token == member))
            .map(|a| (a.name.clone(), a.value));
        if let Some((name, default)) = name {
            for imp in &sigs.impls {
                if !matches!(&imp.interface, Some((proverb_resolve::Def::Item(i), _)) if *i == tr) {
                    continue;
                }
                let value = imp
                    .associated
                    .iter()
                    .find(|a| a.name == name)
                    .and_then(|a| a.value)
                    .or(default);
                if let Some(v) = value {
                    let to = targets(v, &mut nodes, &mut edges);
                    edges[k].extend(to);
                }
            }
        }
        k += 1;
    }
    for e in &mut edges {
        e.sort_unstable();
        e.dedup();
    }
    let mut out = Vec::new();
    let looping = crate::founded::on_cycle(&edges);
    for (i, id) in adts.iter().enumerate() {
        let Some(path) = looping[i]
            .then(|| crate::founded::path_back(&edges, i))
            .flatten()
        else {
            continue;
        };
        let name = |n: usize| match nodes[n] {
            Node::Adt(id) => format!("`{}`", reader.resolved().world.item(id).name),
            Node::Associated(tr, member) => {
                let tr_name = &reader.resolved().world.item(tr).name;
                let m = sigs
                    .traits
                    .get(&tr)
                    .and_then(|t| t.associated.iter().find(|a| a.token == member))
                    .map_or("_", |a| a.name.as_str());
                format!("the associated type `{tr_name}::{m}`")
            }
        };
        let chain = path
            .iter()
            .map(|&n| name(n))
            .collect::<Vec<_>>()
            .join(", which holds ");
        let item = reader.resolved().world.item(*id);
        let decl = reader.node(item.file, item.node);
        let at = decl.child(K::Ident).map_or(decl.span(), |n| n.span());
        out.push((
            item.file,
            Diagnostic::new(
                codes::INFINITE_SIZE,
                format!("`{}` holds a value of its own type", item.name),
                at,
                "a value of this type would be infinitely large",
            )
            .note(chain)
            .help("hold the value behind a pointer, as `Ptr<..>` does"),
        ));
    }
    (out, inline)
}

/// `gen.any.layout`: the body of each trait value type written in
/// `written` holds none of its binders inline, after each associated type
/// its bound fixes is replaced by its definition. A trait value type holds
/// inline what its body holds inline.
pub(crate) fn trait_values(
    reader: &Reader<'_>,
    store: &impl Store,
    inline: &HeldInline,
    written: &[(Ty, FileId, u32)],
) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for &(ty, file, node) in written {
        let Some((i, holder)) = held_binder(store, inline, ty) else {
            continue;
        };
        let form = reader.node(file, node);
        let text = reader.text(file);
        let Some(name) = form
            .children()
            .filter(|c| c.kind() == K::Param)
            .nth(i as usize)
            .and_then(|p| p.child(K::Ident))
            .map(|n| n.text(text))
        else {
            continue;
        };
        let what = match holder {
            Some(id) => format!(
                "`{}` holds `{name}` inline",
                reader.resolved().world.item(id).name
            ),
            None => format!("the body holds `{name}` inline"),
        };
        out.push((
            file,
            Diagnostic::new(codes::TRAIT_VALUE_TYPE, what, form.span(), "the hidden types and the body")
                .note("a trait value has one size whatever type it hides, so its body holds each hidden type behind a pointer")
                .help(format!("hold `{name}` behind a pointer, as `Ptr<{name}>` does")),
        ));
    }
    out
}

/// The first binder of a trait value type that its body holds inline, and
/// the outermost struct or enum of the body through which it does.
pub(crate) fn held_binder(
    store: &impl Store,
    inline: &HeldInline,
    any: Ty,
) -> Option<(u32, Option<ItemId>)> {
    let Kind::Any(binders, body) = store.kind(any) else {
        return None;
    };
    let mut found = None;
    held(store, inline, binders, body, 0, None, 0, &mut found);
    found
}

#[allow(clippy::too_many_arguments)]
fn held(
    store: &impl Store,
    inline: &HeldInline,
    binders: crate::ty::List,
    t: Ty,
    depth: u32,
    holder: Option<ItemId>,
    steps: u32,
    found: &mut Option<(u32, Option<ItemId>)>,
) {
    if found.is_some() || steps > 64 {
        return;
    }
    let list = |l| {
        (0..store.len(l))
            .map(|k| store.at(l, k))
            .collect::<Vec<_>>()
    };
    match store.kind(t) {
        Kind::BoundVar(d, i) if d == depth => *found = Some((i, holder)),
        Kind::Tuple(l) => {
            for p in list(l) {
                held(store, inline, binders, p, depth, holder, steps + 1, found);
            }
        }
        Kind::Array(e, _) | Kind::Slice(e) => {
            held(store, inline, binders, e, depth, holder, steps + 1, found)
        }
        Kind::Adt(id, l) => {
            let Some(own) = inline.get(&id) else {
                return;
            };
            for (p, &h) in list(l).into_iter().zip(own) {
                if h {
                    held(
                        store,
                        inline,
                        binders,
                        p,
                        depth,
                        holder.or(Some(id)),
                        steps + 1,
                        found,
                    );
                }
            }
        }
        Kind::Associated(tr, member, l) => {
            let parts = list(l);
            // fixed by the bound: its definition, in the binders' own frame
            if let Some(&receiver) = parts.first()
                && let Kind::BoundVar(d, i) = store.kind(receiver)
                && d == depth
                && let Some(value) = fixed(store, binders, i, tr, member)
            {
                held(store, inline, binders, value, 0, holder, steps + 1, found);
                return;
            }
            for p in parts {
                held(store, inline, binders, p, depth, holder, steps + 1, found);
            }
        }
        Kind::Any(_, b) => held(
            store,
            inline,
            binders,
            b,
            depth + 1,
            holder,
            steps + 1,
            found,
        ),
        _ => {}
    }
}

/// The definition binder `i`'s bound gives the associated type `member`
/// of `tr`, if it fixes it.
fn fixed(
    store: &impl Store,
    binders: crate::ty::List,
    i: u32,
    tr: ItemId,
    member: u32,
) -> Option<Ty> {
    if i as usize >= store.len(binders) {
        return None;
    }
    let Kind::Hidden(entries, _) = store.kind(store.at(binders, i as usize)) else {
        return None;
    };
    (0..store.len(entries)).find_map(|k| match store.kind(store.at(entries, k)) {
        Kind::Equal(projection, value) => match store.kind(projection) {
            Kind::Associated(t, m, _) if t == tr && m == member => Some(value),
            _ => None,
        },
        _ => None,
    })
}

/// What a type holds inline.
enum Reach {
    Adt(ItemId),
    Associated(ItemId, u32),
    Param(u32),
}

/// Each struct, enum, associated type and parameter `t` holds inline: the
/// arguments of a struct or enum count where it holds that parameter
/// inline; every argument of an associated type counts, since a definition
/// of it may hold any part of them.
fn reach(
    store: &impl Store,
    inline: &HashMap<ItemId, Vec<bool>>,
    t: Ty,
    f: &mut impl FnMut(Reach),
) {
    let list = |l| {
        (0..store.len(l))
            .map(|i| store.at(l, i))
            .collect::<Vec<_>>()
    };
    match store.kind(t) {
        Kind::Param(i) => f(Reach::Param(i)),
        Kind::Tuple(l) => {
            for p in list(l) {
                reach(store, inline, p, f);
            }
        }
        Kind::Array(e, _) | Kind::Slice(e) => reach(store, inline, e, f),
        Kind::Adt(id, l) => {
            let Some(held) = inline.get(&id) else {
                return;
            };
            f(Reach::Adt(id));
            for (p, &h) in list(l).into_iter().zip(held) {
                if h {
                    reach(store, inline, p, f);
                }
            }
        }
        Kind::Associated(tr, member, l) => {
            f(Reach::Associated(tr, member));
            for p in list(l) {
                reach(store, inline, p, f);
            }
        }
        // a trait value type holds what its body holds (`gen.any.layout`)
        Kind::Any(_, body) => reach(store, inline, body, f),
        _ => {}
    }
}
