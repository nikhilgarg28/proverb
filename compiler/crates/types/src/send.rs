//! `Send` (`types.class.send`): a type lacks it where it reaches
//! `OneThread`. What a struct, enum or union reaches is worked out once for
//! all its instances, over the declarations, and an instance puts its
//! arguments in. A pointer reaches its target, so that a type may reach
//! itself, and with other arguments each time.

use crate::codes;
use crate::items::{
    FnSig, Generic, GenericKind, ImplSig, Reader, Sigs, TraitApplication, last_segment,
};
use crate::owners::{Answers, Claims, Node};
use crate::queries::{Named, Place, Settled};
use crate::ty::{FastMap, HIDDEN_LOCAL, Interner, Kind, List, Std, Store, Ty};
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K};

/// How many nodes an associated type in the table may have, and how many of
/// them a declaration may reach. A declaration that goes past this, because
/// it names itself with arguments that grow, counts as one that reaches
/// `OneThread`.
pub(crate) const LIMIT: usize = 64;

/// What every instance of a declaration reaches.
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Reached {
    /// `OneThread`, whatever its arguments are
    pub one_thread: bool,
    /// Some of its own parameters, and associated types of what it is given.
    pub parts: Vec<Ty>,
}

impl Reached {
    fn add(&mut self, part: Ty) {
        if !self.parts.contains(&part) {
            self.parts.push(part);
        }
    }
}

/// Its order is the same in every run, since it is stored with std.
pub(crate) type Table = FastMap<ItemId, Reached>;

/// Work out what each declaration still to go through reaches: the least
/// answer. It names others, whose rows are there or are worked out with it.
/// The declarations that each leads to are worked out from it
/// (`owners::lead_all`).
pub(crate) fn reach_all(reader: &Reader<'_>, sigs: &mut Sigs) {
    let mut rows = Vec::new();
    for id in sigs.owner_adts() {
        let a = &sigs.adts[&id];
        // A logical value is about others, and holds none. What a claim to
        // memory reaches is worked out where it is written.
        if a.logical && !a.phantom || sigs.claims.right(id).is_some() {
            sigs.reached.remove(&id);
            continue;
        }
        let mut parts: Vec<Ty> = a.fields.iter().map(|f| f.ty).collect();
        parts.extend(a.variants.iter().flat_map(|v| v.payload.iter().copied()));
        // any other permission is over its type arguments (`types.owner`)
        let over: Vec<u32> = (a.generics.iter().zip(0..))
            .filter(|(g, _)| a.phantom && g.kind == GenericKind::Type)
            .map(|(_, i)| i)
            .collect();
        parts.extend(over.into_iter().map(|i| sigs.interner.mk(Kind::Param(i))));
        let one_thread = sigs.one_thread == Some(id);
        sigs.reached.insert(
            id,
            Reached {
                one_thread,
                parts: vec![],
            },
        );
        if !one_thread {
            rows.push((id, parts));
        }
    }
    let members = Members::of(sigs);
    let mut answers = Answers::default();
    // What a claim says can turn on whether some type has `Send`, so the
    // answers are asked for again once all rows are there.
    loop {
        let mut table = std::mem::take(&mut sigs.reached);
        let changed = round(sigs, &mut table, &members, &rows, &mut answers);
        sigs.reached = table;
        if answers.ask(reader, sigs) {
            continue;
        }
        if !changed && !answers.renew(reader, sigs) {
            break;
        }
    }
    crate::owners::lead_all(reader, sigs, &mut answers);
}

/// Go over the rows once. Whether one of them has more now.
fn round(
    sigs: &mut Sigs,
    table: &mut Table,
    members: &Members,
    rows: &[(ItemId, Vec<Ty>)],
    answers: &mut Answers,
) -> bool {
    let mut changed = false;
    for (id, parts) in rows {
        let old = &table[id];
        // nothing more is asked of one that reaches it in every instance
        if old.one_thread {
            continue;
        }
        let mut found = old.clone();
        let mut walk = Walk {
            table,
            members,
            claims: &sigs.claims,
            answers,
            of: Node::Data(*id),
        };
        for &t in parts {
            walk.reach(&mut sigs.interner, t, &mut vec![], &mut found);
        }
        if found.one_thread || found.parts.len() > LIMIT {
            found = Reached {
                one_thread: true,
                parts: vec![],
            };
        }
        if found != *old {
            table.insert(*id, found);
            changed = true;
        }
    }
    changed
}

/// The associated types that are not like the others.
struct Members {
    /// declared `?Send`, by trait and member
    local: Vec<(ItemId, u32)>,
    /// a model is about a value and holds none
    model: Option<ItemId>,
}

impl Members {
    fn of(sigs: &Sigs) -> Self {
        let mut marked = Vec::new();
        for (id, t) in sigs.traits.unrecorded() {
            let local = t.associated.iter().filter(|a| !a.send);
            marked.extend(local.map(|a| (*id, a.token)));
        }
        marked.sort_unstable_by_key(|(id, token)| (id.0, *token));
        Self {
            local: marked,
            model: sigs.model_trait,
        }
    }

    fn local(&self, id: ItemId, token: u32) -> bool {
        let key = |(id, token): &(ItemId, u32)| (id.0, *token);
        self.local.binary_search_by_key(&(id.0, token), key).is_ok()
    }
}

/// Goes through a type written in the declaration `of`, by what `table` says
/// of the others.
struct Walk<'a> {
    table: &'a Table,
    members: &'a Members,
    claims: &'a Claims,
    answers: &'a mut Answers,
    of: Node,
}

impl Walk<'_> {
    /// `hidden` has the binders of the trait value types around `t`, the
    /// outermost first.
    fn reach(&mut self, store: &mut Interner, t: Ty, hidden: &mut Vec<List>, found: &mut Reached) {
        if found.one_thread {
            return;
        }
        match store.global_kind(t) {
            Kind::Tuple(l) | Kind::Std(Std::Ptr, l) => {
                for t in store.global_list(l).to_vec() {
                    self.reach(store, t, hidden, found);
                }
            }
            Kind::Array(e, _) | Kind::Slice(e) => self.reach(store, e, hidden, found),
            Kind::Adt(id, _) if self.claims.right(id).is_some() => {
                if size(store, t) > LIMIT || !hidden.is_empty() && hides(store, t) {
                    found.one_thread = true;
                    return;
                }
                match self.answers.of(self.of, t) {
                    // asked for the next round
                    None => {}
                    Some(Settled::Claim(None)) => found.add(t),
                    Some(Settled::Claim(Some(c))) if c.vouched => {
                        if let Some(Named::Projection(t) | Named::Defined(_, _, t)) = c.names {
                            self.reach(store, t, hidden, found);
                        }
                    }
                    _ => found.one_thread = true,
                }
            }
            Kind::Adt(id, l) => {
                let table = self.table;
                let Some(own) = table.get(&id) else {
                    return;
                };
                if own.one_thread {
                    found.one_thread = true;
                    return;
                }
                let args = store.global_list(l).to_vec();
                for &part in &own.parts {
                    let t = store.subst(part, &args);
                    self.reach(store, t, hidden, found);
                }
            }
            Kind::Any(binders, body) => {
                hidden.push(binders);
                self.reach(store, body, hidden, found);
                hidden.pop();
            }
            Kind::BoundVar(depth, i) => {
                let binder = (hidden.len().checked_sub(depth as usize + 1))
                    .and_then(|at| store.global_list(hidden[at]).get(i as usize).copied());
                if let Some(binder) = binder
                    && let Kind::Hidden(_, flags) = store.global_kind(binder)
                {
                    found.one_thread = flags & HIDDEN_LOCAL != 0;
                }
            }
            Kind::Associated(id, ..) if Some(id) == self.members.model => {}
            Kind::Associated(id, member, ..) => match size(store, t) {
                _ if !hidden.is_empty() && hides(store, t) => {
                    found.one_thread = self.members.local(id, member)
                }
                n if n > LIMIT => found.one_thread = true,
                _ => found.add(t),
            },
            Kind::Param(_) => found.add(t),
            // a function owns nothing, and the other types have no parts
            _ => {}
        }
    }
}

fn children(store: &Interner, t: Ty) -> Vec<Ty> {
    match store.global_kind(t) {
        Kind::Associated(_, _, l, _) | Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
            store.global_list(l).to_vec()
        }
        Kind::Array(e, _) | Kind::Slice(e) => vec![e],
        Kind::FnPtr(l, r, _) => {
            let mut all = store.global_list(l).to_vec();
            all.push(r);
            all
        }
        Kind::Lent(t, _) | Kind::Entry(t, _) => vec![t],
        _ => vec![],
    }
}

/// How many nodes a type has, or some number over the limit.
pub(crate) fn size(store: &Interner, t: Ty) -> usize {
    let mut n = 0;
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        n += 1;
        if n > LIMIT {
            break;
        }
        todo.extend(children(store, t));
    }
    n
}

/// Whether it names a hidden type. Only asked of one within the limit.
pub(crate) fn hides(store: &Interner, t: Ty) -> bool {
    matches!(store.global_kind(t), Kind::BoundVar(..))
        || children(store, t).into_iter().any(|t| hides(store, t))
}

/// The errors of a mark and a trait that do not fit together: a bound of a
/// marked parameter, associated type or `Self` whose own trait takes only
/// types with `Send`, and an implementation of such a trait for a type
/// without it.
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    let implied = |all: &[TraitApplication], b: &TraitApplication| {
        all.iter().any(|a| {
            a.receiver == b.receiver
                && a.interface != b.interface
                && crate::queries::requires_trait(sigs, a.interface, b.interface, 0)
        })
    };
    let bounds = |file, generics: &[Generic], bounds: &[TraitApplication], own, out: &mut _| {
        for b in bounds {
            let Kind::Param(i) = sigs.interner.global_kind(b.receiver) else {
                continue;
            };
            let g = generics.get(i as usize).filter(|g| g.maybe_local);
            if let Some(g) = g.filter(|_| i as usize >= own) {
                beside_mark(
                    reader,
                    sigs,
                    file,
                    &g.name,
                    &g.bound_nodes,
                    (b, implied(bounds, b)),
                    out,
                );
            }
        }
    };
    for i in sigs.pending_ids() {
        let f = &sigs.fns[i];
        bounds(
            f.file,
            &f.generics,
            &f.bounds,
            f.inherited_generics,
            &mut out,
        );
    }
    for id in sigs.pending_adts() {
        let a = &sigs.adts[&id];
        bounds(a.file, &a.generics, &a.bounds, 0, &mut out);
    }
    for id in sigs.pending_traits() {
        let t = &sigs.traits[&id];
        let written = |node: u32| -> Vec<u32> {
            let list = reader.node(t.file, node).child(K::Bounds);
            let bounds = list.into_iter().flat_map(|b| b.children());
            let bounds = bounds.filter(|b| b.kind() == K::Bound);
            bounds.map(|b| b.index()).collect()
        };
        let own = t
            .bounds
            .iter()
            .filter(|b| t.local && sigs.interner.global_kind(b.receiver) == Kind::Param(0));
        for b in own {
            beside_mark(
                reader,
                sigs,
                t.file,
                "Self",
                &written(t.node),
                (b, implied(&t.bounds, b)),
                &mut out,
            );
        }
        for a in t.associated.iter().filter(|a| !a.send) {
            for b in &a.bounds {
                beside_mark(
                    reader,
                    sigs,
                    t.file,
                    &a.name,
                    &written(a.node),
                    (b, implied(&a.bounds, b)),
                    &mut out,
                );
            }
        }
        let mut generics = vec![crate::items::self_generic(t.local)];
        generics.extend(t.generics.iter().cloned());
        bounds(t.file, &generics, &t.bounds, 1, &mut out);
    }
    for i in sigs.pending_impls() {
        let _row = sigs.report_reads.note(crate::revise::Row::Impl(i));
        let imp = &sigs.impls[i];
        bounds(imp.file, &imp.generics, &imp.bounds, 0, &mut out);
        let Some((Def::Item(interface), _)) = imp.interface else {
            continue;
        };
        let Some(tr) = sigs.traits.get(&interface).filter(|t| !t.local) else {
            continue;
        };
        let missing = crate::queries::associated_value_classes(
            reader,
            sigs,
            &sigs.interner,
            (imp.file, &imp.generics, &imp.bounds),
            imp.self_ty,
            crate::queries::Asked {
                send: true,
                ..Default::default()
            },
        );
        // what the trait solver cannot represent is left to the core
        if let Ok(Some(_)) = missing {
            let name = &reader.item(interface).name;
            let shown = crate::show(reader, sigs, &imp.generics, imp.self_ty);
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("`{shown}` does not satisfy `Send` required by `{name}`"),
                crate::founded::header(reader, imp.file, imp.node),
                "a value of this type may have to stay on one thread",
            )
            .help(format!(
                "declare the trait as `trait {name}: ?Send` to allow such types"
            ));
            let d = d.noted(why_declared(reader, sigs, imp, imp.self_ty));
            out.push((imp.file, pointed(reader, imp.file, d, interface, tr.file)));
        }
    }
    out
}

/// Point at the declaration of the trait `id` as well.
fn pointed(
    reader: &Reader<'_>,
    file: FileId,
    d: Diagnostic,
    id: ItemId,
    declared: FileId,
) -> Diagnostic {
    let item = reader.item(id);
    let node = reader.node(declared, item.node);
    let at = node.child(K::Ident).map_or(node.span(), |n| n.span());
    let label = "only types with `Send` implement it";
    if declared == file {
        return d.also(at, label);
    }
    d.related(
        &reader.unrecorded().world.file(declared).source(),
        at,
        label,
    )
}

/// Refuse the bound `b` of `name`, which is marked `?Send`, where the trait
/// takes only types with `Send`.
fn beside_mark(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    name: &str,
    written: &[u32],
    (b, implied): (&TraitApplication, bool),
    out: &mut Vec<(FileId, Diagnostic)>,
) {
    let Some(tr) = sigs.traits.get(&b.interface).filter(|t| !t.local) else {
        return;
    };
    let node = written.iter().map(|&n| reader.node(file, n)).find(|n| {
        let last = n.child(K::PathType).and_then(last_segment);
        let def = last.and_then(|t| reader.def(file, t.index()));
        def == Some(Def::Item(b.interface))
    });
    // One that another bound implies is that trait's to report, and one of a
    // `where` clause is shown at the parameter.
    if node.is_none() && implied {
        return;
    }
    let Some(node) = node.or_else(|| written.first().map(|&n| reader.node(file, n))) else {
        return;
    };
    let bound = &reader.item(b.interface).name;
    let d = Diagnostic::new(
        codes::GENERIC_REQUIREMENT,
        format!("`{name}` is marked `?Send`, but `{bound}` takes only types with `Send`"),
        node.span(),
        format!("no type without `Send` implements `{bound}`"),
    )
    .help(format!(
        "remove `?Send`, or declare the trait as `trait {bound}: ?Send`"
    ));
    out.push((file, pointed(reader, file, d, b.interface, tr.file)));
}

/// [`why`] for a type in the head of an implementation.
pub(crate) fn why_declared(
    reader: &Reader<'_>,
    sigs: &Sigs,
    imp: &ImplSig,
    t: Ty,
) -> Option<String> {
    let mut store = crate::ty::Types::new(&sigs.interner);
    let show = |s: &_, t| crate::show_in(reader, s, &imp.generics, t);
    why(reader, sigs, &mut store, None, Place::of_impl(imp), t, show)
}

/// How many types [`why`] goes through before it gives up.
const SEARCHED: usize = 256;

/// Why `t` lacks `Send`, for a note: the shortest way from it to a
/// `OneThread` or to something marked `?Send`. Associated types are looked up
/// in `scope`, and left as they are without one. `None` where `t` itself says
/// it all or the way is not found.
pub(crate) fn why<S: Store>(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut S,
    scope: Option<&FnSig>,
    place: Place<'_>,
    t: Ty,
    show: impl Fn(&S, Ty) -> String,
) -> Option<String> {
    let mut found: Vec<Part> = vec![Part {
        ty: t,
        from: 0,
        link: Link::Whole,
    }];
    let mut at = 0;
    let end = loop {
        let here = found.get(at)?.ty;
        if at > SEARCHED {
            return None;
        }
        let mut next = Vec::new();
        match store.kind(here) {
            Kind::Param(i) => {
                if (place.generics.get(i as usize)).is_some_and(|g| g.maybe_local) {
                    break "is marked `?Send`";
                }
            }
            Kind::Tuple(l) => {
                let parts = (0..store.len(l)).map(|i| (Link::Field(i.to_string()), store.at(l, i)));
                next.extend(parts);
            }
            Kind::Array(e, _) | Kind::Slice(e) => next.push((Link::Element, e)),
            Kind::Std(Std::Ptr, l) => {
                next.extend((0..store.len(l)).map(|i| (Link::Target, store.at(l, i))));
            }
            Kind::Any(binders, _) => {
                let local =
                    |b| matches!(store.kind(b), Kind::Hidden(_, f) if f & HIDDEN_LOCAL != 0);
                if (0..store.len(binders)).any(|i| local(store.at(binders, i))) {
                    break "hides a type that is marked `?Send`";
                }
            }
            Kind::Associated(id, ..) if Some(id) == sigs.model_trait => {}
            Kind::Associated(id, member, ..) => {
                let value = scope
                    .and_then(|f| crate::queries::normalize(reader, sigs, store, f, here).ok())
                    .filter(|&t| t != here);
                crate::record::record(crate::record::Dep::Item(id));
                let marked = |t: &crate::items::TraitSig| {
                    t.associated.iter().any(|a| a.token == member && !a.send)
                };
                match value {
                    Some(value) => next.push((Link::Same, value)),
                    None if sigs.traits.get(&id).is_some_and(marked) => {
                        break "is declared `?Send`";
                    }
                    None => {}
                }
            }
            Kind::Adt(id, l) => {
                if sigs.one_thread == Some(id) {
                    break "";
                }
                crate::record::record(crate::record::Dep::Item(id));
                if sigs.claims.right(id).is_some() {
                    match crate::queries::claim(reader, sigs, store, place, here) {
                        Some(c) if c.vouched => {
                            if let Some(Named::Projection(t) | Named::Defined(_, _, t)) = c.names {
                                next.push((Link::Over, t));
                            }
                        }
                        _ => break "doesn't say what it owns",
                    }
                }
                let args: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
                // a logical value is about others, and holds none

                let own = sigs.claims.right(id).is_none();
                if let Some(a) = sigs
                    .adts
                    .get(&id)
                    .filter(|a| own && (!a.logical || a.phantom))
                {
                    for f in &a.fields {
                        let t = store.subst(f.ty, &args);
                        next.push((Link::Field(f.name.clone()), t));
                    }
                    for v in &a.variants {
                        for &t in &v.payload {
                            let t = store.subst(t, &args);
                            next.push((Link::Field(v.name.clone()), t));
                        }
                    }
                    // a permission is over its type arguments (`types.owner`)
                    for (g, &t) in a.generics.iter().zip(&args) {
                        if a.phantom && g.kind == GenericKind::Type {
                            next.push((Link::Over, t));
                        }
                    }
                }
            }
            _ => {}
        }
        for (link, ty) in next {
            if !found.iter().any(|p| p.ty == ty) {
                found.push(Part { ty, from: at, link });
            }
        }
        at += 1;
    };
    let mut way = vec![];
    let mut i = at;
    while i != 0 {
        way.push(i);
        i = found[i].from;
    }
    let mut text = String::new();
    for (n, &i) in way.iter().rev().enumerate() {
        let ty = show(store, found[i].ty);
        let subject = if n == 0 {
            format!("`{}`", show(store, t))
        } else {
            ", which".to_string()
        };
        text += &match &found[i].link {
            Link::Field(name) => format!("{subject} has a `{ty}` in `{name}`"),
            Link::Element => format!("{subject} has elements of type `{ty}`"),
            Link::Target => format!("{subject} points to a `{ty}`"),
            Link::Over => format!("{subject} is a right to a `{ty}`"),
            Link::Same => format!("{subject} is `{ty}`"),
            Link::Whole => continue,
        };
    }
    match (text.is_empty(), end) {
        (true, "") => None,
        (true, end) => Some(format!("`{}` {end}", show(store, t))),
        (false, "") => Some(text),
        (false, end) => Some(format!("{text}, which {end}")),
    }
}

/// A type that [`why`] found, and how it got there.
struct Part {
    ty: Ty,
    /// the one it is a part of
    from: usize,
    link: Link,
}

enum Link {
    /// the type that is asked about
    Whole,
    /// a field, a component, or the payload of the variant named
    Field(String),
    Element,
    Target,
    Over,
    /// what an associated type is
    Same,
}
