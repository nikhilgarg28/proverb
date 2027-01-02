//! Termination of implementations by their form (RFC 0044): an
//! implementation's bounds and the projections its associated types name
//! are below its head (`core.check.impl.founded`,
//! `core.check.impl.founded.assoc`), and the traits a trait requires never
//! lead back to it (`core.check.trait.acyclic`). These checks are all the
//! search for implementations needs to end; no other analysis runs.

use crate::codes;
use crate::dropping::{Ending, ending};
use crate::items::{Generic, GenericKind, ImplSig, Reader, Sigs, TraitApplication};
use crate::revise::Row;
use crate::ty::{Kind, Store, Ty};
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K, Span};
use std::collections::{HashMap, HashSet};

/// The bounds a search may follow at and under projected ones, how deep one
/// may lie under another there, and the size of a type it may meet
/// (`core.check.impl.founded.limit`).
pub(crate) const BOUND_LIMIT: u32 = 16384;
pub(crate) const DEPTH_LIMIT: u32 = 128;
pub(crate) const SIZE_LIMIT: usize = 1024;

/// A type's size and how often each type parameter occurs in it.
#[derive(Clone, Default)]
struct Measure {
    size: usize,
    occurs: Vec<usize>,
}

impl Measure {
    fn add(&mut self, other: &Measure) {
        self.size += other.size;
        if self.occurs.len() < other.occurs.len() {
            self.occurs.resize(other.occurs.len(), 0);
        }
        for (i, n) in other.occurs.iter().enumerate() {
            self.occurs[i] += n;
        }
    }

    fn occurs(&self, i: usize) -> usize {
        self.occurs.get(i).copied().unwrap_or(0)
    }

    /// No parameter occurs here more often than in `other`: the first
    /// that does, if any.
    fn more_often(&self, other: &Measure) -> Option<usize> {
        (0..self.occurs.len()).find(|&i| self.occurs(i) > other.occurs(i))
    }

    fn smaller(&self, other: &Measure) -> bool {
        self.size < other.size && self.more_often(other).is_none()
    }

    fn not_larger(&self, other: &Measure) -> bool {
        self.size <= other.size && self.more_often(other).is_none()
    }
}

/// The size of a type: the names and type parameters written in it, each
/// occurrence counted; logical and const arguments count nothing.
fn measure(store: &impl Store, generics: &[Generic], t: Ty) -> Measure {
    let mut m = Measure::default();
    let list = |m: &mut Measure, l| {
        for i in 0..store.len(l) {
            m.add(&measure(store, generics, store.at(l, i)));
        }
    };
    match store.kind(t) {
        Kind::Param(i) => {
            if generics
                .get(i as usize)
                .is_none_or(|g| g.kind == GenericKind::Type)
            {
                m.size = 1;
                m.occurs = vec![0; i as usize + 1];
                m.occurs[i as usize] = 1;
            }
        }
        Kind::ScopedIndex(..) | Kind::LocalIndex(..) | Kind::Numeral(_) => {}
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => {
            m.size = 1;
            list(&mut m, l);
        }
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            m.size = 1;
            m.add(&measure(store, generics, e));
        }
        // a function pointer counts as a name (RFC 0044)
        Kind::FnPtr(l, r, _) => {
            m.size = 1;
            list(&mut m, l);
            m.add(&measure(store, generics, r));
        }
        Kind::Arrow(a, b) => {
            m.size = 1;
            m.add(&measure(store, generics, a));
            m.add(&measure(store, generics, b));
        }
        _ => m.size = 1,
    }
    m
}

fn measure_all(store: &impl Store, generics: &[Generic], ts: &[Ty]) -> Measure {
    let mut m = Measure::default();
    for &t in ts {
        m.add(&measure(store, generics, t));
    }
    m
}

/// Whether a type names an associated type.
pub(crate) fn names_associated(store: &impl Store, t: Ty) -> bool {
    let list = |l| (0..store.len(l)).any(|i| names_associated(store, store.at(l, i)));
    match store.kind(t) {
        Kind::Associated(..) => true,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => list(l),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            names_associated(store, e)
        }
        Kind::Arrow(a, b) => names_associated(store, a) || names_associated(store, b),
        Kind::FnPtr(l, r, _) => list(l) || names_associated(store, r),
        _ => false,
    }
}

fn is_union(sigs: &Sigs, store: &impl Store, t: Ty) -> bool {
    matches!(store.kind(t), Kind::Adt(id, _)
        if sigs.adts.get(&id).is_some_and(|a| a.kind == crate::items::AdtKind::Union))
}

/// Whether a type of a head names an associated type. The structural model
/// of a struct or enum is a type of its own there, not a projection to work
/// out (RFC 0072), and what is inside it is held to the same rule.
fn head_names_associated(sigs: &Sigs, store: &impl Store, t: Ty) -> bool {
    let inside = |t| head_names_associated(sigs, store, t);
    let list = |l| (0..store.len(l)).any(|i| inside(store.at(l, i)));
    match store.kind(t) {
        Kind::Associated(..) => {
            // a union's model is its snapshot, not a type of its own
            // (`types.logical.model.structural`)
            crate::projection::structural_source(sigs, store, t)
                .is_none_or(|s| is_union(sigs, store, s) || inside(s))
        }
        Kind::Tuple(l)
        | Kind::Adt(_, l)
        | Kind::Std(_, l)
        | Kind::Trait(_, l)
        | Kind::Hidden(l, _) => list(l),
        Kind::Array(e, _)
        | Kind::Slice(e)
        | Kind::Lent(e, _)
        | Kind::Entry(e, _)
        | Kind::HiddenValue(e) => inside(e),
        // The binder names a member to constrain. Its left projection is
        // synthesized while resolving that name. The right side is a written type.
        Kind::Equal(_, value) => inside(value),
        Kind::Arrow(a, b) => inside(a) || inside(b),
        Kind::FnPtr(l, r, _) | Kind::Any(l, r) => list(l) || inside(r),
        _ => false,
    }
}

/// The error where the need `goal` is met by no search within the limits
/// (`core.check.impl.founded.limit`).
pub(crate) fn endless(goal: &str, at: Span) -> Diagnostic {
    Diagnostic::new(
        codes::ENDLESS_SEARCH,
        format!("finding the implementation that gives {goal} goes on too long"),
        at,
        "needed here",
    )
    .note("the search goes through implementations that require a trait of an associated type, and it needs too many of them, or meets a type too large")
    .help("change an associated type that leads back to the type it belongs to, or implement the trait for one of the types without that requirement")
}

/// The type parameters of `imp` that only a binding fixes, `X` in
/// `I: Source<Item = X>`, in the order they are fixed, each with the
/// associated type it stands for (`core.check.impl.founded`).
pub(crate) fn fixed(store: &impl Store, imp: &ImplSig) -> Vec<(u32, Ty)> {
    if imp.equalities.is_empty() {
        return Vec::new();
    }
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let mut known = params(store, &imp.generics, &[app.receiver]);
    known.extend(params(store, &imp.generics, &app.arguments));
    let mut out: Vec<(u32, Ty)> = Vec::new();
    loop {
        let round = out.len();
        for e in &imp.equalities {
            let Kind::Param(i) = store.kind(e.value) else {
                continue;
            };
            if known.contains(&(i as usize))
                || out[round..].iter().any(|&(j, _)| i == j)
                || params(store, &imp.generics, &[e.projection])
                    .iter()
                    .any(|p| !known.contains(p))
            {
                continue;
            }
            out.push((i, e.projection));
        }
        if out.len() == round {
            return out;
        }
        known.extend(out[round..].iter().map(|&(i, _)| i as usize));
    }
}

/// The bounds of `imp` that name an associated type, or a parameter that
/// only a binding fixes: they may be any size, and the search counts what it
/// follows under them.
pub(crate) fn projected_bounds(
    store: &impl Store,
    imp: &ImplSig,
    fixed: &[(u32, Ty)],
) -> Vec<usize> {
    let names = |t: Ty| {
        names_associated(store, t)
            || (!fixed.is_empty()
                && params(store, &imp.generics, &[t])
                    .iter()
                    .any(|&p| fixed.iter().any(|&(i, _)| i as usize == p)))
    };
    (0..imp.bounds.len())
        .filter(|&i| {
            let b = &imp.bounds[i];
            names(b.receiver) || b.arguments.iter().any(|&t| names(t))
        })
        .collect()
}

/// Why a goal `X, B..` is not below a head `H, A..`, if it is not: the
/// receiver is smaller, or no larger with the whole goal smaller.
enum NotBelow {
    /// a parameter occurs in the goal more often than in the head
    MoreOften(usize),
    Size,
}

fn below(
    store: &impl Store,
    generics: &[Generic],
    goal: &[Ty],
    head: &[Ty],
) -> Result<(), NotBelow> {
    let (x, h) = (
        measure(store, generics, goal[0]),
        measure(store, generics, head[0]),
    );
    if x.smaller(&h) {
        return Ok(());
    }
    let (whole, whole_head) = (
        measure_all(store, generics, goal),
        measure_all(store, generics, head),
    );
    if x.not_larger(&h) && whole.smaller(&whole_head) {
        return Ok(());
    }
    match whole.more_often(&whole_head).or(x.more_often(&h)) {
        Some(i) => Err(NotBelow::MoreOften(i)),
        None => Err(NotBelow::Size),
    }
}

/// The span of an implementation's header, from `impl` to its body.
pub(super) fn header(reader: &Reader<'_>, file: FileId, node: u32) -> Span {
    let decl = reader.node(file, node);
    let span = decl.span();
    match decl.child(K::ItemList) {
        Some(body) => Span::new(span.start, body.span().start.max(span.start)),
        None => span,
    }
}

fn show(reader: &Reader<'_>, sigs: &Sigs, generics: &[Generic], t: Ty) -> String {
    crate::show_in(reader, &sigs.interner, generics, t)
}

fn show_goal(
    reader: &Reader<'_>,
    sigs: &Sigs,
    generics: &[Generic],
    b: &TraitApplication,
) -> String {
    show_goal_in(reader, &sigs.interner, generics, b)
}

fn show_goal_in(
    reader: &Reader<'_>,
    store: &impl Store,
    generics: &[Generic],
    b: &TraitApplication,
) -> String {
    let show = |t| crate::show_in(reader, store, generics, t);
    let args: Vec<String> = b.arguments.iter().map(|t| show(*t)).collect();
    let bound = crate::show_bound(reader, b.interface, &args);
    format!("{}: {bound}", show(b.receiver))
}

fn params(store: &impl Store, generics: &[Generic], ts: &[Ty]) -> Vec<usize> {
    let m = measure_all(store, generics, ts);
    (0..m.occurs.len()).filter(|&i| m.occurs(i) > 0).collect()
}

/// A parameter that `imp` does not bound `Closed` and gives to one that an
/// implementation meeting its requirement does: its name, the other's, and
/// that implementation's trait.
fn unclosed_parameter(
    sigs: &Sigs,
    store: &impl Store,
    imp: &crate::items::ImplSig,
    met: &crate::check::CallImpl,
) -> Option<(String, String, ItemId)> {
    use crate::check::CallImpl;
    let (id, args, nested) = match met {
        CallImpl::Bound(_) => return None,
        CallImpl::Builtin { nested, .. } => (None, &[][..], nested),
        CallImpl::Impl { id, args, nested } => (Some(id), &args[..], nested),
    };
    if let Some(id) = id {
        let other = &sigs.impls[id.0 as usize];
        for (g, &a) in other.generics.iter().zip(args) {
            let open = g.closed.then(|| params(store, &imp.generics, &[a]));
            let open = open
                .into_iter()
                .flatten()
                .find(|&i| !imp.generics[i].closed);
            if let (Some(i), Some(app)) = (open, other.application()) {
                let param = imp.generics[i].name.clone();
                return Some((param, g.name.clone(), app.interface));
            }
        }
    }
    (nested.iter()).find_map(|n| unclosed_parameter(sigs, store, imp, n))
}

/// What the form checks of RFC 0044 found, once per package.
pub(crate) struct Founded {
    pub(crate) diags: Vec<(FileId, Diagnostic)>,
    /// the traits whose implementations define an associated type against
    /// the rule: their projections are not worked out
    pub(crate) rejected: HashSet<ItemId>,
    /// the traits that require themselves
    pub(crate) self_requiring: HashSet<ItemId>,
}

/// RFC 0244. Ordinary steps shrinking only the arguments can close a
/// cycle in a dependency. Include the inherited declarations too.
fn blanket_cycle(
    reader: &Reader<'_>,
    sigs: &Sigs,
    rejected: &mut HashSet<ItemId>,
) -> Option<(FileId, Diagnostic)> {
    let mut steps = Vec::new();
    let mut sites = Vec::new();
    for (&id, t) in sigs.traits.unrecorded() {
        for b in &t.bounds {
            steps.push((id, b.interface, false));
            sites.push(None);
        }
    }
    for (ix, imp) in sigs.impls.unrecorded().iter().enumerate() {
        let Some(app) = imp.application() else {
            continue;
        };
        let head: Vec<_> = std::iter::once(app.receiver)
            .chain(app.arguments.iter().copied())
            .collect();
        let mut store = crate::ty::Types::new(&sigs.interner);
        let gs = &imp.generics;
        let h = measure(&store, gs, app.receiver);
        let mut step = |store: &crate::ty::Types<'_>, dst, goal: &[Ty]| {
            let Some(&x) = goal.first() else { return };
            if measure(store, gs, x).smaller(&h) {
                return;
            }
            let marked = below(store, gs, goal, &head).is_err();
            if !marked || (matches!(store.kind(x), Kind::Param(_)) && x == app.receiver) {
                steps.push((app.interface, dst, marked));
                sites.push(Some(ix));
            }
        };
        if !imp.bounds.is_empty() {
            let projected = projected_bounds(&store, imp, &fixed(&store, imp));
            for (k, b) in imp.bounds.iter().enumerate() {
                if !projected.contains(&k) {
                    let goal: Vec<_> = std::iter::once(b.receiver)
                        .chain(b.arguments.iter().copied())
                        .collect();
                    step(&store, b.interface, &goal);
                }
            }
        }
        let mut todo: Vec<_> = imp.associated.iter().filter_map(|a| a.value).collect();
        if let Some(tr) = sigs.traits.get(&app.interface) {
            for a in &tr.associated {
                if let Some(v) = a.value
                    && !imp.associated.iter().any(|b| b.name == a.name)
                {
                    todo.push(store.subst(v, &head));
                }
            }
        }
        while let Some(v) = todo.pop() {
            let parts = |l| {
                (0..store.len(l))
                    .map(|k| store.at(l, k))
                    .collect::<Vec<_>>()
            };
            match store.kind(v) {
                Kind::Associated(dst, _, l, _) => step(&store, dst, &parts(l)),
                Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => todo.extend(parts(l)),
                Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
                    todo.push(t)
                }
                Kind::Arrow(a, b) => todo.extend([a, b]),
                Kind::FnPtr(l, r, _) => {
                    todo.extend(parts(l));
                    todo.push(r);
                }
                _ => {}
            }
        }
    }
    let path = proverb_work::graph::marked_cycle_with(&steps, |id| {
        rejected.insert(id);
    })?;
    let first = steps[path[0]].0;
    let ix = path.iter().filter_map(|&k| sites[k]).max_by_key(|&ix| {
        let imp = &sigs.impls[ix];
        let foreign = imp.application().is_some_and(|a| {
            reader.package(imp.file) != reader.package(reader.item(a.interface).file)
        });
        (foreign, ix)
    })?;
    let imp = &sigs.impls[ix];
    let chain = std::iter::once(first)
        .chain(path.iter().map(|&i| steps[i].1))
        .map(|id| format!("`{}`", reader.item(id).name))
        .collect::<Vec<_>>()
        .join(" requires ");
    let error = Diagnostic::new(
        codes::UNFOUNDED_QUERY,
        "cycle in blanket implementation requirements",
        header(reader, imp.file, imp.node),
        "this implementation closes the cycle",
    )
    .note(chain)
    .help("remove a requirement on the same type or require the trait on a smaller receiver");
    Some((imp.file, error))
}

/// The form checks of RFC 0044, once per package.
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Founded {
    let mut out = Vec::new();
    let mut rejected = HashSet::new();
    let store = &sigs.interner;
    for i in sigs.pending_impls() {
        let imp = &sigs.impls[i];
        let Some((Def::Item(interface), _)) = &imp.interface else {
            continue;
        };
        let Some(arguments) = &imp.interface_args else {
            continue;
        };
        let head: Vec<Ty> = std::iter::once(imp.self_ty)
            .chain(arguments.iter().copied())
            .collect();
        let shown_head = show(reader, sigs, &imp.generics, imp.self_ty);
        let at = header(reader, imp.file, imp.node);
        if head.iter().any(|t| head_names_associated(sigs, store, *t)) {
            out.push((
                imp.file,
                Diagnostic::new(
                    codes::UNFOUNDED_QUERY,
                    "an implemented trait or type names an associated type",
                    at,
                    "this implementation",
                )
                .note("an implementation is chosen by the types it is written for; an associated type is not one until it is worked out")
                .help("implement the trait for the types written out"),
            ));
            continue;
        }
        let fixed = fixed(store, imp);
        let projected = projected_bounds(store, imp, &fixed);
        let mut head_params = params(store, &imp.generics, &head);
        head_params.extend(fixed.iter().map(|&(i, _)| i as usize));
        for (i, b) in imp.bounds.iter().enumerate() {
            if let Some(d) = bound(
                reader,
                sigs,
                imp,
                b,
                &head,
                &head_params,
                projected.contains(&i),
                &shown_head,
                at,
            ) {
                // A malformed blanket can apply at every receiver.
                // A disjoint ordinary head must not hide a valid projection.
                if matches!(store.kind(imp.self_ty), Kind::Param(_)) {
                    rejected.insert(*interface);
                }
                out.push((imp.file, d));
            }
        }
        // a binding `N = U` of a bound names no associated type, and only
        // parameters the implemented type and trait name
        for e in &imp.equalities {
            let binding = reader.node(e.file, e.node);
            let written = binding.text(reader.text(e.file));
            if names_associated(store, e.value) {
                out.push((
                    imp.file,
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("the binding `{written}` names an associated type"),
                        binding.span(),
                        "in a bound of this implementation",
                    )
                    .note(format!(
                        "an associated type may be any type, larger than `{shown_head}`, so finding this implementation might never end"
                    ))
                    .help("fix it to a type written out"),
                ));
            } else if let Some(&fresh) = params(store, &imp.generics, &[e.value])
                .iter()
                .find(|p| !head_params.contains(p))
            {
                let name = imp.generics.get(fresh).map_or("_", |g| g.name.as_str());
                let implemented = if head.len() > 1 {
                    format!(
                        "the implementation of `{}` for `{shown_head}`",
                        reader.item(*interface).name
                    )
                } else {
                    format!("`{shown_head}`")
                };
                out.push((
                    imp.file,
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("the binding `{written}` names `{name}`, which {implemented} does not name"),
                        binding.span(),
                        "in a bound of this implementation",
                    )
                    .help(format!("fix it to a type `{shown_head}` names")),
                ));
            }
        }
        // the associated types it defines, then the trait's defaults it takes
        let defaults = sigs
            .traits
            .get(interface)
            .map(|tr| {
                tr.associated
                    .iter()
                    .filter(|a| !imp.associated.iter().any(|own| own.name == a.name))
                    .filter_map(|a| Some((a.value?, a.node, true)))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let own = imp
            .associated
            .iter()
            .filter_map(|a| Some((a.value?, a.node, false)));
        for (value, node, default) in own.chain(defaults) {
            let mut store = crate::ty::Types::new(&sigs.interner);
            let value = if default {
                store.subst(value, &head)
            } else {
                value
            };
            let Some(d) = definition(reader, imp, &mut store, value, &head, &shown_head) else {
                continue;
            };
            let at = if default {
                at
            } else {
                let decl = reader.node(imp.file, node);
                decl.children()
                    .find(|n| crate::items::is_type_node(n.kind()))
                    .map_or(decl.span(), |n| n.span())
            };
            let mut d = d;
            d.primary.span = at;
            if default {
                d = d
                    .note("the definition is the trait's default, which this implementation takes");
            }
            rejected.insert(*interface);
            out.push((imp.file, d));
        }
    }
    if (!sigs.pending_impls().is_empty() || !sigs.pending_traits().is_empty())
        && let Some((file, diag)) = blanket_cycle(reader, sigs, &mut rejected)
    {
        out.push((file, diag));
    }
    let (cycles, self_requiring) = acyclic(reader, sigs);
    out.extend(cycles);
    Founded {
        diags: out,
        rejected,
        self_requiring,
    }
}

/// Locate the written premise only on the error path. Two parameters
/// can request the same trait, so match both declaration identities.
fn parameter_bound_span(
    reader: &Reader<'_>,
    imp: &ImplSig,
    param: &Generic,
    interface: ItemId,
) -> Option<Span> {
    let file = imp.file;
    let matches = |node: proverb_syntax::Node<'_>| {
        node.child(K::PathType)
            .and_then(crate::items::last_segment)
            .and_then(|t| reader.def(file, t.index()))
            == Some(Def::Item(interface))
    };
    for &id in &param.bound_nodes {
        let node = reader.node(file, id);
        if matches(node) {
            return Some(Span::new(
                reader.node(file, param.decl).span().start,
                node.span().end,
            ));
        }
    }
    for pred in reader
        .node(file, imp.node)
        .child(K::WhereClause)?
        .children()
    {
        if pred.kind() == K::WherePred
            && matches!(crate::items::where_receiver(reader, file, pred),
                Some(Def::Local(local)) if local.decl == param.decl)
            && let Some(bounds) = pred.child(K::Bounds)
            && let Some(node) = bounds
                .children()
                .find(|n| n.kind() == K::Bound && matches(*n))
        {
            return Some(Span::new(pred.span().start, node.span().end));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn bound(
    reader: &Reader<'_>,
    sigs: &Sigs,
    imp: &ImplSig,
    b: &TraitApplication,
    head: &[Ty],
    head_params: &[usize],
    projected: bool,
    shown_head: &str,
    at: Span,
) -> Option<Diagnostic> {
    let store = &sigs.interner;
    let goal: Vec<Ty> = std::iter::once(b.receiver)
        .chain(b.arguments.iter().copied())
        .collect();
    let shown = show_goal(reader, sigs, &imp.generics, b);
    if let Some(&fresh) = params(store, &imp.generics, &goal)
        .iter()
        .find(|p| !head_params.contains(p))
    {
        let name = imp.generics.get(fresh).map_or("_", |g| g.name.as_str());
        return Some(
            Diagnostic::new(
                codes::UNFOUNDED_QUERY,
                format!("the bound `{shown}` names `{name}`, which the implemented type and trait do not name"),
                at,
                "in this implementation",
            )
            .help(format!("require the trait of a part of `{shown_head}`")),
        );
    }
    if projected || (matches!(store.kind(imp.self_ty), Kind::Param(_)) && b.receiver == imp.self_ty)
    {
        return None;
    }
    match below(store, &imp.generics, &goal, head) {
        Ok(()) => None,
        Err(_) if matches!(store.kind(imp.self_ty), Kind::Param(_)) => {
            let span = match store.kind(b.receiver) {
                Kind::Param(i) => imp
                    .generics
                    .get(i as usize)
                    .and_then(|p| parameter_bound_span(reader, imp, p, b.interface)),
                _ => None,
            };
            Some(Diagnostic::new(
                codes::UNFOUNDED_QUERY,
                format!("this blanket implementation can require bounds only on `{shown_head}`, the implemented parameter"),
                span.unwrap_or(at),
                format!("the bound `{shown}` is on a different type"),
            )
            .note("the implemented parameter has no smaller parts to search")
            .help(format!("remove `{shown}` or move it to code that needs it")))
        }
        Err(why) => {
            let message = match why {
                NotBelow::MoreOften(p) => {
                    let name = imp.generics.get(p).map_or("_", |g| g.name.as_str());
                    format!(
                        "the bound `{shown}` names `{name}` more often than `{shown_head}` does"
                    )
                }
                NotBelow::Size => {
                    format!("the bound `{shown}` is not smaller than `{shown_head}`")
                }
            };
            Some(
                Diagnostic::new(codes::UNFOUNDED_QUERY, message, at, "in this implementation")
                    .note(format!(
                        "an implementation for `{shown_head}` may require a trait only of smaller types, so that finding implementations ends"
                    ))
                    .help(format!("require the trait of a part of `{shown_head}`, such as one of its type parameters")),
            )
        }
    }
}

/// The first projection of an associated type definition against
/// `core.check.impl.founded.assoc`.
fn definition(
    reader: &Reader<'_>,
    imp: &ImplSig,
    store: &mut crate::ty::Types<'_>,
    value: Ty,
    head: &[Ty],
    shown_head: &str,
) -> Option<Diagnostic> {
    let generics = &imp.generics;
    let list = |store: &crate::ty::Types<'_>, l| {
        (0..store.len(l))
            .map(|i| store.at(l, i))
            .collect::<Vec<_>>()
    };
    match store.kind(value) {
        Kind::Associated(tr, member, l, _) => {
            let goal = list(store, l);
            let shown = crate::show_in(reader, store, generics, value);
            // a parameter that only a binding fixes stands for one
            let bound = fixed(store, imp);
            if goal.iter().any(|t| names_associated(store, *t))
                || params(store, generics, &goal)
                    .iter()
                    .any(|&p| bound.iter().any(|&(i, _)| i as usize == p))
            {
                return Some(
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("`{shown}` is an associated type of an associated type"),
                        Span::at(0),
                        "this definition",
                    )
                    .help("name the associated type of a part of the implemented type"),
                );
            }
            let _ = (tr, member);
            if below(store, generics, &goal, head).is_err()
                && !(matches!(store.kind(imp.self_ty), Kind::Param(_))
                    && goal.first() == Some(&imp.self_ty))
            {
                return Some(
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("the receiver of `{shown}` is not smaller than `{shown_head}`"),
                        Span::at(0),
                        "this definition",
                    )
                    .note(format!(
                        "an associated type of `{shown_head}` may name the associated types of smaller types only, so that working it out ends"
                    ))
                    .help("define it through a part of the implemented type, or write the type out"),
                );
            }
            None
        }
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => list(store, l)
            .into_iter()
            .find_map(|t| definition(reader, imp, store, t, head, shown_head)),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            definition(reader, imp, store, e, head, shown_head)
        }
        Kind::Arrow(a, b) => definition(reader, imp, store, a, head, shown_head)
            .or_else(|| definition(reader, imp, store, b, head, shown_head)),
        Kind::FnPtr(l, r, _) => list(store, l)
            .into_iter()
            .chain([r])
            .find_map(|t| definition(reader, imp, store, t, head, shown_head)),
        _ => None,
    }
}

/// `core.check.trait.acyclic`: the traits a trait requires, through its
/// supertraits and `where` clause, never lead back to it. The traits on a
/// cycle name each other, so all of them are still to go through if one is.
fn acyclic(reader: &Reader<'_>, sigs: &Sigs) -> (Vec<(FileId, Diagnostic)>, HashSet<ItemId>) {
    let ids = sigs.pending_traits();
    let index: std::collections::HashMap<ItemId, usize> =
        ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
    let edges: Vec<Vec<usize>> = ids
        .iter()
        .map(|id| {
            let mut e: Vec<usize> = sigs.traits[id]
                .bounds
                .iter()
                .filter_map(|b| index.get(&b.interface).copied())
                .collect();
            e.sort_unstable();
            e.dedup();
            e
        })
        .collect();
    let mut out = Vec::new();
    let mut cyclic = HashSet::new();
    let looping = proverb_work::graph::on_cycle(&edges);
    for (i, id) in ids.iter().enumerate() {
        // a path from the trait back to it, by breadth
        let Some(path) = looping[i].then(|| path_back(&edges, i)).flatten() else {
            continue;
        };
        cyclic.insert(*id);
        let tr = &sigs.traits[id];
        let name = |k: usize| reader.item(ids[k]).name.clone();
        let decl = reader.node(tr.file, tr.node);
        let at = decl.child(K::Ident).map_or(decl.span(), |n| n.span());
        let chain = path
            .iter()
            .map(|&k| format!("`{}`", name(k)))
            .collect::<Vec<_>>()
            .join(" requires ");
        out.push((
            tr.file,
            Diagnostic::new(
                codes::TRAIT_REQUIRES_ITSELF,
                format!("the trait `{}` requires itself", name(i)),
                at,
                "required again through its own requirements",
            )
            .note(chain)
            .help("remove one of these supertraits or `where` bounds"),
        ));
    }
    (out, cyclic)
}

/// The shortest path from `start` back to it, both ends included.
pub(crate) fn path_back(edges: &[Vec<usize>], start: usize) -> Option<Vec<usize>> {
    let mut from = vec![usize::MAX; edges.len()];
    let mut queue = std::collections::VecDeque::new();
    for &n in &edges[start] {
        if n == start {
            return Some(vec![start, start]);
        }
        if from[n] == usize::MAX {
            from[n] = start;
            queue.push_back(n);
        }
    }
    while let Some(n) = queue.pop_front() {
        for &m in &edges[n] {
            if m == start {
                let mut path = vec![start];
                let mut k = n;
                while k != start {
                    path.push(k);
                    k = from[k];
                }
                path.push(start);
                let last = path.len() - 1;
                path[1..last].reverse();
                return Some(path);
            }
            if from[m] == usize::MAX {
                from[m] = n;
                queue.push_back(m);
            }
        }
    }
    None
}

/// The bound `b` of a trait or of one of its associated types, for the
/// trait at `args`, its `Self` first. The receiver of an associated type's
/// bound is the member with no arguments for its own parameters, since the
/// bound holds at every one; here it is at `own` (`gen.assoc`).
pub(crate) fn bound_at(
    store: &mut crate::ty::Types<'_>,
    b: &TraitApplication,
    args: &[Ty],
    own: crate::ty::List,
) -> TraitApplication {
    // `own` stands in the scope that asks, so the trait's `args` are put in
    // first: they must not replace a parameter that `own` names.
    let receiver = store.subst(b.receiver, args);
    let receiver = match store.kind(receiver) {
        Kind::Associated(owner, token, parts, _) if store.len(own) > 0 => {
            store.mk(Kind::Associated(owner, token, parts, own))
        }
        _ => receiver,
    };
    TraitApplication {
        interface: b.interface,
        receiver,
        arguments: b.arguments.iter().map(|&t| store.subst(t, args)).collect(),
    }
}

/// Each requirement of an implementation's trait, its supertraits and the
/// bounds of its `where` clause, met where the implementation is declared
/// (`core.check.trait.acyclic`): by the implementation's own bounds and
/// what they require, or by other implementations.
pub(crate) fn requirements(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    let mut dependencies = Vec::new();
    // A changed requirement can return through unchanged witnesses.
    // Follow just their transitive closure, visiting each impl once.
    let mut todo = std::collections::VecDeque::from(sigs.pending_impls());
    let mut seen = HashSet::new();
    while let Some(i) = todo.pop_front() {
        if !seen.insert(i) {
            continue;
        }
        let start = dependencies.len();
        let _row = sigs.report_reads.note(Row::Impl(i));
        let imp = &sigs.impls[i];
        let mut report = |d| out.push(sigs.impl_diagnostic(reader, i, (imp.file, d)));
        let Some(app) = imp.application() else {
            continue;
        };
        let Some(tr) = sigs.traits.get(&app.interface) else {
            continue;
        };
        let mut requirements = tr
            .bounds
            .iter()
            .map(|r| (r, None))
            .chain(
                tr.associated
                    .iter()
                    .flat_map(|a| a.bounds.iter().map(move |r| (r, Some(a)))),
            )
            .peekable();
        // a bound of an associated type that fixes something is in
        // `requirements` itself
        if (requirements.peek().is_none() && tr.equalities.is_empty())
            || tr.generics.len() != app.arguments.len()
        {
            continue;
        }
        let mut store = crate::ty::Types::new(&sigs.interner);
        let head: Vec<Ty> = std::iter::once(app.receiver)
            .chain(app.arguments.iter().copied())
            .collect();
        let mut solver = Solver::new(sigs, Some(crate::items::ImplId(i as u32)));
        solver.assume(&mut store, &imp.bounds);
        // An associated bound has the projection as its receiver.
        // Substitution followed by normalization in the implementation's
        // scope checks its actual output, even if the trait is never used.
        for (r, member) in requirements {
            // a member with parameters of its own meets its bounds at any
            // arguments for them (`gen.assoc`): at the parameters themselves
            let own: Vec<Ty> = member
                .into_iter()
                .flat_map(|a| &a.indices)
                .map(|i| store.mk(Kind::LocalTerm(i.decl)))
                .collect();
            let own = store.mk_list(&own);
            let goal = bound_at(&mut store, r, &head, own);
            let before = dependencies.len();
            if sigs.invalid_associated_traits.contains(&goal.interface) {
                continue;
            }
            if solver.requirement(reader, &mut store, &goal, &mut |_, evidence| {
                if member.is_none() {
                    let mut todo = vec![evidence];
                    while let Some(ev) = todo.pop() {
                        use crate::check::CallImpl;
                        match ev {
                            CallImpl::Impl { id, nested, .. } => {
                                dependencies.push((i, id.0 as usize, true));
                                todo.extend(nested);
                            }
                            CallImpl::Builtin { nested, .. } => todo.extend(nested),
                            CallImpl::Bound(_) => {}
                        }
                    }
                }
                true
            }) {
                // the implementations that meet it ask nothing of this one's
                // parameters that it does not ask itself (`gen.any.closed`)
                if let Some(met) = solver.evidence(&mut store, &goal)
                    && let Some(unclosed) = unclosed_parameter(sigs, &store, imp, &met)
                {
                    let (param, by, other) = unclosed;
                    let trait_name = &reader.item(app.interface).name;
                    let goal = solver.normal(&mut store, &goal);
                    let shown = show_goal_in(reader, &store, &imp.generics, &goal);
                    report(
                        Diagnostic::new(
                            codes::GENERIC_REQUIREMENT,
                            format!("this implementation of `{trait_name}` needs `{shown}`, which only an implementation with `Closed` parameters gives"),
                            header(reader, imp.file, imp.node),
                            format!("`{param}` is not bounded `Closed` here"),
                        )
                        .note(format!("the implementation of `{}` that meets it bounds `{by}` `Closed`", reader.item(other).name))
                        .help(format!("bound `{param}` by `Closed` on this implementation too")),
                    );
                }
                continue;
            }
            dependencies.truncate(before);
            let trait_name = &reader.item(app.interface).name;
            let gave_up = solver.endless;
            let goal = solver.normal(&mut store, &goal);
            let shown = show_goal_in(reader, &store, &imp.generics, &goal);
            if gave_up {
                let at = header(reader, imp.file, imp.node);
                report(endless(&format!("`{shown}`"), at));
                continue;
            }
            // A failed producer stops the entire declaration batch. Absence
            // of a requested header is then a consequence of that diagnostic.
            // Never supply solver evidence for an unpublished implementation.
            if let Kind::Adt(subject, _) = store.kind(goal.receiver)
                && sigs.unpublished_trait(subject, goal.interface)
            {
                continue;
            }
            let written = show_goal(reader, sigs, &tr_scope(tr), r);
            let mut note =
                format!("`{trait_name}` requires `{written}` of every type that implements it");
            if let Some(premise) = blanket_premise(
                reader,
                sigs,
                &mut store,
                &imp.generics,
                Some(crate::items::ImplId(i as u32)),
                &goal,
                |store, b| solver.requirement(reader, store, b, &mut |_, _| true),
            ) {
                note.push_str(&format!(
                    ". The implementation of `{shown}` requires `{premise}`"
                ));
            }
            report(Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("this implementation of `{trait_name}` needs `{shown}`, which no bound or implementation gives"),
                    header(reader, imp.file, imp.node),
                    "the requirement is not met here",
                )
                .note(note)
                .help("implement that trait for the type, or bound the implementation's type parameters so that it holds"),
            );
        }
        // what the trait's bounds fix, `trait A: B<N = U>`, holds of the
        // implemented type: by its implementations or its own bounds
        let own = Some(crate::items::ImplId(i as u32));
        for e in tr.equalities.iter().chain(&tr.associated_equalities) {
            let projection = store.subst(e.projection, &head);
            let value = store.subst(e.value, &head);
            let fixed = |store: &mut crate::ty::Types<'_>, t: Ty| {
                let t = crate::projection::direct(sigs, store, own, t);
                imp.equalities
                    .iter()
                    .find(|q| q.projection == t)
                    .map_or(t, |q| q.value)
            };
            let (is, wanted) = (fixed(&mut store, projection), fixed(&mut store, value));
            if is == wanted {
                continue;
            }
            let trait_name = &reader.item(app.interface).name;
            let show = |t| crate::show_in(reader, &store, &imp.generics, t);
            let binding = reader.node(e.file, e.node);
            let written = binding.text(reader.text(e.file));
            let message = if matches!(store.kind(is), Kind::Associated(..)) {
                format!(
                    "this implementation of `{trait_name}` needs `{}` to be `{}`, which is not known here",
                    show(projection),
                    show(wanted)
                )
            } else {
                format!(
                    "this implementation of `{trait_name}` needs `{}` to be `{}`, and it is `{}`",
                    show(projection),
                    show(wanted),
                    show(is)
                )
            };
            report(
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    message,
                    header(reader, imp.file, imp.node),
                    "the requirement is not met here",
                )
                .note(format!(
                    "`{trait_name}` requires `{written}` of every type that implements it"
                ))
                .help("define the associated type as the trait requires"),
            );
        }
        todo.extend(dependencies[start..].iter().map(|edge| edge.1));
    }
    if let Some(mut path) = proverb_work::graph::marked_cycle(&dependencies) {
        // Present the cycle from its first declaration even when the
        // edit made us enter it through another witness.
        let start = path
            .iter()
            .enumerate()
            .min_by_key(|&(_, &edge)| {
                let imp = &sigs.impls[dependencies[edge].0];
                (imp.file.0, imp.node)
            })
            .expect("a cycle has an edge")
            .0;
        path.rotate_left(start);
        let index = dependencies[path[0]].0;
        let imp = &sigs.impls[index];
        let names = std::iter::once(index)
            .chain(path.iter().map(|&k| dependencies[k].1))
            .filter_map(|i| {
                sigs.impls[i]
                    .interface
                    .as_ref()
                    .map(|(_, name)| format!("`{name}`"))
            })
            .collect::<Vec<_>>()
            .join(" requires ");
        out.push((
            imp.file,
            Diagnostic::new(
                codes::TRAIT_REQUIRES_ITSELF,
                "a cycle of implementations supplies its own requirement",
                header(reader, imp.file, imp.node),
                "this requirement needs independent evidence",
            )
            .note(names)
            .help("provide an independent implementation for one of the requirements"),
        ));
    }
    out
}

/// The parameters in scope in a trait's declaration: `Self`, then its own.
fn tr_scope(tr: &crate::items::TraitSig) -> Vec<Generic> {
    std::iter::once(crate::items::self_generic(tr.local))
        .chain(tr.generics.iter().cloned())
        .collect()
}

/// Whether a requirement holds, by a single lookup per step: an assumed
/// bound, or the implementation whose head matches with its own bounds
/// holding in turn. The form rules make every chain of steps end.
struct Solver<'s> {
    sigs: &'s Sigs,
    /// the implementation being checked: it never gives its own trait's
    /// requirements
    own: Option<crate::items::ImplId>,
    /// what the bounds of the scope fix (`I: Iterator<Item = u32>`)
    fixed: &'s [crate::items::Equality],
    /// the scope's generic parameters, where a value of an unmarked one is
    /// to end: any code may let it go (`types.class.discard.param`)
    generics: &'s [crate::items::Generic],
    assumed: Vec<TraitApplication>,
    /// whether the requirement being met lies at or under a projected bound,
    /// where the search counts what it follows
    /// (`core.check.impl.founded.limit`)
    counting: bool,
    /// how many bounds, from the first projected one, it lies under
    depth: u32,
    /// the bounds counted since the search began
    spent: u32,
    /// A failed declaration batch withheld a prerequisite of this search.
    unpublished: bool,
    /// the search was given up: it went past a limit
    endless: bool,
    /// The requirements met while counting, each with what met it, the
    /// bounds that took and the most that lay one under another. `None`
    /// while one is being met, so one that needs itself is seen.
    counted: HashMap<TraitApplication, Option<Met>>,
}

/// What met a requirement, the bounds followed under it, and the most of
/// them that lay one under another.
type Met = (Option<crate::check::CallImpl>, u32, u32);

/// More requirements than this many a declaration never assumes, unless
/// its traits require one another without end, which is reported.
const ASSUMED_LIMIT: usize = 256;

impl<'s> Solver<'s> {
    fn new(sigs: &'s Sigs, own: Option<crate::items::ImplId>) -> Self {
        Self {
            sigs,
            own,
            fixed: &[],
            generics: &[],
            assumed: Vec::new(),
            counting: false,
            depth: 0,
            spent: 0,
            unpublished: false,
            endless: false,
            counted: HashMap::new(),
        }
    }

    /// Count `bounds` more, the deepest `height` under the requirement
    /// being met, and whether the limits still hold.
    fn spend(&mut self, bounds: u32, height: u32) -> bool {
        self.spent = self.spent.saturating_add(bounds);
        self.endless |= self.spent > BOUND_LIMIT || self.depth.saturating_add(height) > DEPTH_LIMIT;
        !self.endless
    }

    /// `t` with each associated type replaced by the value the
    /// implementation whose head matches gives it. Whether that
    /// implementation's own bounds hold is a separate requirement.
    fn resolve(&self, store: &mut crate::ty::Types<'_>, t: Ty, depth: u32) -> Ty {
        let t = crate::projection::direct(self.sigs, store, self.own, t);
        if depth > DEPTH_LIMIT || !names_associated(store, t) {
            return t;
        }
        let each = |store: &mut crate::ty::Types<'_>, l| {
            let ts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
            let ts: Vec<Ty> = ts
                .into_iter()
                .map(|t| self.resolve(store, t, depth + 1))
                .collect();
            store.mk_list(&ts)
        };
        let kind = match store.kind(t) {
            // one with logical arguments of its own is left to Core, which
            // puts them in for the definition's parameters
            Kind::Associated(owner, token, l, own) if store.len(own) != 0 => {
                Kind::Associated(owner, token, each(store, l), own)
            }
            Kind::Associated(owner, token, l, own) => {
                let l = each(store, l);
                let parts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
                match self.output(store, owner, token, &parts, depth) {
                    Some(value) => return self.resolve(store, value, depth + 1),
                    // what a type needs that any code may let go
                    None if self.drops_freely(store, owner, &parts) => {
                        Kind::Tuple(store.mk_list(&[]))
                    }
                    None => Kind::Associated(owner, token, l, own),
                }
            }
            Kind::Tuple(l) => Kind::Tuple(each(store, l)),
            Kind::Adt(id, l) => Kind::Adt(id, each(store, l)),
            Kind::Std(id, l) => Kind::Std(id, each(store, l)),
            Kind::Array(e, n) => Kind::Array(self.resolve(store, e, depth + 1), n),
            Kind::Slice(e) => Kind::Slice(self.resolve(store, e, depth + 1)),
            Kind::Lent(e, m) => Kind::Lent(self.resolve(store, e, depth + 1), m),
            Kind::FnPtr(l, r, m) => {
                let l = each(store, l);
                Kind::FnPtr(l, self.resolve(store, r, depth + 1), m)
            }
            _ => return t,
        };
        let t = store.mk(kind);
        let fixed = self.fixed.iter().find(|e| e.projection == t);
        fixed.map_or(t, |e| e.value)
    }

    /// Whether `parts` applies `Drop` to a type that is `Discard`: with no
    /// `drop` of its own, the compiler supplies one that asks nothing
    /// (`values.drop.discard`).
    fn drops_freely(
        &self,
        store: &mut crate::ty::Types<'_>,
        interface: ItemId,
        parts: &[Ty],
    ) -> bool {
        Some(interface) == self.sigs.drop_trait
            && (parts.first()).is_some_and(|&t| match store.kind(t) {
                Kind::Param(i) => (self.generics.get(i as usize)).is_some_and(|g| !g.maybe_linear),
                Kind::Associated(..) => false,
                _ => ending(store, self.sigs, &self.assumed, t) == Some(Ending::Free),
            })
    }

    /// The value the implementation whose head matches gives an associated
    /// type of the trait `owner` at `parts`.
    fn output(
        &self,
        store: &mut crate::ty::Types<'_>,
        owner: ItemId,
        token: u32,
        parts: &[Ty],
        depth: u32,
    ) -> Option<Ty> {
        if self.sigs.invalid_associated_traits.contains(&owner) {
            return None;
        }
        let name = &self
            .sigs
            .traits
            .get(&owner)?
            .associated
            .iter()
            .find(|a| a.token == token)?
            .name;
        let receiver = store.kind(*parts.first()?);
        for id in self.sigs.impls_of_trait.get(&owner)?.matching(receiver) {
            let imp = &self.sigs.impls[id.0 as usize];
            if let Some(subst) = self.instance(store, imp, parts, depth) {
                return imp
                    .associated_value(name)
                    .map(|value| store.subst(value, &subst));
            }
        }
        None
    }

    /// The arguments at which the head of `imp` is `actual`, a parameter
    /// that only a binding fixes at the associated type it stands for.
    fn instance(
        &self,
        store: &mut crate::ty::Types<'_>,
        imp: &ImplSig,
        actual: &[Ty],
        depth: u32,
    ) -> Option<Vec<Ty>> {
        let app = imp.application()?;
        // Selection uses the ordinary arguments. Evidence for a fully
        // applied bound must also agree at every logical position.
        let args = if actual.len() > app.arguments.len() + 1 {
            let tr = self.sigs.traits.get(&app.interface)?;
            ordered_arguments(tr, &app.arguments, &imp.interface_indices)
                .collect::<Option<Vec<_>>>()?
        } else {
            app.arguments
        };
        if args.len() + 1 != actual.len() {
            return None;
        }
        let mut subst: Vec<Option<Ty>> = vec![None; imp.generics.len()];
        if !std::iter::once(app.receiver)
            .chain(args)
            .zip(actual)
            .all(|(p, &a)| matches(store, p, a, &mut subst))
        {
            return None;
        }
        let unknown = store.mk(Kind::Unknown);
        for (i, projection) in fixed(store, imp) {
            let known: Vec<Ty> = subst.iter().map(|t| t.unwrap_or(unknown)).collect();
            let projection = store.subst(projection, &known);
            subst[i as usize] = Some(self.resolve(store, projection, depth + 1));
        }
        subst
            .into_iter()
            .zip(&imp.generics)
            .map(|(t, g)| t.or((g.kind != GenericKind::Type).then_some(unknown)))
            .collect()
    }

    /// Assume `bounds`, and what each one's trait requires, in turn.
    fn assume(&mut self, store: &mut crate::ty::Types<'_>, bounds: &[TraitApplication]) {
        let mut todo: Vec<TraitApplication> = bounds.to_vec();
        while let Some(b) = todo.pop() {
            if self.assumed.contains(&b) || self.assumed.len() > ASSUMED_LIMIT {
                continue;
            }
            if let Some(tr) = self.sigs.traits.get(&b.interface) {
                let args: Vec<Ty> = std::iter::once(b.receiver)
                    .chain(b.arguments.iter().copied())
                    .collect();
                for r in &tr.bounds {
                    todo.push(TraitApplication {
                        interface: r.interface,
                        receiver: store.subst(r.receiver, &args),
                        arguments: r.arguments.iter().map(|t| store.subst(*t, &args)).collect(),
                    });
                }
            }
            let b = self.normal(store, &b);
            self.assumed.push(b);
        }
    }

    fn normal(&self, store: &mut crate::ty::Types<'_>, g: &TraitApplication) -> TraitApplication {
        TraitApplication {
            interface: g.interface,
            receiver: self.resolve(store, g.receiver, 0),
            arguments: g
                .arguments
                .iter()
                .map(|t| self.resolve(store, *t, 0))
                .collect(),
        }
    }

    fn requirement(
        &mut self,
        reader: &Reader<'_>,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
        validate: &mut impl FnMut(&crate::ty::Types<'_>, crate::check::CallImpl) -> bool,
    ) -> bool {
        // A `Merged` is `Fungible` as a tuple is: its implementation asks
        // nothing beyond that of its sides.
        if !self.sigs.merged(store.kind(goal.receiver))
            && let Some(evidence) = self.evidence(store, goal)
        {
            return validate(store, evidence);
        }
        // Compiler-provided permissions have no source impl to select.
        if !goal.arguments.is_empty() || !reader.is_lang(goal.interface, "fungible") {
            return false;
        }
        // The parts keep the spelling that the function's bounds use.
        let written = store.kind(goal.receiver);
        let goal = match written {
            Kind::Tuple(_) => goal.clone(),
            _ if self.sigs.merged(written) => goal.clone(),
            _ => self.normal(store, goal),
        };
        let kind = store.kind(goal.receiver);
        match kind {
            Kind::Proof => true,
            // a side of a `Merged` can be a tuple, as an entry can
            Kind::Tuple(parts) | Kind::Adt(_, parts)
                if matches!(kind, Kind::Tuple(_)) || self.sigs.merged(kind) =>
            {
                (0..store.len(parts)).all(|i| {
                    let receiver = store.at(parts, i);
                    self.requirement(
                        reader,
                        store,
                        &TraitApplication {
                            receiver,
                            ..goal.clone()
                        },
                        validate,
                    )
                })
            }
            _ => false,
        }
    }

    // Follow only the projections in the requested type. Eagerly extending
    // assumptions would diverge on a declaration like `type Next: Chain`.
    fn assumed_bound(&self, store: &mut crate::ty::Types<'_>, goal: &TraitApplication) -> bool {
        if self.assumed.contains(goal) {
            return true;
        }
        let Kind::Associated(owner, token, parts, own) = store.kind(goal.receiver) else {
            return false;
        };
        let Some(member) = self
            .sigs
            .traits
            .get(&owner)
            .and_then(|tr| tr.associated.iter().find(|a| a.token == token))
        else {
            return false;
        };
        let args: Vec<_> = (0..store.len(parts)).map(|i| store.at(parts, i)).collect();
        let Some((&receiver, arguments)) = args.split_first() else {
            return false;
        };
        let parent = TraitApplication {
            interface: owner,
            receiver,
            arguments: arguments.to_vec(),
        };
        self.assumed_bound(store, &parent)
            && member.bounds.iter().any(|b| {
                b.interface == goal.interface && {
                    let bound = bound_at(store, b, &args, own);
                    self.normal(store, &bound) == *goal
                }
            })
    }

    /// What meets `goal`: an assumed bound (or the model every type has),
    /// or the implementation whose head matches, at the arguments the
    /// match finds, with what meets its own bounds in turn.
    fn evidence(
        &mut self,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
    ) -> Option<crate::check::CallImpl> {
        self.unpublished = false;
        (self.spent, self.endless) = (0, false);
        self.meet(store, goal).0
    }

    fn meet(&mut self, store: &mut crate::ty::Types<'_>, goal: &TraitApplication) -> Met {
        if self.endless
            || self
                .sigs
                .invalid_associated_traits
                .contains(&goal.interface)
        {
            return (None, 0, 0);
        }
        let goal = self.normal(store, goal);
        // every type has a model (`types.logical.model.structural`)
        if self.sigs.met_by_every(goal.interface) || self.assumed_bound(store, &goal) {
            return (Some(crate::check::CallImpl::Bound(goal)), 0, 0);
        }
        // `Typed` by the type's structure, its parameters by their bounds
        // (`logic.typeid`)
        if Some(goal.interface) == self.sigs.typed_trait {
            let met = self
                .sigs
                .typed_parts(store, goal.receiver)
                .is_some_and(|parts| {
                    parts.into_iter().all(|t| {
                        let part = TraitApplication {
                            interface: goal.interface,
                            receiver: t,
                            arguments: vec![],
                        };
                        self.assumed_bound(store, &part)
                    })
                });
            return (met.then_some(crate::check::CallImpl::Bound(goal)), 0, 0);
        }
        if self.drops_freely(store, goal.interface, &[goal.receiver])
            && !matches!(store.kind(goal.receiver), Kind::Adt(id, _) if self.sigs.drop_impl(id).is_some())
        {
            let nested = vec![];
            return (Some(crate::check::CallImpl::Builtin { goal, nested }), 0, 0);
        }
        if !self.counting {
            return self.by_implementation(store, &goal);
        }
        match self.counted.get(&goal) {
            Some(Some(met)) => {
                let met = met.clone();
                if !self.spend(met.1, met.2) {
                    return (None, 0, 0);
                }
                return met;
            }
            Some(None) => {
                self.endless = true;
                return (None, 0, 0);
            }
            None => {}
        }
        let mut left = SIZE_LIMIT;
        if !std::iter::once(&goal.receiver)
            .chain(&goal.arguments)
            .all(|&t| fits(store, t, &mut left))
        {
            self.endless = true;
            return (None, 0, 0);
        }
        self.counted.insert(goal.clone(), None);
        let met = self.by_implementation(store, &goal);
        if self.endless {
            self.counted.remove(&goal);
        } else {
            self.counted.insert(goal, Some(met.clone()));
        }
        met
    }

    fn by_implementation(
        &mut self,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
    ) -> Met {
        let actual: Vec<Ty> = std::iter::once(goal.receiver)
            .chain(goal.arguments.iter().copied())
            .collect();
        let sigs = self.sigs;
        let receiver = store.kind(goal.receiver);
        for id in sigs
            .impls_of_trait
            .get(&goal.interface)
            .into_iter()
            .flat_map(|all| all.matching(receiver))
        {
            let imp = &sigs.impls[id.0 as usize];
            let Some(args) = self.instance(store, imp, &actual, 0) else {
                continue;
            };
            let projected = projected_bounds(store, imp, &fixed(store, imp));
            let (mut nested, mut all, mut height) = (Vec::new(), 0u32, 0);
            for (i, b) in imp.bounds.iter().enumerate() {
                let bound = TraitApplication {
                    interface: b.interface,
                    receiver: store.subst(b.receiver, &args),
                    arguments: b.arguments.iter().map(|t| store.subst(*t, &args)).collect(),
                };
                let outer = (self.counting, self.depth);
                self.counting |= projected.contains(&i);
                if self.counting {
                    self.depth += 1;
                    self.spend(1, 0);
                }
                let (met, under, deepest) = self.meet(store, &bound);
                (self.counting, self.depth) = outer;
                all = all.saturating_add(under).saturating_add(1);
                height = height.max(deepest + 1);
                match met {
                    Some(met) => nested.push(met),
                    None => break,
                }
            }
            if nested.len() == imp.bounds.len() {
                let mut args = args;
                if !projected.is_empty() {
                    for projection in crate::items::impl_projected(sigs, imp) {
                        let value = store.subst(projection, &args[..imp.generics.len()]);
                        args.push(self.resolve(store, value, 0));
                    }
                }
                return (
                    Some(crate::check::CallImpl::Impl { id, args, nested }),
                    all,
                    height,
                );
            }
            if self.endless {
                break;
            }
        }
        // Record the failed prerequisite for diagnostics only. In particular,
        // a relation on a projected model may depend on a component's trait.
        if goal.arguments.is_empty()
            && let Kind::Adt(subject, _) = receiver
            && sigs.unpublished_trait(subject, goal.interface)
        {
            self.unpublished = true;
        }
        (None, 0, 0)
    }
}

/// Whether a type has no more than `left` parts, which it takes from it.
fn fits(store: &impl Store, t: Ty, left: &mut usize) -> bool {
    let Some(rest) = left.checked_sub(1) else {
        return false;
    };
    *left = rest;
    let each = |l, left: &mut usize| (0..store.len(l)).all(|i| fits(store, store.at(l, i), left));
    match store.kind(t) {
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => {
            each(l, left)
        }
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => fits(store, e, left),
        Kind::FnPtr(l, r, _) => each(l, left) && fits(store, r, left),
        _ => true,
    }
}

/// Look up a contract entry in the signature environment. Use the same
/// intrinsic evidence for tuples, proofs and roots as at an impl header.
pub(crate) fn contract_requirement(
    reader: &Reader<'_>,
    sigs: &Sigs,
    scope: &crate::items::FnSig,
    goal: &TraitApplication,
) -> bool {
    let mut store = crate::ty::Types::new(&sigs.interner);
    requirement_in(reader, sigs, &mut store, scope, goal)
}

/// `contract_requirement` for a goal whose types are in `store`.
pub(crate) fn requirement_in(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    scope: &crate::items::FnSig,
    goal: &TraitApplication,
) -> bool {
    let mut solver = Solver::new(sigs, scope.owner);
    solver.fixed = &scope.equalities;
    solver.assume(store, &scope.bounds);
    solver.requirement(reader, store, goal, &mut |store, root| {
        crate::queries::contract_classes(reader, sigs, store, scope, root)
    })
}

/// Explain a failed blanket selection with the unsatisfied premise
/// instantiated at the call. This runs only when reporting an error.
pub(crate) fn missing_premise(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    scope: &crate::items::FnSig,
    goal: &TraitApplication,
) -> Option<String> {
    blanket_premise(
        reader,
        sigs,
        store,
        &scope.generics,
        scope.owner,
        goal,
        |store, b| requirement_in(reader, sigs, store, scope, b),
    )
}

fn blanket_premise(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    generics: &[Generic],
    owner: Option<crate::items::ImplId>,
    goal: &TraitApplication,
    mut holds: impl FnMut(&mut crate::ty::Types<'_>, &TraitApplication) -> bool,
) -> Option<String> {
    let actual: Vec<_> = std::iter::once(goal.receiver)
        .chain(goal.arguments.iter().copied())
        .collect();
    let solver = Solver::new(sigs, owner);
    for id in sigs
        .impls_of_trait
        .get(&goal.interface)?
        .matching(store.kind(goal.receiver))
    {
        let imp = &sigs.impls[id.0 as usize];
        if !matches!(store.kind(imp.self_ty), Kind::Param(_)) {
            continue;
        }
        let Some(args) = solver.instance(store, imp, &actual, 0) else {
            continue;
        };
        for b in &imp.bounds {
            let empty = store.mk_list(&[]);
            let b = bound_at(store, b, &args, empty);
            if !holds(store, &b) {
                return Some(show_goal_in(reader, store, generics, &b));
            }
        }
    }
    None
}
pub(crate) enum RelationFailure {
    Missing,
    Unpublished,
}

/// Logical relations can have structural models as receivers. Resolve
/// those by the same rules as the trait's model requirements.
pub(crate) fn relation_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    scope: &crate::items::FnSig,
    goal: &TraitApplication,
) -> Result<crate::check::CallImpl, RelationFailure> {
    let mut solver = Solver::new(sigs, scope.owner);
    solver.assume(store, &scope.bounds);
    if let Some(found) = solver.evidence(store, goal) {
        return Ok(found);
    }
    if solver.unpublished && !solver.endless {
        return Err(RelationFailure::Unpublished);
    }
    // A missing prerequisite of the enclosing implementation is reported
    // once at its header by requirements(), even if its contract uses it.
    let id = scope.owner.ok_or(RelationFailure::Missing)?;
    let owner = sigs.impls[id.0 as usize]
        .application()
        .ok_or(RelationFailure::Missing)?;
    solver.assume(store, &[owner]);
    let goal = solver.normal(store, goal);
    solver
        .assumed
        .contains(&goal)
        .then_some(crate::check::CallImpl::Bound(goal))
        .ok_or(RelationFailure::Missing)
}

/// A trait's parameters are its receiver then its own, of which an
/// application names only the types: a logical index is a hole of
/// unknown type, since types never match on one (`TraitSig::generics`).
pub(crate) fn trait_head(
    store: &mut crate::ty::Types<'_>,
    t: &crate::items::TraitSig,
    receiver: Ty,
    arguments: &[Ty],
) -> Vec<Ty> {
    std::iter::once(receiver)
        .chain(
            ordered_arguments(t, arguments, &[])
                .map(|arg| arg.unwrap_or_else(|| store.mk(Kind::Unknown))),
        )
        .collect()
}

// The implementation stores types and indices separately. Substitution
// and matching both use the declaration order, including interleaved indices.
fn ordered_arguments<'a>(
    t: &'a crate::items::TraitSig,
    arguments: &'a [Ty],
    indices: &'a [Ty],
) -> impl Iterator<Item = Option<Ty>> + 'a {
    let mut types = arguments.iter().copied();
    let mut indices = indices.iter().copied();
    t.generics.iter().map(move |g| match g.kind {
        GenericKind::Logical => indices.next(),
        _ => types.next(),
    })
}

/// A bound names all of a trait's parameters; its application keeps
/// the types.
pub(crate) fn trait_types(t: &crate::items::TraitSig, arguments: Vec<Ty>) -> Vec<Ty> {
    if arguments.len() != t.generics.len() {
        return arguments;
    }
    arguments
        .into_iter()
        .zip(&t.generics)
        .filter_map(|(a, g)| (g.kind != GenericKind::Logical).then_some(a))
        .collect()
}

/// What meets each `where` bound of the trait an implementation
/// implements (a bound whose receiver is not one of the trait's
/// parameters), at the implementation's type and arguments, in the trait's
/// order: an implementation found by its head, or a bound of the
/// implementation (or the model every type has). `None` for one not met;
/// that is reported once per package (`requirements`). The types are in
/// `store`.
pub(crate) fn where_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
) -> Vec<Option<crate::check::CallImpl>> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let Some(tr) = sigs.traits.get(&app.interface) else {
        return Vec::new();
    };
    let head = trait_head(store, tr, app.receiver, &app.arguments);
    let mut solver = Solver::new(sigs, Some(id));
    solver.assume(store, &imp.bounds);
    let wheres: Vec<&TraitApplication> = tr
        .bounds
        .iter()
        .filter(|r| !matches!(store.kind(r.receiver), Kind::Param(_)))
        .collect();
    wheres
        .into_iter()
        .map(|r| {
            let goal = TraitApplication {
                interface: r.interface,
                receiver: store.subst(r.receiver, &head),
                arguments: r.arguments.iter().map(|t| store.subst(*t, &head)).collect(),
            };
            solver.evidence(store, &goal)
        })
        .collect()
}

/// Bounds on the trait arguments (excluding Self), in declaration order.
/// The caller needs the dictionaries even for a closed implementation:
/// substituting the argument type alone leaves its logical members free.
pub(crate) fn argument_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
) -> Vec<Vec<AssocMet>> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return vec![];
    };
    let Some(tr) = sigs.traits.get(&app.interface) else {
        return vec![];
    };
    let head: Vec<_> = std::iter::once(app.receiver)
        .chain(
            ordered_arguments(tr, &app.arguments, &imp.interface_indices)
                .map(|arg| arg.unwrap_or_else(|| store.mk(Kind::Unknown))),
        )
        .collect();
    let mut solver = Solver::new(sigs, Some(id));
    solver.assume(store, &imp.bounds);
    let mut out = vec![];
    for (j, g) in tr.generics.iter().enumerate() {
        if g.kind == GenericKind::Logical {
            continue;
        }
        let mut met = vec![];
        for r in &tr.bounds {
            if !matches!(store.kind(r.receiver), Kind::Param(k) if k as usize == j+1) {
                continue;
            }
            let goal = TraitApplication {
                interface: r.interface,
                receiver: head[j + 1],
                arguments: r.arguments.iter().map(|t| store.subst(*t, &head)).collect(),
            };
            met.push((r.interface, solver.evidence(store, &goal)));
        }
        out.push(met);
    }
    if out.iter().all(Vec::is_empty) {
        out.clear();
    }
    out
}

/// A bound's trait and what meets it, `None` where it is not met.
pub(crate) type AssocMet = (ItemId, Option<crate::check::CallImpl>);

/// What meets each bound the trait an implementation implements declares
/// on each of its associated types, at the type the implementation gives
/// it, under its bounds: the implementation carries that evidence
/// (`core.check.evidence`). Each associated type with bounds, in the
/// trait's order, with each bound's trait and evidence, `None` where it is
/// not met.
pub(crate) fn assoc_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
) -> Vec<(String, Vec<AssocMet>)> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let Some(tr) = sigs.traits.get(&app.interface) else {
        return Vec::new();
    };
    let head: Vec<Ty> = std::iter::once(app.receiver)
        .chain(app.arguments.iter().copied())
        .collect();
    let mut solver = Solver::new(sigs, Some(id));
    solver.assume(store, &imp.bounds);
    let mut out = vec![];
    for a in &tr.associated {
        if a.bounds.is_empty() || a.logical {
            continue;
        }
        // one with its own logical parameters is met at each of them
        let own = imp.associated.iter().find(|v| v.name == a.name);
        let value = own.and_then(|v| v.indexed_value);
        let Some(value) = value.or_else(|| imp.associated_value(&a.name)) else {
            continue;
        };
        let met = a
            .bounds
            .iter()
            .map(|r| {
                let goal = TraitApplication {
                    interface: r.interface,
                    receiver: value,
                    arguments: r.arguments.iter().map(|t| store.subst(*t, &head)).collect(),
                };
                (r.interface, solver.evidence(store, &goal))
            })
            .collect();
        out.push((a.name.clone(), met));
    }
    out
}

/// What meets each bound of the struct or enum `item`'s type parameters
/// at the arguments `args`, one per bound, in the order of the parameters
/// and then of the bounds on each, under the bounds `assumed` of the
/// declaration whose type it is, and never by `own`, the implementation
/// that declaration is part of: a bounded type instance carries that
/// evidence (`core.check.instance`, `core.check.evidence`). `None` where a
/// bound is not met.
pub(crate) fn instance_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    own: Option<crate::items::ImplId>,
    assumed: &[TraitApplication],
    item: ItemId,
    args: &[Ty],
) -> Vec<Option<crate::check::CallImpl>> {
    let Some(adt) = sigs.adts.get(&item) else {
        return Vec::new();
    };
    let mut solver = Solver::new(sigs, own);
    solver.assume(store, assumed);
    let mut out = vec![];
    for i in 0..adt.generics.len() {
        for b in &adt.bounds {
            if !matches!(store.kind(b.receiver), Kind::Param(j) if j as usize == i) {
                continue;
            }
            let goal = TraitApplication {
                interface: b.interface,
                receiver: store.subst(b.receiver, args),
                arguments: b.arguments.iter().map(|t| store.subst(*t, args)).collect(),
            };
            // De Bruijn variables name a binder of the enclosing Any, outside
            // this function's assumptions. Retain the required application.
            // Elaboration must find its path in that specific binder's bounds.
            let met = solver.evidence(store, &goal).or_else(|| {
                matches!(store.kind(goal.receiver), Kind::BoundVar(..))
                    .then_some(crate::check::CallImpl::Bound(goal))
            });
            out.push(met);
        }
    }
    out
}

/// The type the projection `t` is by the implementations whose heads it
/// matches, where it depends on no parameter and what is found names no
/// associated type.
pub(crate) fn closed_projection(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    own: Option<crate::items::ImplId>,
    t: Ty,
) -> Option<Ty> {
    let found = Solver::new(sigs, own).resolve(store, t, 0);
    (!names_associated(store, found)).then_some(found)
}

/// The type the projection `t` is by the implementations whose heads it
/// matches, which may name associated types of a parameter.
pub(crate) fn own_projection(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    own: Option<crate::items::ImplId>,
    t: Ty,
) -> Ty {
    Solver::new(sigs, own).resolve(store, t, 0)
}

/// The `drop` that ends a value: the type, what meets `Drop` for it, and
/// what it gives `Needs`, `NeedsMut` and `Gives`.
pub(crate) struct DropFound {
    pub ty: Ty,
    pub by: crate::check::CallImpl,
    pub lists: [Ty; 3],
}

/// The `drop` of each of `types`, or of the parts of one that has none of its
/// own, where it borrows or gives something (`values.drop.call`), under the
/// bounds `assumed` and the associated types that `equalities` fix. After
/// them, the types with a `drop` that does not hold of them
/// (`values.drop.param`).
pub(crate) fn drops_called(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    generics: &[crate::items::Generic],
    assumed: &[TraitApplication],
    equalities: &[crate::items::Equality],
    mut types: Vec<Ty>,
) -> (Vec<DropFound>, Vec<Ty>) {
    let none = (Vec::new(), Vec::new());
    let Some(interface) = sigs.drop_trait else {
        return none;
    };
    let members = ["Needs", "NeedsMut", "Gives"].map(|name| {
        let declared = &sigs.traits.get(&interface)?.associated;
        declared.iter().find(|a| a.name == name).map(|a| a.token)
    });
    let [Some(needs), Some(needs_mut), Some(gives)] = members else {
        return none;
    };
    // the implementation that declares a `drop` holds in its body too: a value
    // of a type that contains itself may end there
    let mut solver = Solver::new(sigs, None);
    solver.fixed = equalities;
    solver.generics = generics;
    solver.assume(store, assumed);
    let mut seen = std::collections::HashSet::new();
    let mut out = vec![];
    let mut undropped = vec![];
    // a value whose `drop` is derived may be taken apart, and then what is
    // left of it ends part by part
    let apart: Vec<Ty> = (types.iter())
        .filter(|&&t| {
            matches!(store.kind(t), Kind::Adt(item, _) if sigs.drop_impl(item).is_some()
                && sigs.adts.get(&item).is_some_and(|adt| adt.derives_drop))
        })
        .copied()
        .collect();
    for ty in apart {
        types.extend(crate::dropping::parts(store, sigs, ty));
    }
    types.reverse();
    while let Some(ty) = types.pop() {
        if !seen.insert(ty) {
            continue;
        }
        // a value of an unmarked parameter goes freely, whatever its bounds
        if solver.drops_freely(store, interface, &[ty]) && matches!(store.kind(ty), Kind::Param(_))
        {
            continue;
        }
        let open = matches!(store.kind(ty), Kind::Param(_) | Kind::Associated(..));
        let own = matches!(store.kind(ty), Kind::Adt(item, _) if sigs.drop_impl(item).is_some());
        let called = open || ending(store, sigs, assumed, ty) == Some(Ending::Called);
        if !open && !own {
            if called {
                types.extend(crate::dropping::parts(store, sigs, ty).into_iter().rev());
            }
            continue;
        }
        let goal = TraitApplication {
            interface,
            receiver: ty,
            arguments: vec![],
        };
        let Some(by) = solver.evidence(store, &goal) else {
            if own {
                undropped.push(ty);
            }
            continue;
        };
        if !called {
            continue;
        }
        let lists = [needs, needs_mut, gives].map(|member| {
            let (of, none) = (store.mk_list(&[ty]), store.mk_list(&[]));
            let t = store.mk(Kind::Associated(interface, member, of, none));
            solver.resolve(store, t, 0)
        });
        out.push(DropFound { ty, by, lists });
    }
    (out, undropped)
}

/// What meets the trait of the projection `<parts[0] as item<parts[1..]>>`
/// whose receiver is not a type parameter, under the bounds `assumed`:
/// the evidence Core normalizes the projection by
/// (`core.check.evidence`).
pub(crate) fn projection_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    own: Option<crate::items::ImplId>,
    assumed: &[TraitApplication],
    item: ItemId,
    parts: &[Ty],
) -> Option<crate::check::CallImpl> {
    let (&receiver, arguments) = parts.split_first()?;
    let mut solver = Solver::new(sigs, own);
    solver.assume(store, assumed);
    let goal = TraitApplication {
        interface: item,
        receiver,
        arguments: arguments.to_vec(),
    };
    solver.evidence(store, &goal)
}

/// What meets the trait of each projection that a hidden type parameter of
/// the trait member `member` is fixed to ([`crate::items::projected`]), at
/// the implementation `id`, by the parameter's position. One whose receiver
/// is a parameter needs none (Core has it from the implementation itself or
/// from a bound), and one not met is left out: the implementation is valid
/// without it, and only the default needed it (`core.check.evidence`).
pub(crate) fn member_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
    member: &crate::items::FnSig,
) -> Vec<(u32, crate::check::CallImpl)> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let head: Vec<Ty> = std::iter::once(app.receiver)
        .chain(app.arguments.iter().copied())
        .collect();
    // the projection's trait, receiver and arguments, where it is of an
    // associated type of the head
    let of_head = |store: &crate::ty::Types<'_>, t: Ty| {
        let Kind::Associated(item, _, args, _) = store.kind(t) else {
            return None;
        };
        let parts = store.list(args).to_vec();
        let mut root = *parts.first()?;
        if matches!(store.kind(root), Kind::Param(_)) {
            return None;
        }
        while let Kind::Associated(_, _, args, _) = store.kind(root) {
            root = *store.list(args).first()?;
        }
        match store.kind(root) {
            Kind::Param(i) if i as usize >= head.len() => None,
            _ => Some((item, parts)),
        }
    };
    let mut out = vec![];
    for (n, t) in crate::items::projected(sigs, member)
        .into_iter()
        .enumerate()
    {
        let Some((item, parts)) = of_head(store, t) else {
            continue;
        };
        let parts: Vec<Ty> = parts.iter().map(|p| store.subst(*p, &head)).collect();
        if let Some(met) = projection_evidence(sigs, store, Some(id), &imp.bounds, item, &parts) {
            out.push((n as u32, met));
        }
    }
    out
}

/// What meets each supertrait, transitively, of the trait an
/// implementation implements, at its receiver and arguments, under its
/// bounds: the implementation carries that evidence
/// (`core.check.evidence`), and an interface may take the dictionaries of
/// those with logical members (`core.check.trait`), so the
/// implementation's witness takes them too. Each is the supertrait and its
/// evidence, `None` where it is not met: first those the trait declares, in
/// its order. One trait can be there more than once, at other arguments. For
/// a trait with an interface, each has also the supertrait's associated
/// types, which a logical member may name.
pub(crate) fn super_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
) -> Vec<SuperEvidence> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let Some(tr) = sigs.traits.get(&app.interface) else {
        return Vec::new();
    };
    let head = trait_head(store, tr, app.receiver, &app.arguments);
    let mut solver = Solver::new(sigs, Some(id));
    solver.assume(store, &imp.bounds);
    // a trait whose witness has fields: one with logical members, or a
    // `where` bound, not on `Self`, of such a trait (`gen.trait.where`)
    fn logical(sigs: &Sigs, store: &crate::ty::Types<'_>, i: &ItemId, depth: u32) -> bool {
        sigs.traits.get(i).is_some_and(|t| {
            t.methods.iter().any(|m| sigs.fns[m.0 as usize].logic)
                || (depth < 16
                    && t.bounds.iter().any(|r| {
                        !matches!(store.kind(r.receiver), Kind::Param(0))
                            && logical(sigs, store, &r.interface, depth + 1)
                    }))
        })
    }
    // the supertraits, transitively, each at the receiver and the
    // arguments its subtrait gives it
    let mut goals: Vec<TraitApplication> = vec![];
    let mut todo: Vec<(&crate::items::TraitSig, Vec<Ty>)> = vec![(tr, head)];
    while let Some((t, head)) = todo.pop() {
        let on_self: Vec<&TraitApplication> = t
            .bounds
            .iter()
            .filter(|r| matches!(store.kind(r.receiver), Kind::Param(0)))
            .collect();
        for r in on_self {
            let receiver = store.subst(r.receiver, &head);
            let arguments = r.arguments.iter().map(|t| store.subst(*t, &head)).collect();
            let required = sigs.traits.get(&r.interface);
            let goal = TraitApplication {
                interface: r.interface,
                receiver,
                arguments: match required {
                    Some(s) => trait_types(s, arguments),
                    None => arguments,
                },
            };
            if goals.contains(&goal) {
                continue;
            }
            if let Some(s) = required {
                let next = trait_head(store, s, receiver, &goal.arguments);
                todo.push((s, next));
            }
            goals.push(goal);
        }
    }
    let own = logical(sigs, store, &app.interface, 0);
    let typed = |i: &ItemId| (sigs.traits.get(i)).is_some_and(|t| !t.associated.is_empty());
    let mut out = vec![];
    for g in goals {
        let evidence = solver.evidence(store, &g);
        let mut types = vec![];
        if own && typed(&g.interface) {
            let of: Vec<Ty> = std::iter::once(g.receiver).chain(g.arguments).collect();
            let (of, none) = (store.mk_list(&of), store.mk_list(&[]));
            for a in &sigs.traits[&g.interface].associated {
                // one with logical parameters is a family, not a type
                if a.indexed {
                    continue;
                }
                let t = store.mk(Kind::Associated(g.interface, a.token, of, none));
                let t = crate::projection::direct(sigs, store, Some(id), t);
                types.push((a.name.clone(), t));
            }
        }
        out.push(SuperEvidence {
            interface: g.interface,
            evidence,
            types,
        });
    }
    out
}

/// What meets a supertrait of an implementation's trait at its receiver.
pub(crate) struct SuperEvidence {
    pub interface: ItemId,
    /// `None` where it is not met.
    pub evidence: Option<crate::check::CallImpl>,
    /// The supertrait's associated types there, by name: none where the
    /// implementation's trait has no interface.
    pub types: Vec<(String, Ty)>,
}

/// Whether `actual` is `pattern` with its parameters replaced, the
/// replacements recorded in `subst`.
pub(crate) fn matches(
    store: &crate::ty::Types<'_>,
    pattern: Ty,
    actual: Ty,
    subst: &mut [Option<Ty>],
) -> bool {
    if let Kind::Param(i) = store.kind(pattern) {
        return match subst.get_mut(i as usize) {
            Some(slot @ None) => {
                *slot = Some(actual);
                true
            }
            Some(Some(t)) => *t == actual,
            None => false,
        };
    }
    let lists = |p, a, subst: &mut [Option<Ty>]| {
        store.len(p) == store.len(a)
            && (0..store.len(p)).all(|i| matches(store, store.at(p, i), store.at(a, i), subst))
    };
    match (store.kind(pattern), store.kind(actual)) {
        (Kind::Tuple(p), Kind::Tuple(a)) => lists(p, a, subst),
        (Kind::Adt(x, p), Kind::Adt(y, a)) if x == y => lists(p, a, subst),
        (Kind::Associated(x, m, p, po), Kind::Associated(y, n, a, ao)) if x == y && m == n => {
            lists(p, a, subst) && lists(po, ao, subst)
        }
        (Kind::Std(x, p), Kind::Std(y, a)) if x == y => lists(p, a, subst),
        (Kind::Array(p, n), Kind::Array(a, m)) => {
            matches(store, p, a, subst) && matches(store, n, m, subst)
        }
        (Kind::Slice(p), Kind::Slice(a)) => matches(store, p, a, subst),
        (Kind::Lent(p, x), Kind::Lent(a, y)) | (Kind::Entry(p, x), Kind::Entry(a, y)) if x == y => {
            matches(store, p, a, subst)
        }
        (Kind::FnPtr(p, r, x), Kind::FnPtr(a, s, y)) if x == y => {
            lists(p, a, subst) && matches(store, r, s, subst)
        }
        _ => pattern == actual,
    }
}

/// Exercise the incremental pass even if a particular source edit makes
/// the driver discard its signature cache and start again.
#[test]
fn only_one_requirement_is_pending() {
    let source = "struct W<T> { x:T } trait A where W<Self>: X {} trait X: Y {} trait Y {}
        impl A for u8 {} impl X for W<u8> {} impl<T:A> Y for W<T> {}";
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    let reader = Reader::new(&resolved);
    let mut sigs = crate::items::collect(&resolved, 1, proverb_target::Target::host());
    let i = sigs
        .impls
        .unrecorded()
        .iter()
        .position(|imp| imp.interface.as_ref().is_some_and(|(_, name)| name == "X"))
        .unwrap();
    sigs.pending = Some(crate::revise::Pending {
        impls: vec![i],
        ..Default::default()
    });
    assert!(
        requirements(&reader, &sigs)
            .iter()
            .any(|(_, d)| d.code == codes::TRAIT_REQUIRES_ITSELF)
    );
}
