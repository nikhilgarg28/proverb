//! RFC 0173. Check the obligation at declaration time, independently of
//! call resolution. Only an actual implementation can supply evidence.
use super::{BOUND_LIMIT, SIZE_LIMIT, Solver, fixed, header, show_goal_in, tr_scope};
use crate::{
    codes,
    items::{
        Generic, GenericKind, ImplSig, Reader, Sigs, TraitApplication as Goal, TraitSig, last_args,
        last_segment,
    },
    ty::{Kind, Store, Ty, Types},
};
use proverb_resolve::{Def, FileId, ItemId, PackageId};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use std::collections::HashSet;

struct Rule {
    anchor: ItemId,
    // Slot zero is Self. All other parameters have the anchor's order.
    guards: Vec<(usize, ItemId)>,
}

fn bounds(n: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    n.child(K::Bounds)
        .into_iter()
        .flat_map(|b| b.children())
        .filter(|b| b.kind() == K::Bound)
}

// Lowering lists ordinary parameter requirements first, in source order.
// Exclude guards from the comparison: they follow a parameter's own bounds
// in its lowered list, even when the anchor is itself conditional.
fn parameter_bounds(reader: &Reader<'_>, tr: &TraitSig) -> HashSet<Goal> {
    let guard = reader
        .node(tr.file, tr.node)
        .child(K::WheneverClause)
        .map(|n| n.index());
    let mut declared = HashSet::new();
    let mut applications = tr.bounds.iter();
    for node in tr.generics.iter().flat_map(|g| &g.bound_nodes) {
        let Some(path) = reader.node(tr.file, *node).child(K::PathType) else {
            continue;
        };
        let Some(Def::Item(id)) = last_segment(path).and_then(|n| reader.def(tr.file, n.index()))
        else {
            continue;
        };
        if reader.item(id).kind != proverb_resolve::ItemKind::Interface || reader.universal(id) {
            continue;
        }
        if let Some(app) = applications.next()
            && guard.is_none_or(|start| *node < start)
        {
            declared.insert(app.clone());
        }
    }
    declared
}

fn declaration(
    reader: &Reader<'_>,
    sigs: &Sigs,
    tr: &TraitSig,
    clause: Node<'_>,
) -> Result<Rule, String> {
    let decl = reader.node(tr.file, tr.node);
    let text = reader.text(tr.file);
    let scope = tr_scope(tr);
    let resolve = |b: Node<'_>| {
        let path = b.child(K::PathType)?;
        let Def::Item(id) = reader.def(tr.file, last_segment(path)?.index())? else {
            return None;
        };
        sigs.traits.get(&id).map(|t| (id, t))
    };
    let mut anchors = bounds(decl);
    let one = "a trait with `whenever` needs exactly one anchor";
    let base = anchors.next().ok_or(one)?;
    let (anchor, parent) = resolve(base).ok_or(one)?;
    if anchors.next().is_some() || base.child(K::Question).is_some() {
        return Err(one.into());
    }
    if reader.package(parent.file) != reader.package(tr.file) {
        return Err(format!(
            "declare this trait in the same crate as {}",
            reader.item(anchor).name
        ));
    }
    if !tr.associated.is_empty() {
        return Err("a trait with `whenever` cannot declare associated types".into());
    }
    let supplied = base
        .child(K::PathType)
        .and_then(last_args)
        .into_iter()
        .flat_map(|a| a.children())
        .filter(|a| !a.is_token())
        .collect::<Vec<_>>();
    for (i, g) in tr.generics.iter().enumerate() {
        if supplied.get(i).is_none_or(|a| a.text(text) != g.name) {
            return Err(format!(
                "the anchor must carry {} in position {}",
                g.name,
                i + 1
            ));
        }
    }
    if supplied.len() != tr.generics.len() || parent.generics.len() != tr.generics.len() {
        return Err("pass every anchor parameter once, unchanged and in order".into());
    }
    let mut guards = Vec::new();
    for pred in clause.children().filter(|p| p.kind() == K::WherePred) {
        let slot = pred
            .child(K::PathType)
            .and_then(|p| scope.iter().position(|g| g.name == p.text(text)))
            .ok_or("a guard must test `Self` or a type parameter")?;
        for b in bounds(pred) {
            let (id, guard) =
                resolve(b).ok_or("a guard must name a trait, without a class test")?;
            if !guard.generics.is_empty() || b.child(K::PathType).and_then(last_args).is_some() {
                return Err("this guard trait takes arguments or binds associated types".into());
            }
            if reader
                .node(guard.file, guard.node)
                .child(K::WheneverClause)
                .is_some()
            {
                return Err("a guard must name an ordinary trait".into());
            }
            if b.child(K::Question).is_some() || reader.universal(id) {
                return Err("a guard must name a required ordinary trait".into());
            }
            guards.push((slot, id));
        }
    }
    // A class test in a where clause does not lower to a trait
    // application. Never let it silently narrow the permitted cases.
    if let Some(w) = decl.child(K::WhereClause) {
        for pred in w.children().filter(|p| p.kind() == K::WherePred) {
            if bounds(pred).any(|b| resolve(b).is_none() || b.child(K::Question).is_some()) {
                return Err("a `where` clause may only restate implied trait bounds".into());
            }
        }
    }
    if guards.is_empty() {
        return Err("give at least one trait after `whenever`".into());
    }
    // Compare declared parameter bounds before adding guards. Compare
    // resolved applications so renaming a parameter or import is harmless.
    for (a, b) in tr.generics.iter().zip(&parent.generics) {
        if a.kind != GenericKind::Type
            || a.kind != b.kind
            || a.maybe_linear != b.maybe_linear
            || a.copy != b.copy
            || a.logical != b.logical
            || a.closed != b.closed
            || a.default.is_some() != b.default.is_some()
            || sigs.default_of(tr.file, a) != sigs.default_of(parent.file, b)
        {
            return Err(format!(
                "copy the anchor's declaration for `{}`, including its class bounds",
                a.name
            ));
        }
    }
    if parameter_bounds(reader, tr) != parameter_bounds(reader, parent) {
        return Err("copy the anchor's parameter bounds before adding guards".into());
    }
    let mut store = Types::new(&sigs.interner);
    let mut facts = vec![Goal {
        interface: anchor,
        receiver: store.mk(Kind::Param(0)),
        arguments: (1..scope.len())
            .map(|i| store.mk(Kind::Param(i as u32)))
            .collect(),
    }];
    facts.extend(guards.iter().map(|&(i, interface)| Goal {
        interface,
        receiver: store.mk(Kind::Param(i as u32)),
        arguments: vec![],
    }));
    let mut solver = Solver::new(sigs, None);
    solver.assume(&mut store, &facts);
    for b in &tr.bounds {
        let normal = solver.normal(&mut store, b);
        if !solver.assumed_bound(&mut store, &normal) {
            return Err(format!(
                "the anchor and guards do not imply `{}`",
                show_goal_in(reader, &store, &scope, b)
            ));
        }
    }
    if tr.equalities.iter().any(|e| {
        !parent
            .equalities
            .iter()
            .any(|p| p.projection == e.projection && p.value == e.value)
    }) {
        return Err("an associated binding cannot narrow a conditional trait".into());
    }
    Ok(Rule { anchor, guards })
}

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    let mut public = None;
    // Even an unchanged anchor may gain a guard implementation in a
    // different file. Recheck the selected graph on declaration changes.
    for (&id, tr) in &sigs.traits {
        let Some(clause) = reader.node(tr.file, tr.node).child(K::WheneverClause) else {
            continue;
        };
        if sigs.self_requiring_traits.contains(&id) {
            continue;
        }
        let rule = match declaration(reader, sigs, tr, clause) {
            Ok(rule) => rule,
            Err(reason) => {
                let diagnostic = Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    reason,
                    clause.span(),
                    "this condition cannot be used here",
                )
                .help("copy the anchor's parameters and guard only them or `Self`");
                out.push((tr.file, diagnostic));
                continue;
            }
        };
        let named = public.get_or_insert_with(|| reader.unrecorded().world.publicly_named());
        if named(rule.anchor)
            && let Some(hidden) = std::iter::once(id)
                .chain(rule.guards.iter().map(|&(_, i)| i))
                .find(|&i| !named(i))
        {
            out.push((
                tr.file,
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!(
                        "a public anchor needs a public path to `{}`",
                        reader.item(hidden).name
                    ),
                    clause.span(),
                    "downstream implementations must be able to name this trait",
                )
                .help("make the trait public and export it from a public module"),
            ));
            continue;
        }
        check_anchors(reader, sigs, id, &rule, &mut out);
    }
    out
}

// All substitutions are in a private type store. Slots are fresh for each
// implementation, including two uses of the same guard on different subjects.
fn head(g: &Goal) -> Vec<Ty> {
    std::iter::once(g.receiver)
        .chain(g.arguments.iter().copied())
        .collect()
}

fn at(store: &mut Types<'_>, g: &Goal, s: &[Ty]) -> Goal {
    Goal {
        interface: g.interface,
        receiver: store.subst(g.receiver, s),
        arguments: g.arguments.iter().map(|&t| store.subst(t, s)).collect(),
    }
}

fn parts(store: &Types<'_>, t: Ty) -> Vec<Ty> {
    match store.kind(t) {
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => store.list(l).to_vec(),
        Kind::Associated(_, _, l, own) => [store.list(l), store.list(own)].concat(),
        Kind::Array(x, y) | Kind::Arrow(x, y) => vec![x, y],
        Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => vec![t],
        Kind::FnPtr(l, r, _) => store.list(l).iter().copied().chain([r]).collect(),
        _ => Vec::new(),
    }
}

// Logical and constant slots must be unconstrained, independent parameters.
// Count occurrences in index positions, never ordinary type occurrences.
fn uniform(sigs: &Sigs, store: &Types<'_>, imp: &ImplSig) -> Result<(), String> {
    let mut seen = HashSet::new();
    let mut index = |t| {
        let Kind::Param(i) = store.kind(t) else {
            return Err("a fixed index narrows this implementation");
        };
        if !seen.insert(i) {
            return Err("a repeated index narrows this implementation");
        }
        Ok(())
    };
    let mut todo = head(
        &imp.application()
            .ok_or("cannot determine the implementation head")?,
    );
    while let Some(t) = todo.pop() {
        match store.kind(t) {
            Kind::Array(t, n) => {
                index(n)?;
                todo.push(t)
            }
            Kind::Adt(id, l) => {
                let data = sigs.adts.get(&id).ok_or("unknown indexed type")?;
                for (g, &arg) in data.generics.iter().zip(store.list(l)) {
                    if g.kind == GenericKind::Type {
                        todo.push(arg)
                    } else {
                        index(arg)?
                    }
                }
            }
            _ => todo.extend(parts(store, t)),
        }
    }
    for &t in &imp.interface_indices {
        index(t)?
    }
    for (i, g) in imp.generics.iter().enumerate() {
        if g.kind == GenericKind::Type {
            continue;
        }
        if !seen.contains(&(i as u32)) {
            return Err(format!(
                "index `{}` must occur once in the implementation head",
                g.name
            ));
        }
        let mentions = |t| mentions_param(store, t, i as u32);
        if imp.bounds.iter().flat_map(head).any(mentions)
            || imp
                .equalities
                .iter()
                .any(|e| mentions(e.value) || mentions(e.projection))
        {
            return Err(format!("a bound constrains index `{}`", g.name));
        }
    }
    Ok(())
}

fn mentions_param(store: &Types<'_>, t: Ty, i: u32) -> bool {
    store.kind(t) == Kind::Param(i)
        || parts(store, t)
            .into_iter()
            .any(|t| mentions_param(store, t, i))
}

#[derive(Default, Clone)]
struct Region {
    generics: Vec<Generic>,
    subst: Vec<Ty>,
    // Only parameters belonging to the same header must remain independent.
    independent: Vec<Vec<usize>>,
    conditions: Vec<Goal>,
    equalities: Vec<(Ty, Ty)>,
}

const LIMIT: &str = "the conditions are too large to check for complete coverage";

impl Region {
    fn include(&mut self, store: &mut Types<'_>, imp: &ImplSig) -> Result<Vec<Ty>, String> {
        let first = self.generics.len();
        if first + imp.generics.len() > BOUND_LIMIT as usize {
            return Err(LIMIT.into());
        }
        self.generics.extend(imp.generics.iter().cloned());
        let mut args: Vec<_> = (first..self.generics.len())
            .map(|i| store.mk(Kind::Param(i as u32)))
            .collect();
        for (i, t) in fixed(store, imp) {
            args[i as usize] = store.subst(t, &args);
        }
        self.independent.push(
            (first..self.generics.len())
                .filter(|&i| self.generics[i].kind != GenericKind::Type)
                .collect(),
        );
        self.subst.extend(&args);
        self.assume(store, imp, &args);
        Ok(head(&at(
            store,
            &imp.application().ok_or("unknown implementation head")?,
            &args,
        )))
    }

    fn assume(&mut self, store: &mut Types<'_>, imp: &ImplSig, args: &[Ty]) {
        self.conditions
            .extend(imp.bounds.iter().map(|b| at(store, b, args)));
        for e in &imp.equalities {
            let pair = (store.subst(e.projection, args), store.subst(e.value, args));
            if pair.0 != pair.1 {
                self.equalities.push(pair)
            }
        }
    }

    // Robinson unification on both headers. Eliminate each variable from
    // the whole substitution, including other guard subjects and bounds.
    fn intersect(
        &mut self,
        store: &mut Types<'_>,
        left: &[Ty],
        right: &[Ty],
    ) -> Result<bool, String> {
        if left.len() != right.len() {
            return Ok(false);
        }
        let mut todo: Vec<_> = left.iter().copied().zip(right.iter().copied()).collect();
        let mut steps = 0;
        while let Some((l, r)) = todo.pop() {
            steps += 1;
            if steps > BOUND_LIMIT {
                return Err(LIMIT.into());
            }
            let (a, b) = (store.subst(l, &self.subst), store.subst(r, &self.subst));
            if a == b {
                continue;
            }
            match (store.kind(a), store.kind(b)) {
                (_, Kind::Param(i)) | (Kind::Param(i), _) => {
                    let value = if store.kind(b) == Kind::Param(i) {
                        a
                    } else {
                        b
                    };
                    if mentions_param(store, value, i) {
                        return Ok(false);
                    }
                    self.subst[i as usize] = value;
                    for j in 0..self.subst.len() {
                        let t = self.subst[j];
                        if t != value && mentions_param(store, t, i) {
                            self.subst[j] = store.subst(t, &self.subst);
                            if !super::fits(store, self.subst[j], &mut { SIZE_LIMIT }) {
                                return Err(LIMIT.into());
                            }
                        }
                    }
                    // Binding a variable consumes this equation. Only
                    // decompose two matching constructor applications.
                    continue;
                }
                (Kind::Adt(x, _), Kind::Adt(y, _)) if x == y => (),
                (Kind::Std(x, _), Kind::Std(y, _)) if x == y => (),
                (Kind::Tuple(_), Kind::Tuple(_))
                | (Kind::Array(..), Kind::Array(..))
                | (Kind::Slice(_), Kind::Slice(_))
                | (Kind::Arrow(..), Kind::Arrow(..)) => (),
                (Kind::FnPtr(_, _, x), Kind::FnPtr(_, _, y))
                | (Kind::Lent(_, x), Kind::Lent(_, y))
                | (Kind::Entry(_, x), Kind::Entry(_, y))
                    if x == y =>
                {
                    ()
                }
                (Kind::Associated(..), _) | (_, Kind::Associated(..)) => {
                    return Err("cannot determine whether these associated types coincide".into());
                }
                _ => return Ok(false),
            }
            let (xs, ys) = (parts(store, a), parts(store, b));
            if xs.len() != ys.len() {
                return Ok(false);
            }
            todo.extend(xs.into_iter().zip(ys));
        }
        for group in &self.independent {
            let mut seen = HashSet::new();
            if group.iter().any(|&i| !seen.insert(self.subst[i])) {
                return Err(
                    "this match would equate independent indices of one implementation".into(),
                );
            }
        }
        Ok(true)
    }
}

fn implementations(sigs: &Sigs, id: ItemId) -> impl Iterator<Item = &ImplSig> {
    sigs.implementations(id)
        .iter()
        .map(|i| &sigs.impls[i.0 as usize])
}

fn check_anchors(
    reader: &Reader<'_>,
    sigs: &Sigs,
    id: ItemId,
    rule: &Rule,
    out: &mut Vec<(FileId, Diagnostic)>,
) {
    let mut store = Types::new(&sigs.interner);
    let mut invalid = HashSet::new();
    for (interface, is_anchor) in [(id, false), (rule.anchor, true)] {
        for imp in implementations(sigs, interface) {
            let result = uniform(sigs, &store, imp).and_then(|()| {
                if !is_anchor {
                    return Ok(());
                }
                let owner = reader.package(imp.file);
                if invalid.contains(&owner) {
                    // An invalid provider has its own diagnostic. Do not also
                    // report that its anchor has no matching implementation.
                    return Ok(());
                }
                let mut available = HashSet::new();
                let mut todo = vec![owner];
                let world = &reader.unrecorded().world;
                while let Some(package) = todo.pop() {
                    if available.insert(package)
                        && let Some(edges) = world.edges(package)
                    {
                        todo.extend(edges.aliases.values().map(|(p, _)| *p));
                    }
                }
                let search = Search {
                    reader,
                    sigs,
                    id,
                    owner,
                    available,
                };
                search.cover(&mut store, imp, rule)
            });
            if let Err(reason) = result {
                if !is_anchor {
                    invalid.insert(reader.package(imp.file));
                }
                let diagnostic = Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,reason,
                    header(reader,imp.file,imp.node),
                    format!("checking the conditions of `{}` here",reader.item(id).name),
                ).help("cover the entire case in this crate without adding bounds or restricting indices");
                out.push((imp.file, diagnostic));
            }
        }
    }
}

struct Search<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    id: ItemId,
    owner: PackageId,
    available: HashSet<PackageId>,
}

impl Search<'_, '_> {
    fn candidates(&self, id: ItemId, receiver: Kind) -> impl Iterator<Item = &ImplSig> {
        self.sigs
            .impls_of_trait
            .get(&id)
            .into_iter()
            .flat_map(move |ids| ids.for_receiver(receiver))
            .map(|id| &self.sigs.impls[id.0 as usize])
            .filter(|i| {
                let p = self.reader.package(i.file);
                self.available.contains(&p) || self.reader.unrecorded().world.is_library(p)
            })
    }

    fn cover(&self, store: &mut Types<'_>, anchor: &ImplSig, rule: &Rule) -> Result<(), String> {
        let mut first = Region::default();
        let original = first.include(store, anchor)?;
        if original.len() != self.sigs.traits[&self.id].generics.len() + 1 {
            return Err("the anchor does not supply every type argument".into());
        }
        let mut todo = vec![(first, rule.guards.clone())];
        let mut budget = BOUND_LIMIT;
        while let Some((mut region, mut guards)) = todo.pop() {
            let actual = original
                .iter()
                .map(|&t| store.subst(t, &region.subst))
                .collect::<Vec<_>>();
            // Delay free subjects: a later constructed guard may fix one.
            let next = guards
                .iter()
                .position(|&(i, _)| !matches!(store.kind(actual[i]), Kind::Param(_)));
            if let Some(n) = next {
                let (i, guard) = guards.remove(n);
                if self.sigs.met_by_every(guard) {
                    todo.push((region, guards));
                    continue;
                }
                for imp in self.candidates(guard, store.kind(actual[i])) {
                    budget = budget.checked_sub(1).ok_or(LIMIT)?;
                    let mut branch = region.clone();
                    let candidate = branch.include(store, imp)?;
                    if !branch.intersect(store, &[actual[i]], &candidate)? {
                        continue;
                    }
                    uniform(self.sigs, store, imp)?;
                    todo.push((branch, guards.clone()));
                }
                continue;
            }
            let assumed = guards
                .iter()
                .map(|&(i, interface)| Goal {
                    receiver: actual[i],
                    interface,
                    arguments: vec![],
                })
                .collect::<Vec<_>>();
            if self.prerequisites(store, &mut region, &mut budget)? {
                self.provider(store, &region, &actual, assumed)?;
            }
        }
        Ok(())
    }

    // Only expand a prerequisite when a single head covers the whole
    // subject. A partial match keeps the bound symbolic. Never enumerate
    // witnesses for a free parameter or a projection.
    fn prerequisites(
        &self,
        store: &mut Types<'_>,
        region: &mut Region,
        budget: &mut u32,
    ) -> Result<bool, String> {
        let solver = Solver::new(self.sigs, None);
        let mut seen = HashSet::new();
        let mut n = 0;
        while n < region.conditions.len() {
            *budget = budget.checked_sub(1).ok_or(LIMIT)?;
            let g = at(store, &region.conditions[n], &region.subst);
            n += 1;
            if head(&g)
                .iter()
                .any(|&t| !super::fits(store, t, &mut { SIZE_LIMIT }))
            {
                return Err(LIMIT.into());
            }
            let g = solver.normal(store, &g);
            if !seen.insert(g.clone())
                || self.sigs.met_by_every(g.interface)
                || matches!(
                    store.kind(g.receiver),
                    Kind::Param(_) | Kind::Associated(..)
                )
            {
                continue;
            }
            let actual = head(&g);
            let mut possible = false;
            let mut full = None;
            for imp in self.candidates(g.interface, store.kind(g.receiver)) {
                if let Some(args) = solver.instance(store, imp, &actual, 0) {
                    uniform(self.sigs, store, imp)?;
                    if full.is_some() {
                        return Err("more than one implementation meets a prerequisite".into());
                    }
                    full = Some((imp, args));
                    possible = true;
                } else {
                    let mut probe = region.clone();
                    let candidate = probe.include(store, imp)?;
                    if probe.intersect(store, &actual, &candidate)? {
                        uniform(self.sigs, store, imp)?;
                        possible = true;
                    }
                }
            }
            if !possible
                && !g
                    .arguments
                    .iter()
                    .any(|&t| matches!(store.kind(t), Kind::Param(_) | Kind::Associated(..)))
            {
                return Ok(false);
            }
            if let Some((imp, args)) = full {
                region.assume(store, imp, &args);
            }
        }
        Ok(true)
    }

    fn provider(
        &self,
        store: &mut Types<'_>,
        region: &Region,
        actual: &[Ty],
        mut facts: Vec<Goal>,
    ) -> Result<(), String> {
        let mut solver = Solver::new(self.sigs, None);
        facts.extend(
            region
                .conditions
                .iter()
                .map(|g| at(store, g, &region.subst)),
        );
        solver.assume(store, &facts);
        let mut scope = region.generics.clone();
        // The original syntax nodes belong to several different files.
        // All their bounds are already lowered in facts.
        for p in &mut scope {
            p.bound_nodes.clear();
        }
        for (g, &arg) in region.generics.iter().zip(&region.subst) {
            if let Kind::Param(i) = store.kind(arg) {
                let param = &mut scope[i as usize];
                param.maybe_linear &= g.maybe_linear;
                param.copy |= g.copy;
                param.logical |= g.logical;
            }
        }
        let show = |store: &Types<'_>, t| crate::show_in(self.reader, store, &scope, t);
        let args: Vec<_> = actual[1..].iter().map(|&t| show(store, t)).collect();
        let name = crate::show_bound(self.reader, self.id, &args);
        let needed = format!("{name} for {}", show(store, actual[0]));
        let mut found = false;
        for imp in implementations(self.sigs, self.id) {
            if self.reader.package(imp.file) != self.owner {
                continue;
            }
            let Some(args) = solver.instance(store, imp, actual, 0) else {
                continue;
            };
            if found {
                return Err(format!("more than one implementation covers `{needed}`"));
            }
            found = true;
            for (g, &t) in imp.generics.iter().zip(&args) {
                if g.kind != GenericKind::Type {
                    continue;
                }
                let missing = if let Kind::Param(i) = store.kind(t) {
                    let p = &scope[i as usize];
                    if !g.maybe_linear && p.maybe_linear {
                        Some("Discard")
                    } else if g.copy && !p.copy {
                        Some("Copy")
                    } else if g.logical && !p.logical {
                        Some("Logical")
                    } else {
                        None
                    }
                } else {
                    let class = crate::queries::associated_value_classes(
                        self.reader,
                        self.sigs,
                        store,
                        (imp.file, &scope, &facts),
                        t,
                        g.copy,
                        !g.maybe_linear,
                    );
                    match class {
                        Ok(Some(crate::queries::Class::Discard)) => Some("Discard"),
                        Ok(Some(crate::queries::Class::Copy)) => Some("Copy"),
                        Ok(None) => None,
                        Err(_) => {
                            return Err(format!("cannot establish the class bounds of `{needed}`"));
                        }
                    }
                };
                if let Some(class) = missing {
                    return Err(format!(
                        "covering `{needed}` would also need `{}: {class}`",
                        show(store, t)
                    ));
                }
            }
            for b in &imp.bounds {
                let goal = at(store, b, &args);
                if !solver.requirement(self.reader, store, &goal, &|_, _| true) {
                    if solver.endless {
                        return Err(LIMIT.into());
                    }
                    return Err(format!(
                        "covering `{needed}` would also need `{}`",
                        show_goal_in(self.reader, store, &scope, &goal)
                    ));
                }
            }
            for e in &imp.equalities {
                let left = store.subst(e.projection, &args);
                let right = store.subst(e.value, &args);
                if solver.resolve(store, left, 0) != solver.resolve(store, right, 0)
                    && !region.equalities.iter().any(|&(a, b)| {
                        store.subst(a, &region.subst) == left
                            && store.subst(b, &region.subst) == right
                    })
                {
                    return Err(format!("an associated binding narrows `{needed}`"));
                }
            }
        }
        if !found {
            return Err(format!("no implementation covers `{needed}` in this crate"));
        }
        Ok(())
    }
}

/// Explain which premise of a matching receiver implementation failed.
pub(super) fn missing_bound(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut Types<'_>,
    solver: &mut Solver<'_>,
    goal: &Goal,
    scope: &[Generic],
) -> Option<String> {
    for imp in implementations(sigs, goal.interface) {
        let Some(args) = solver.instance(store, imp, &head(goal), 0) else {
            continue;
        };
        for b in &imp.bounds {
            let g = at(store, b, &args);
            if !solver.requirement(reader, store, &g, &|_, _| true) {
                return Some(format!(
                    "the matching implementation needs `{}`",
                    show_goal_in(reader, store, scope, &g)
                ));
            }
        }
    }
    None
}
