//! RFC 0183. An omitted method must have no applicable instantiation.
//! Failure to establish a contradiction always keeps the obligation.
use super::markers::Marker;
use super::{BOUND_LIMIT, SIZE_LIMIT, Solver, fixed};
use crate::{
    items::{FnSig, Generic, GenericKind, ImplSig, Reader, Sigs, TraitApplication as Goal},
    ty::{Kind, Store, Ty, Types},
};
use proverb_resolve::{FileId, ItemId};
use std::collections::{HashMap, HashSet};

pub(crate) fn impossible(reader: &Reader<'_>, sigs: &Sigs, imp: &ImplSig, method: &FnSig) -> bool {
    let Some(cs) = &method.conditions else {
        return false;
    };
    let mut store = Types::new(&sigs.interner);
    let mut guards = Vec::new();
    let mut markers = Vec::new();
    let search = Search { reader, sigs };
    let Some(app) = imp.application() else {
        return false;
    };
    let actual = head(&app);
    // Only a fixed outer constructor of a unary ordinary predicate closes
    // the downstream orphan set. A free argument can bring a new owner.
    for g in &cs.bounds {
        if !g.arguments.is_empty() || search.intrinsic(g.interface) {
            continue;
        }
        let Kind::Param(slot) = store.kind(g.receiver) else {
            continue;
        };
        let Some(&r) = actual.get(slot as usize) else {
            continue;
        };
        if closed(store.kind(r))
            && crate::queries::empty_group(
                reader,
                sigs,
                &store,
                &Goal {
                    receiver: r,
                    ..g.clone()
                },
            )
        {
            return true;
        }
        guards.push((slot as usize, g.interface))
    }
    for &(arg, c) in &cs.classes {
        if let Kind::Param(i) = store.kind(arg)
            && (i as usize) < actual.len()
        {
            markers.push((i as usize, c));
        }
    }
    if guards.is_empty() && markers.is_empty() {
        return false;
    }
    search
        .absent(&mut store, imp, guards, &markers)
        .unwrap_or(false)
}

fn closed(k: Kind) -> bool {
    matches!(
        k,
        Kind::Adt(..)
            | Kind::Array(..)
            | Kind::Slice(_)
            | Kind::Tuple(_)
            | Kind::Int(_)
            | Kind::Float(_)
            | Kind::Bool
            | Kind::Char
            | Kind::Str
            | Kind::Never
            | Kind::LogicInt
            | Kind::Nat
            | Kind::Prop
    )
}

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

pub(super) fn parts(store: &Types<'_>, t: Ty) -> Vec<Ty> {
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
        if g.closed
            || imp.bounds.iter().flat_map(head).any(mentions)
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
    classes: Vec<(Ty, bool, bool)>,
    markers: Vec<(Ty, Marker)>,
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
        for (g, &arg) in imp.generics.iter().zip(args) {
            for c in Marker::OTHER {
                if c.given(g) {
                    self.markers.push((arg, c));
                }
            }
            if g.kind == GenericKind::Type && (g.copy || !g.maybe_linear) {
                self.classes.push((arg, g.copy, !g.maybe_linear));
            }
        }
        self.conditions
            .extend(imp.bounds.iter().map(|b| at(store, b, args)));
        for e in &imp.equalities {
            let pair = (store.subst(e.projection, args), store.subst(e.value, args));
            if pair.0 != pair.1 {
                self.equalities.push(pair)
            }
        }
    }

    // Two requirements for the same output are equations on the whole
    // region. Resolving one may give another projection a concrete receiver.
    fn bindings(&mut self, sigs: &Sigs, store: &mut Types<'_>) -> Result<bool, String> {
        if self.equalities.is_empty() {
            return Ok(true);
        }
        let solver = Solver::new(sigs, None);
        for _ in 0..=self.subst.len() {
            let before = self.subst.clone();
            let mut outputs = HashMap::new();
            for i in 0..self.equalities.len() {
                let (projection, value) = self.equalities[i];
                let projection = store.subst(projection, &self.subst);
                let left = solver.resolve(store, projection, 0);
                let value = store.subst(value, &self.subst);
                let right = solver.resolve(store, value, 0);
                let known = if matches!(store.kind(left), Kind::Associated(..))
                    && crate::projection::structural_source(sigs, store, left).is_none()
                {
                    let Some(other) = outputs.insert(left, right) else {
                        continue;
                    };
                    other
                } else {
                    left
                };
                if !self.intersect(sigs, store, &[known], &[right])? {
                    return Ok(false);
                }
            }
            if before == self.subst {
                return Ok(true);
            }
        }
        Err(LIMIT.into())
    }

    // Robinson unification on both headers. Eliminate each variable from
    // the whole substitution, including other guard subjects and bounds.
    fn intersect(
        &mut self,
        sigs: &Sigs,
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
                    if x == y => {}
                (Kind::Associated(..), _) | (_, Kind::Associated(..)) => {
                    // Only structural model heads are injective (RFC 0072).
                    let source = |t| crate::projection::structural_source(sigs, store, t);
                    match (source(a), source(b)) {
                        (Some(x), Some(y)) => {
                            todo.push((x, y));
                            continue;
                        }
                        (Some(_), None) if !matches!(store.kind(b), Kind::Associated(..)) => {
                            return Ok(false);
                        }
                        (None, Some(_)) if !matches!(store.kind(a), Kind::Associated(..)) => {
                            return Ok(false);
                        }
                        _ => {
                            return Err(
                                "cannot determine whether these associated types coincide".into()
                            );
                        }
                    }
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

struct Search<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
}
impl Search<'_, '_> {
    fn intrinsic(&self, id: ItemId) -> bool {
        self.sigs.met_by_every(id)
            || self.sigs.typed_trait == Some(id)
            || self.reader.is_lang(id, "fungible")
            || self.reader.universal(id)
    }
    fn candidates(&self, id: ItemId, receiver: Kind) -> impl Iterator<Item = &ImplSig> {
        self.sigs
            .impls_of_trait
            .get(&id)
            .into_iter()
            .flat_map(move |ids| ids.for_receiver(receiver))
            .map(|id| &self.sigs.impls[id.0 as usize])
    }
    fn absent(
        &self,
        store: &mut Types<'_>,
        anchor: &ImplSig,
        guards: Vec<(usize, ItemId)>,
        markers: &[(usize, Marker)],
    ) -> Result<bool, String> {
        let mut first = Region::default();
        let original = first.include(store, anchor)?;
        for &(slot, c) in markers {
            let t = original[slot];
            match c {
                Marker::Copy | Marker::Discard => first.classes.push((t, c == Marker::Copy, true)),
                _ => first.markers.push((t, c)),
            }
        }
        let mut todo = vec![(first, guards)];
        let mut budget = BOUND_LIMIT;
        while let Some((mut region, mut guards)) = todo.pop() {
            if !region.bindings(self.sigs, store)? {
                continue;
            }
            let actual = original
                .iter()
                .map(|&t| store.subst(t, &region.subst))
                .collect::<Vec<_>>();
            // Delay free subjects: a later constructed guard may fix one.
            let next = guards
                .iter()
                .position(|&(i, _)| closed(store.kind(actual[i])));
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
                    if !branch.intersect(self.sigs, store, &[actual[i]], &candidate)? {
                        continue;
                    }
                    uniform(self.sigs, store, imp)?;
                    todo.push((branch, guards.clone()));
                }
                continue;
            }
            let before = region.subst.clone();
            if !self.prerequisites(store, &mut region, &mut budget)?
                || !region.bindings(self.sigs, store)?
            {
                continue;
            }
            if before != region.subst {
                todo.push((region, guards));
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

            let mut facts = assumed;
            facts.extend(
                region
                    .conditions
                    .iter()
                    .map(|g| at(store, g, &region.subst)),
            );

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

            if self.reduce_classes(store, anchor.file, &region, &mut scope, &facts)? {
                return Ok(false);
            }
        }
        Ok(true)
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
                || self.intrinsic(g.interface)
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
                *budget = budget.checked_sub(1).ok_or(LIMIT)?;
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
                    if probe.intersect(self.sigs, store, &actual, &candidate)? {
                        uniform(self.sigs, store, imp)?;
                        possible = true;
                    }
                }
            }
            if !possible && g.arguments.is_empty() && closed(store.kind(g.receiver)) {
                return Ok(false);
            }
            if let Some((imp, args)) = full {
                region.assume(store, imp, &args);
            }
        }
        Ok(true)
    }

    // Ordinary class rules are conjunctions of requirements on fields.
    // Test the strongest assignment first to distinguish impossibility,
    // then relax one parameter at a time to find the necessary conjuncts.
    // This uses the ordinary rules for Drop, unions, and unused parameters.
    fn reduce_classes(
        &self,
        store: &mut Types<'_>,
        file: FileId,
        region: &Region,
        scope: &mut [Generic],
        facts: &[Goal],
    ) -> Result<bool, String> {
        for &(arg, c) in &region.markers {
            let arg = store.subst(arg, &region.subst);
            let t = Solver::new(self.sigs, None).resolve(store, arg, 0);
            let Some(ns) = c.parameters(self.sigs, store, t)? else {
                if super::names_associated(store, t) {
                    continue;
                }
                return Ok(false);
            };
            for n in ns {
                c.apply(&mut scope[n]);
            }
        }
        for &(arg, copy, discard) in &region.classes {
            let arg = store.subst(arg, &region.subst);
            let t = Solver::new(self.sigs, None).resolve(store, arg, 0);
            if let Kind::Param(i) = store.kind(t) {
                scope[i as usize].copy |= copy;
                scope[i as usize].maybe_linear &= !discard;
                continue;
            }
            if let Kind::Associated(id, ..) = store.kind(t) {
                // A symbolic projection can acquire stronger classes at
                // instantiation. Its lack of a guarantee proves no exclusion.
                if Some(id) == self.sigs.model_trait
                    || crate::projection::structural_source(self.sigs, store, t).is_none()
                {
                    continue;
                }
            }
            let holds = |params: &[Generic]| {
                crate::queries::associated_value_classes(
                    self.reader,
                    self.sigs,
                    store,
                    (file, params, facts),
                    t,
                    copy,
                    discard,
                )
                .map(|missing| missing.is_none())
                .map_err(|_| "cannot determine the class requirements of this region".to_string())
            };
            if holds(scope)? {
                continue;
            }
            let mut best = scope.to_vec();
            let mut vars = super::params(store, scope, &[t]);
            vars.sort_unstable();
            vars.dedup();
            for &i in &vars {
                best[i].copy = true;
                best[i].maybe_linear = false;
            }
            if !holds(&best)? {
                if super::names_associated(store, t) {
                    continue;
                }
                return Ok(false);
            }
        }
        Ok(true)
    }
}
