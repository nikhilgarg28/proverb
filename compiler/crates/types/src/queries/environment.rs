//! Checked evidence and associated normalization. No caller-specific facts are
//! added to a template's declared scope.

use super::catalog::Catalog;
use super::matching::{self, Match};
use super::model::*;
use super::substitute::Substitution;
use crate::founded::{BOUND_LIMIT, DEPTH_LIMIT, SIZE_LIMIT};
use proverb_resolve::ItemId;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

use proverb_layered::List;

type Result<T> = std::result::Result<T, String>;

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct Scope {
    pub parameters: Vec<TypeParameter>,
    pub bounds: Vec<TraitApplication>,
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Classes {
    pub copy: bool,
    pub discard: bool,
    /// Dropping it runs nothing (`values.drop.union`).
    pub plain: bool,
}

/// How many bounds the evidence of a goal follows, each occurrence counted:
/// a property of the goal and its scope, kept with a remembered answer.
#[derive(Default, Clone, Copy)]
struct Cost {
    /// the projected bounds, and every bound under one
    counted: u32,
    /// every bound
    all: u32,
    /// the most bounds that lie one under another
    height: u32,
}

impl Cost {
    fn add(&mut self, other: Cost) {
        self.counted = self.counted.saturating_add(other.counted);
        self.all = self.all.saturating_add(other.all);
        self.height = self.height.max(other.height);
    }
}

#[derive(PartialEq, Eq)]
enum Query {
    Evidence(TraitApplication),
    Classes(Ty),
    Projection(Ty),
}

#[derive(Clone)]
pub enum Evidence<'p> {
    Bound,
    /// that each component of a tuple meets the trait, which the compiler
    /// then implements for it ([`TraitDecl::componentwise`])
    Components(Rc<[Evidence<'p>]>),
    /// that a type is `Discard`, for `Drop`: the compiler supplies a `drop`
    /// that needs and gives nothing (`values.drop.discard`)
    Supplied,
    Implementation(Rc<Selected<'p>>),
}

/// An implementation at the arguments that match a goal.
pub struct Selected<'p> {
    pub declaration: &'p ImplDecl,
    matched: Match,
    /// what meets each of its own bounds
    pub nested: Vec<Evidence<'p>>,
}

/// Work out the projections in a type.
impl Change for Environment<'_> {
    type Error = String;
    fn ty(&mut self, t: &Ty) -> Result<Option<Ty>> {
        match t {
            // Heads alone decide under a projected bound, and each definition
            // names smaller types, so no cycle is possible.
            Ty::Assoc(..) if self.counting => self.projection(t),
            Ty::Assoc(..) => self.query(Query::Projection(t.clone()), |this| this.projection(t)),
            _ => self.parts(t),
        }
    }
}

/// Whether a type parameter is in `t`.
fn has_parameter(t: &Ty) -> bool {
    match t {
        Ty::Param(_) => true,
        Ty::Assoc(_, receiver, types, ..) => {
            has_parameter(receiver) || types.iter().any(has_parameter)
        }
        Ty::Apply(_, types, _) => types.iter().any(has_parameter),
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => has_parameter(t),
        Ty::FnPtr(types, r) => has_parameter(r) || types.iter().any(|(_, t)| has_parameter(t)),
        Ty::ExternFn(types, r) => has_parameter(r) || types.iter().any(|(_, t)| has_parameter(t)),
        Ty::Atom(_) => false,
    }
}
/// What holds of types in one scope, by the package's declarations.
pub struct Environment<'p> {
    catalog: &'p Catalog,
    scope: &'p Scope,
    queries: Vec<Query>,
    /// Only completed successful derivations: one in progress and one that
    /// failed never answer a later question.
    proven: Vec<(TraitApplication, Evidence<'p>, Cost)>,
    /// the cost so far of the goal being answered
    cost: Cost,
    /// what the whole search has counted so far
    spent: u32,
    /// the search is under a projected bound, so every bound counts
    counting: bool,
    /// how many bounds, from the first projected one, the goal being
    /// answered lies under
    depth: u32,
    /// The goals under a projected bound that this search has answered, and
    /// those it is answering (`None`). A search meets many more goals there
    /// than elsewhere, so these are found by hash.
    counted: HashMap<TraitApplication, Option<(Evidence<'p>, Cost)>>,
    /// the classes of the types met under a projected bound: each goal there
    /// tends to hold the types of the one before
    classed: HashMap<Ty, Classes>,
    /// the search passed a limit: nothing it asks is answered any more
    endless: bool,
    /// a type that [`Self::send`] came to is too large to look at, so it was
    /// taken not to have `Send`
    too_large: bool,
}
impl<'p> Environment<'p> {
    /// The declarations that `scope` and the questions name must have been
    /// required of `catalog` ([`Catalog::require`]).
    pub fn new(catalog: &'p Catalog, scope: &'p Scope) -> Self {
        Self {
            catalog,
            scope,
            queries: vec![],
            proven: vec![],
            cost: Cost::default(),
            spent: 0,
            counting: false,
            depth: 0,
            counted: HashMap::new(),
            classed: HashMap::new(),
            endless: false,
            too_large: false,
        }
    }
    /// Whether an answer of [`Self::send`] comes from the size of a type.
    pub fn too_large(&self) -> bool {
        self.too_large
    }
    fn query<T>(&mut self, q: Query, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.queries.is_empty() {
            self.begin();
        }
        if self.queries.contains(&q) {
            return Err("cyclic evidence, class or associated-type query".into());
        }
        self.queries.push(q);
        let result = f(self);
        self.queries.pop();
        result
    }
    fn interface(&self, id: ItemId) -> Result<&'p TraitDecl> {
        self.catalog
            .interface(id)
            .ok_or_else(|| "unknown trait".into())
    }
    fn associated(&self, id: ItemId, member: u32) -> Result<&'p AssociatedDecl> {
        self.interface(id)?
            .associated(member)
            .ok_or_else(|| "unknown associated type".into())
    }
    /// The requirements of a bound's trait, at the bound's arguments.
    fn supertraits(&self, b: &TraitApplication) -> impl Iterator<Item = TraitApplication> + use<> {
        let implied: Vec<_> = self.catalog.interface(b.interface).map_or(vec![], |d| {
            if d.bounds.is_empty() {
                return vec![];
            }
            let subst = Substitution::of_trait(d, b);
            d.bounds.iter().map(|b| subst.application(b)).collect()
        });
        implied.into_iter()
    }
    fn direct_bound_evidence(
        &self,
        goal: &TraitApplication,
        mut pending: Vec<TraitApplication>,
    ) -> bool {
        let mut seen = vec![];
        while let Some(b) = pending.pop() {
            if &b == goal {
                return true;
            }
            if seen.contains(&b) {
                continue;
            }
            pending.extend(self.supertraits(&b));
            seen.push(b);
        }
        false
    }
    /// Only inspect projections already present in the goal. Each parent
    /// application is smaller syntax; never enumerate all possible outputs of
    /// a known bound. Concrete implementations are handled by normalization.
    fn associated_candidates(
        &self,
        goal: &TraitApplication,
    ) -> Vec<(TraitApplication, Vec<TraitApplication>)> {
        fn projections<'a>(t: &'a Ty, out: &mut Vec<&'a Ty>) {
            match t {
                Ty::Assoc(_, receiver, args, ..) => {
                    out.push(t);
                    projections(receiver, out);
                    args.iter().for_each(|t| projections(t, out));
                }
                Ty::Apply(_, args, _) => args.iter().for_each(|t| projections(t, out)),
                Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => projections(t, out),
                Ty::FnPtr(args, result) | Ty::ExternFn(args, result) => {
                    args.iter().for_each(|(_, t)| projections(t, out));
                    projections(result, out);
                }
                Ty::Param(_) | Ty::Atom(_) => {}
            }
        }
        let mut written = vec![];
        projections(&goal.receiver, &mut written);
        goal.types.iter().for_each(|t| projections(t, &mut written));
        let mut candidates = vec![];
        for t in written {
            let Ty::Assoc(id, receiver, args, indices, member, own) = t else {
                unreachable!()
            };
            let Some(tr) = self.catalog.interface(*id) else {
                continue;
            };
            let Some(assoc) = tr.associated(*member) else {
                continue;
            };
            if args.len() != tr.parameters.len()
                || indices.len() != tr.indices.len()
                || own.len() != assoc.indices.len()
            {
                continue;
            }
            let parent = TraitApplication {
                interface: *id,
                receiver: Ty::clone(receiver),
                types: args.clone(),
                indices: indices.clone(),
            };
            let subst = Substitution::of_trait(tr, &parent).at_member(&assoc.indices, own);
            let promises = assoc.bounds.iter().map(|b| subst.application(b)).collect();
            candidates.push((parent, promises));
        }
        candidates
    }
    /// `Typed` by the type's structure (`logic.typeid`), as the type checker
    /// decides it (`Sigs::typed_parts`): no logical indices, no function
    /// pointers, and every type argument `Typed` in turn.
    fn typed_evidence(&mut self, a: &TraitApplication) -> Result<Evidence<'p>> {
        let parts: Vec<&Ty> = match &a.receiver {
            Ty::Atom(kind) if !kind.logical() => vec![],
            Ty::Ptr(t) | Ty::Slice(t) => vec![t],
            Ty::Array(t, n) => vec![t, n],
            Ty::Apply(Data::Tuple, types, _) => types.iter().collect(),
            Ty::Apply(Data::Item(id), types, indices)
                if indices.is_empty()
                    && self.catalog.data(*id).is_some_and(|d| d.indices.is_empty()) =>
            {
                types.iter().collect()
            }
            // a parameter has one by a bound alone, which was looked for
            // already with its supertraits (`Corp: Typed`)
            _ => return Err("the receiver has no type key".into()),
        };
        for part in parts {
            self.evidence(&TraitApplication {
                receiver: part.clone(),
                ..a.clone()
            })?;
        }
        Ok(Evidence::Bound)
    }
    pub fn bound_evidence(&self, goal: &TraitApplication) -> bool {
        if self.direct_bound_evidence(goal, self.scope.bounds.clone()) {
            return true;
        }
        self.associated_candidates(goal)
            .into_iter()
            .any(|(parent, promises)| {
                self.direct_bound_evidence(goal, promises) && self.bound_evidence(&parent)
            })
    }
    /// Compare only relevant declared applications after normalization, inside
    /// the evidence query's cycle guard. Never infer a declaration from an output.
    fn normalized_bound_evidence(&mut self, goal: &TraitApplication) -> bool {
        let mut pending = self.scope.bounds.clone();
        for (parent, promises) in self.associated_candidates(goal) {
            if matches!(self.evidence(&parent), Ok(Evidence::Bound)) {
                pending.extend(promises);
            }
        }
        let mut seen = vec![];
        while let Some(b) = pending.pop() {
            if seen.contains(&b) {
                continue;
            }
            if b.interface == goal.interface
                && b.types.len() == goal.types.len()
                && self
                    .normalize_application(&b)
                    .is_ok_and(|candidate| &candidate == goal)
            {
                return true;
            }
            pending.extend(self.supertraits(&b));
            seen.push(b);
        }
        false
    }
    fn normalize_application(&mut self, a: &TraitApplication) -> Result<TraitApplication> {
        Ok(TraitApplication {
            interface: a.interface,
            receiver: self.normalize(&a.receiver)?,
            types: self.types(&a.types)?.unwrap_or_else(|| a.types.clone()),
            indices: a.indices.clone(),
        })
    }
    /// What the compiler's own implementation of a trait for a tuple asks of
    /// its components, where there is one.
    fn components(&self, a: &TraitApplication) -> Option<Vec<TraitApplication>> {
        let Ty::Apply(Data::Tuple, parts, _) = &a.receiver else {
            return None;
        };
        let component = |part: &Ty| TraitApplication {
            receiver: part.clone(),
            ..a.clone()
        };
        (parts.len() >= 2 && self.catalog.interface(a.interface)?.componentwise())
            .then(|| parts.iter().map(component).collect())
    }
    /// Whether the last search passed a limit, so that its goal is an error
    /// rather than an unmet requirement.
    pub fn endless(&self) -> bool {
        self.endless
    }
    fn begin(&mut self) {
        (self.cost, self.spent, self.endless) = (Cost::default(), 0, false);
        self.depth = 0;
        self.counted.clear();
        self.classed.clear();
    }
    fn stop<T>(&mut self) -> Result<T> {
        self.endless = true;
        Err("the search for an implementation goes on too long".into())
    }
    /// Count `bounds` more, the deepest `height` under the goal being
    /// answered.
    fn spend(&mut self, bounds: u32, height: u32) -> Result<()> {
        self.spent = self.spent.saturating_add(bounds);
        if self.spent > BOUND_LIMIT
            || (self.counting && self.depth.saturating_add(height) > DEPTH_LIMIT)
        {
            return self.stop();
        }
        Ok(())
    }
    /// Under a projected bound a type has a limited size, also while an
    /// associated type is worked out.
    fn sized<'t>(&mut self, types: impl IntoIterator<Item = &'t Ty>) -> Result<()> {
        if !self.counting {
            return Ok(());
        }
        let mut left = SIZE_LIMIT;
        if types.into_iter().all(|t| fits(t, &mut left)) {
            Ok(())
        } else {
            self.stop()
        }
    }
    /// Follow one bound of an implementation, at the arguments found.
    fn follow(&mut self, b: &TraitApplication, projected: bool) -> Result<Evidence<'p>> {
        let outer = (self.cost, self.counting, self.depth);
        self.cost = Cost::default();
        self.counting |= projected;
        let counted = if self.counting {
            self.depth += 1;
            self.spend(1, 0)
                .and_then(|()| self.sized(std::iter::once(&b.receiver).chain(&b.types)))
        } else {
            Ok(())
        };
        let answer = counted.and_then(|()| self.evidence(b));
        let under = self.cost;
        (self.cost, self.counting, self.depth) = outer;
        let all = under.all.saturating_add(1);
        self.cost.add(Cost {
            counted: if projected { all } else { under.counted },
            all,
            height: under.height.saturating_add(1),
        });
        answer
    }
    /// The implementation that matches `a` by its head alone. Its parameters
    /// that only a binding fixes take the associated types they stand for
    /// (`core.check.impl.founded`).
    fn head(&mut self, a: &TraitApplication) -> Result<(&'p ImplDecl, Match)> {
        let (d, mut m) = matching::select(self.catalog.candidates(a), a)?;
        for (parameter, projection) in &d.fixed {
            let counting = std::mem::replace(&mut self.counting, true);
            let value = self.normalize(&m.substitution.ty(projection));
            self.counting = counting;
            m.substitution.types.insert(*parameter, value?);
        }
        Ok((d, m))
    }
    pub fn evidence(&mut self, a: &TraitApplication) -> Result<Evidence<'p>> {
        if self.queries.is_empty() {
            self.begin();
        } else if self.endless {
            return self.stop();
        }
        if self.bound_evidence(a) {
            return Ok(Evidence::Bound);
        }
        if self.counting {
            return self.counted_evidence(a);
        }
        if let Some((_, answer, cost)) = self.proven.iter().find(|(goal, ..)| goal == a) {
            let (answer, cost) = (answer.clone(), *cost);
            self.spend(cost.counted, 0)?;
            self.cost.add(cost);
            return Ok(answer);
        }
        let outer = std::mem::take(&mut self.cost);
        let answer = self.query(Query::Evidence(a.clone()), |this| this.derive(a));
        let cost = std::mem::replace(&mut self.cost, outer);
        self.cost.add(cost);
        let answer = answer?;
        self.proven.push((a.clone(), answer.clone(), cost));
        Ok(answer)
    }
    /// Evidence for a goal under a projected bound. One that needs itself
    /// follows bounds without end.
    fn counted_evidence(&mut self, a: &TraitApplication) -> Result<Evidence<'p>> {
        match self.counted.get(a) {
            Some(None) => return self.stop(),
            Some(Some((answer, cost))) => {
                let (answer, cost) = (answer.clone(), *cost);
                self.spend(cost.all, cost.height)?;
                self.cost.add(cost);
                return Ok(answer);
            }
            None => {}
        }
        self.counted.insert(a.clone(), None);
        let outer = std::mem::take(&mut self.cost);
        let answer = self.derive(a);
        let cost = std::mem::replace(&mut self.cost, outer);
        self.cost.add(cost);
        match answer {
            Ok(answer) => {
                self.counted.insert(a.clone(), Some((answer.clone(), cost)));
                Ok(answer)
            }
            Err(e) => {
                self.counted.remove(a);
                Err(e)
            }
        }
    }
    /// The evidence for `a` that its form gives: a bound in scope, or the one
    /// implementation whose head matches, if each of its bounds is met.
    fn derive(&mut self, a: &TraitApplication) -> Result<Evidence<'p>> {
        let a = self.normalize_application(a)?;
        if self.bound_evidence(&a) || self.normalized_bound_evidence(&a) {
            return Ok(Evidence::Bound);
        }
        if let Some(parts) = self.components(&a) {
            let met = parts.iter().map(|part| self.follow(part, false));
            return Ok(Evidence::Components(met.collect::<Result<_>>()?));
        }
        if self.interface(a.interface)?.typed {
            return self.typed_evidence(&a);
        }
        if self.supplies_drop(&a)? {
            return if self.classes(&a.receiver)?.discard {
                Ok(Evidence::Supplied)
            } else {
                Err("nothing drops a value of the receiver".into())
            };
        }
        let (d, m) = self.head(&a)?;
        if m.constraints.iter().any(|(lhs, rhs)| lhs != rhs) {
            return Err("logical indices do not agree".into());
        }
        for parameter in &d.parameters {
            let t = m
                .substitution
                .types
                .get(parameter.name)
                .ok_or("an implementation parameter is undetermined")?;
            self.meets_classes(parameter, t)?;
        }
        let nested = d.bounds.iter().enumerate().map(|(i, b)| {
            let b = m.substitution.application(b);
            self.follow(&b, d.projected.contains(&i))
        });
        Ok(Evidence::Implementation(Rc::new(Selected {
            declaration: d,
            nested: nested.collect::<Result<_>>()?,
            matched: m,
        })))
    }
    /// Concrete declarations used by successful evidence queries, including
    /// prerequisites. A declared bound needs no concrete implementation here.
    pub fn selected_implementations(&self) -> impl Iterator<Item = &'p ImplDecl> + '_ {
        self.proven
            .iter()
            .filter_map(|(_, evidence, _)| match evidence {
                Evidence::Bound | Evidence::Components(_) | Evidence::Supplied => None,
                Evidence::Implementation(selected) => Some(selected.declaration),
            })
    }

    pub fn normalize(&mut self, t: &Ty) -> Result<Ty> {
        Ok(self.ty(t)?.unwrap_or_else(|| t.clone()))
    }
    /// What the projection `t` is, or None if it stays as it is written.
    fn projection(&mut self, t: &Ty) -> Result<Option<Ty>> {
        let Ty::Assoc(id, s, ts, is, member, own) = t else {
            unreachable!("a projection")
        };
        let (receiver, types) = (self.ty(s)?, self.types(ts)?);
        let changed = receiver.is_some() || types.is_some();
        let app = TraitApplication {
            interface: *id,
            receiver: receiver.unwrap_or_else(|| Ty::clone(s)),
            types: types.unwrap_or_else(|| ts.clone()),
            indices: is.clone(),
        };
        if self.associated(*id, *member)?.indices.len() != own.len() {
            return Err("wrong logical argument count".into());
        }
        // Under a projected bound the head alone decides: that the receiver
        // implements the trait is a requirement of its own
        // (`core.check.impl.founded.assoc`).
        let evidence = if self.counting {
            self.sized(std::iter::once(&app.receiver).chain(&app.types))?;
            if self.bound_evidence(&app) || self.normalized_bound_evidence(&app) {
                Evidence::Bound
            } else if self.components(&app).is_some() {
                Evidence::Components([].into())
            } else if self.supplies_drop(&app)? {
                Evidence::Supplied
            } else {
                let (declaration, matched) = self.head(&app)?;
                Evidence::Implementation(Rc::new(Selected {
                    declaration,
                    matched,
                    nested: vec![],
                }))
            }
        } else {
            self.evidence(&app)?
        };
        match evidence {
            Evidence::Bound => Ok(changed.then(|| {
                Ty::Assoc(
                    *id,
                    Arc::new(app.receiver),
                    app.types,
                    app.indices,
                    *member,
                    own.clone(),
                )
            })),
            Evidence::Components(_) => {
                let parts = self.components(&app).unwrap_or_default();
                let values = parts.into_iter().enumerate().map(|(j, part)| {
                    let own = own.iter().map(|k| Term::Part(j, Box::new(k.clone())));
                    Ty::Assoc(
                        *id,
                        Arc::new(part.receiver),
                        part.types,
                        part.indices,
                        *member,
                        own.collect(),
                    )
                });
                let parts = Ty::Apply(Data::Tuple, values.collect(), List::new());
                self.normalize(&parts).map(Some)
            }
            Evidence::Supplied => Ok(Some(Ty::Apply(Data::Tuple, List::new(), List::new()))),
            Evidence::Implementation(selected) => {
                let definition = (selected.declaration.associated.iter())
                    .find(|a| a.token == *member)
                    .ok_or("missing associated type")?;
                let subst = selected.matched.substitution.clone();
                let subst = subst.at_member(&definition.indices, own);
                self.normalize(&subst.ty(&definition.value)).map(Some)
            }
        }
    }
    pub fn classes(&mut self, t: &Ty) -> Result<Classes> {
        if !self.counting {
            return self.derive_classes(t);
        }
        if let Some(c) = self.classed.get(t) {
            return Ok(*c);
        }
        let c = self.derive_classes(t)?;
        self.classed.insert(t.clone(), c);
        Ok(c)
    }
    fn derive_classes(&mut self, t: &Ty) -> Result<Classes> {
        const PLAIN: Classes = Classes {
            copy: true,
            discard: true,
            plain: true,
        };
        // the model of a value is copied as a proof is, whichever it is
        if let Ty::Assoc(id, ..) = t
            && self.interface(*id)?.model
        {
            return Ok(PLAIN);
        }
        self.query(Query::Classes(t.clone()), |this| {
            let ty = this.normalize(t)?;
            Ok(match &ty {
                Ty::Param(p) => {
                    let p = this.parameter(*p)?;
                    Classes {
                        copy: p.copy,
                        discard: p.discard,
                        plain: p.copy,
                    }
                }
                Ty::Assoc(id, ..) if this.interface(*id)?.model => PLAIN,
                Ty::Assoc(id, _, _, _, member, _) => {
                    let a = this.associated(*id, *member)?;
                    Classes {
                        copy: a.copy,
                        discard: a.discard,
                        plain: a.copy,
                    }
                }
                Ty::Atom(_) | Ty::Ptr(_) | Ty::FnPtr(..) | Ty::ExternFn(..) => PLAIN,
                Ty::Array(u, _) => this.classes(u)?,
                Ty::Slice(_) => Classes::default(),
                Ty::Apply(Data::Arrow, ..) => PLAIN,
                Ty::Apply(Data::Tuple, parts, _) => {
                    let mut c = PLAIN;
                    for t in parts {
                        let part = this.classes(t)?;
                        c.copy &= part.copy;
                        c.discard &= part.discard;
                        c.plain &= part.plain;
                    }
                    c
                }
                Ty::Apply(Data::Item(id), args, indices) => {
                    let d = this.data(*id, args, indices)?;
                    let subst = Substitution::of(&d.parameters, args, &d.indices, indices);
                    let mut c = Classes {
                        copy: d.copy,
                        discard: d.discard,
                        plain: d.discard && d.drops.is_none(),
                    };
                    if let Some(own) = &d.drops {
                        c.discard = d.discard && this.drops_freely(own, &subst);
                    }
                    for f in &d.fields {
                        let f = this.classes(&subst.ty(f))?;
                        c.copy &= f.copy;
                        c.discard &= d.drops.is_some() || f.discard;
                        c.plain &= f.plain;
                    }
                    if d.union {
                        c.discard = c.plain;
                    }
                    c
                }
            })
        })
    }
    /// Whether `Drop` of the receiver is the compiler's to supply: the type
    /// has no `drop` of its own. A tuple has one where a component is not
    /// `Discard`.
    fn supplies_drop(&mut self, a: &TraitApplication) -> Result<bool> {
        if !self.interface(a.interface)?.drop {
            return Ok(false);
        }
        Ok(match &a.receiver {
            Ty::Apply(Data::Item(id), ..) => {
                self.catalog.data(*id).is_none_or(|d| d.drops.is_none())
            }
            Ty::Apply(Data::Tuple, ..) => self.classes(&a.receiver)?.discard,
            _ => true,
        })
    }
    /// Whether a type's own `drop` applies, borrows nothing and gives
    /// nothing, at these arguments (`values.drop.discard`).
    fn drops_freely(&mut self, own: &OwnDrop, at: &Substitution) -> bool {
        let applies = (own.bounds.iter()).all(|b| self.evidence(&at.application(b)).is_ok());
        applies
            && own.contract.iter().all(|t| {
                let found = self.normalize(&at.ty(t));
                found.is_ok_and(|t| self.partless(&t))
            })
    }
    /// Whether a list of permissions has no parts (`perm.tuple.parts`).
    fn partless(&self, t: &Ty) -> bool {
        match t {
            Ty::Apply(Data::Tuple, parts, _) => parts.iter().all(|t| self.partless(t)),
            Ty::Apply(Data::Item(id), sides, _) => {
                self.catalog.data(*id).is_some_and(|d| d.merged)
                    && sides.iter().all(|t| self.partless(t))
            }
            _ => false,
        }
    }
    /// Whether `t` has `Send` (`types.class.send`). A parameter and an
    /// associated type that nothing fixes have it unless they are marked.
    pub fn send(&mut self, t: &Ty) -> Result<bool> {
        self.sends(t, &mut Vec::new())
    }
    /// Whether `receiver` meets a trait of [`Owners`]. None where that is up
    /// to what a parameter of the declaration stands for: one of the types is
    /// a parameter itself, or an implementation has this type constructor.
    fn decided(&mut self, interface: ItemId, receiver: &Ty, types: &[Ty]) -> Result<Option<bool>> {
        self.interface(interface)?;
        let a = TraitApplication {
            interface,
            receiver: receiver.clone(),
            types: types.iter().cloned().collect(),
            indices: List::new(),
        };
        match self.evidence(&a) {
            Ok(_) => return Ok(Some(true)),
            Err(e) if self.endless => return Err(e),
            Err(_) => {}
        }
        let all = || std::iter::once(receiver).chain(types);
        if all().any(|t| matches!(t, Ty::Param(_) | Ty::Assoc(..)))
            || all().any(has_parameter) && self.catalog.candidates(&a).next().is_some()
        {
            return Ok(None);
        }
        Ok(Some(false))
    }
    /// What a claim to memory says, or none where the declaration that holds
    /// it does not settle it (`types.owner`).
    pub fn claimed(
        &mut self,
        (right, by): (Right, Owners),
        args: &[Ty],
    ) -> Result<Option<Claimed<Ty>>> {
        macro_rules! settled {
            ($e:expr) => {
                match $e? {
                    Some(known) => known,
                    None => return Ok(None),
                }
            };
        }
        match (right, args) {
            (Right::State, [k, i, g]) => {
                let of = [k.clone(), i.clone()];
                let over = settled!(self.decided(by.over, g, &of));
                let exact = settled!(self.decided(by.exact, k, &[]));
                let sole = settled!(self.decided(by.sole, g, &of));
                let still = exact || settled!(self.decided(by.still, g, &of));
                let vouched = exact && over || settled!(self.decided(by.send_only, k, &[]));
                let names = if over {
                    let types = of.into_iter().collect();
                    let g = Arc::new(g.clone());
                    let t = Ty::Assoc(by.over, g, types, List::new(), by.named, List::new());
                    Some(self.named(&t)?)
                } else {
                    None
                };
                Ok(Some(Claimed {
                    shared: !sole,
                    opened: !still,
                    vouched,
                    names,
                }))
            }
            (Right::Stake, [_, k, ..]) => Ok(Some(Claimed {
                shared: true,
                opened: !settled!(self.decided(by.exact, k, &[])),
                vouched: settled!(self.decided(by.send_only, k, &[])),
                names: None,
            })),
            _ => Err("wrong generic argument count".into()),
        }
    }
    /// What the associated type `t` is defined as, not looked into further.
    pub fn named(&mut self, t: &Ty) -> Result<Named<Ty>> {
        let Ty::Assoc(id, receiver, types, indices, member, own) = t else {
            return Err("no associated type".into());
        };
        let a = TraitApplication {
            interface: *id,
            receiver: Ty::clone(receiver),
            types: types.clone(),
            indices: indices.clone(),
        };
        let Ok(Evidence::Implementation(selected)) = self.evidence(&a) else {
            return Ok(Named::Projection(t.clone()));
        };
        let definition = (selected.declaration.associated.iter())
            .find(|a| a.token == *member)
            .ok_or("missing associated type")?;
        let subst = selected.matched.substitution.clone();
        let subst = subst.at_member(&definition.indices, own);
        let value = subst.ty(&definition.value);
        Ok(Named::Defined(selected.declaration.source, *member, value))
    }
    /// `seen` has the associated types that are being looked up. One that
    /// leads to itself this way adds nothing.
    fn sends(&mut self, t: &Ty, seen: &mut Vec<Ty>) -> Result<bool> {
        Ok(match t {
            // a function owns nothing
            Ty::Atom(_) | Ty::FnPtr(..) | Ty::ExternFn(..) | Ty::Apply(Data::Arrow, ..) => true,
            Ty::Param(p) if self.scope.parameters.iter().any(|q| q.name == *p) => {
                self.parameter(*p)?.send
            }
            Ty::Param(_) => return Err("unbound type parameter".into()),
            Ty::Ptr(u) | Ty::Array(u, _) | Ty::Slice(u) => self.sends(u, seen)?,
            Ty::Apply(Data::Tuple, parts, _) => {
                for t in parts {
                    if !self.sends(t, seen)? {
                        return Ok(false);
                    }
                }
                true
            }
            Ty::Apply(Data::Item(id), args, indices) => {
                let d = self.data(*id, args, indices)?;
                if d.one_thread {
                    return Ok(false);
                }
                if let Some(claim) = d.claim {
                    return match self.claimed(claim, args)? {
                        Some(c) if c.vouched => match c.names {
                            Some(Named::Projection(t) | Named::Defined(_, _, t)) => {
                                self.sends(&t, seen)
                            }
                            None => Ok(true),
                        },
                        _ => Ok(false),
                    };
                }
                let subst = Substitution::of(&d.parameters, args, &d.indices, indices);
                for t in &d.reached {
                    let t = subst.ty(t);
                    if !self.sends(&t, seen)? {
                        return Ok(false);
                    }
                }
                true
            }
            Ty::Assoc(..) if seen.contains(t) => true,
            Ty::Assoc(..) if !fits(t, &mut { crate::send::LIMIT }) => {
                self.too_large = true;
                false
            }
            Ty::Assoc(..) => match self.normalize(t)? {
                Ty::Assoc(id, _, _, _, member, _) => self.associated(id, member)?.send,
                value => {
                    seen.push(t.clone());
                    self.sends(&value, seen)?
                }
            },
        })
    }
    fn parameter(&self, p: Param) -> Result<&'p TypeParameter> {
        self.scope
            .parameters
            .iter()
            .find(|q| q.name == p)
            .ok_or_else(|| "unbound type parameter".into())
    }
    fn data(&self, id: ItemId, args: &[Ty], indices: &[Term]) -> Result<&'p DataDecl> {
        let d = self.catalog.data(id).ok_or("unknown generic type")?;
        if d.parameters.len() != args.len() || d.indices.len() != indices.len() {
            return Err("wrong generic argument count".into());
        }
        Ok(d)
    }
    fn meets_classes(&mut self, p: &TypeParameter, t: &Ty) -> Result<()> {
        if p.copy || p.discard {
            let c = self.classes(t)?;
            if p.copy && !c.copy {
                return Err("Copy is required".into());
            }
            if p.discard && !c.discard {
                return Err("Discard is required".into());
            }
        }
        if p.send && !self.send(t)? {
            return Err("Send is required".into());
        }
        Ok(())
    }
    pub fn well_formed(&mut self, t: &Ty) -> Result<()> {
        match t {
            Ty::Param(p) => {
                self.parameter(*p)?;
            }
            Ty::Apply(data, args, indices) => {
                for t in args {
                    self.well_formed(t)?;
                }
                let Data::Item(id) = data else {
                    return Ok(());
                };
                let d = self.data(*id, args, indices)?;
                for (p, t) in d.parameters.iter().zip(args) {
                    self.meets_classes(p, t)?;
                }
                let subst = Substitution::of(&d.parameters, args, &d.indices, indices);
                for b in &d.bounds {
                    self.evidence(&subst.application(b))?;
                }
            }
            Ty::Assoc(id, s, ts, is, member, own) => {
                let a = TraitApplication {
                    interface: *id,
                    receiver: Ty::clone(s),
                    types: ts.clone(),
                    indices: is.clone(),
                };
                self.application_well_formed(&a)?;
                if self.associated(*id, *member)?.indices.len() != own.len() {
                    return Err("wrong logical argument count".into());
                }
                // every type has a model, which no evidence says
                if !self.interface(a.interface)?.model {
                    self.evidence(&a)?;
                }
            }
            Ty::Ptr(u) | Ty::Slice(u) => self.well_formed(u)?,
            Ty::Array(u, n) => {
                self.well_formed(u)?;
                self.well_formed(n)?;
            }
            Ty::FnPtr(ps, r) | Ty::ExternFn(ps, r) => {
                for (_, t) in ps {
                    self.well_formed(t)?;
                }
                self.well_formed(r)?;
            }
            Ty::Atom(_) => {}
        }
        Ok(())
    }
    pub fn application_well_formed(&mut self, a: &TraitApplication) -> Result<()> {
        let d = self.interface(a.interface)?;
        self.well_formed(&a.receiver)?;
        if d.send && !self.send(&a.receiver)? {
            return Err("Send is required of a trait's Self".into());
        }
        for t in &a.types {
            self.well_formed(t)?;
        }
        if d.parameters.len() != a.types.len() {
            return Err("wrong type argument count".into());
        }
        for (p, t) in d.parameters.iter().zip(&a.types) {
            self.meets_classes(p, t)?;
        }
        if d.indices.len() != a.indices.len() {
            return Err("wrong logical argument count".into());
        }
        Ok(())
    }
}

/// Whether `t` has at most `left` names and parameters, those subtracted
/// (the sizes of `core.check.impl.founded`).
fn fits(t: &Ty, left: &mut usize) -> bool {
    let Some(rest) = left.checked_sub(1) else {
        return false;
    };
    *left = rest;
    match t {
        Ty::Apply(_, ts, _) => ts.iter().all(|t| fits(t, left)),
        Ty::Assoc(_, s, ts, ..) => fits(s, left) && ts.iter().all(|t| fits(t, left)),
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => fits(t, left),
        Ty::FnPtr(ps, r) | Ty::ExternFn(ps, r) => {
            ps.iter().all(|(_, t)| fits(t, left)) && fits(r, left)
        }
        Ty::Param(_) | Ty::Atom(_) => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SHOW: ItemId = ItemId(0);
    const WRAP: Data = Data::Item(ItemId(1));

    fn obligation(receiver: Ty, index: Term) -> TraitApplication {
        TraitApplication {
            interface: SHOW,
            receiver,
            types: List::new(),
            indices: [index].into(),
        }
    }

    #[test]
    fn evidence_depends_on_scope_and_exact_index_identity() {
        let parameter = |i| TypeParameter {
            name: Param::At(i),
            copy: false,
            discard: false,
            send: true,
        };
        let var = |i| Term::Var(Param::At(i));
        let wrapper = |i| Ty::Apply(WRAP, [Ty::Param(Param::At(i))].into(), List::new());
        // impl<T: Show<k>, k> Show<k> for Wrap<T>
        let catalog = Catalog::of_trait(
            TraitDecl {
                id: SHOW,
                send: true,
                fungible: false,
                scope: false,
                typed: false,
                model: false,
                drop: false,
                parameters: vec![],
                indices: vec![Param::At(0)],
                bounds: vec![],
                associated: vec![],
            },
            vec![ImplDecl {
                source: crate::ImplId(0),
                parameters: vec![parameter(0)],
                indices: vec![Param::At(1)],
                application: obligation(wrapper(0), var(1)),
                bounds: vec![obligation(Ty::Param(Param::At(0)), var(1))],
                associated: vec![],
                projected: vec![],
                fixed: vec![],
            }],
        );
        let key = Term::Scope(1, ItemId(2));
        let goal = obligation(wrapper(3), key.clone());
        let scope = Scope {
            parameters: vec![parameter(3)],
            bounds: vec![obligation(Ty::Param(Param::At(3)), key)],
        };
        let mut solver = Environment::new(&catalog, &scope);
        assert!(solver.evidence(&goal).is_ok());
        assert!(solver.evidence(&goal).is_ok());
        for other in [Term::Scope(2, ItemId(2)), Term::Scope(1, ItemId(3))] {
            assert!(solver.evidence(&obligation(wrapper(3), other)).is_err());
        }
        assert!(solver.evidence(&goal).is_ok());
        assert_eq!(solver.selected_implementations().count(), 1);
        let missing = Scope {
            bounds: vec![],
            ..scope.clone()
        };
        assert!(
            Environment::new(&catalog, &missing)
                .evidence(&goal)
                .is_err()
        );
    }
}
