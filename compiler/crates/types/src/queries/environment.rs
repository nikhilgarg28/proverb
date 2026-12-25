//! Checked evidence and associated normalization. No caller-specific facts are
//! added to a template's declared scope.

use super::catalog::Catalog;
use super::matching::{self, Match};
use super::model::*;
use super::substitute::Substitution;
use proverb_resolve::ItemId;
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
            Ty::Assoc(..) => self.query(Query::Projection(t.clone()), |this| this.projection(t)),
            _ => self.parts(t),
        }
    }
}

/// What holds of types in one scope, by the package's declarations.
pub struct Environment<'p> {
    catalog: &'p Catalog,
    scope: &'p Scope,
    queries: Vec<Query>,
    /// Only completed successful derivations: one in progress and one that
    /// failed never answer a later question.
    proven: Vec<(TraitApplication, Evidence<'p>)>,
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
        }
    }
    fn query<T>(&mut self, q: Query, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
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
                Ty::ExternFn(args, result) => {
                    args.iter().for_each(|t| projections(t, out));
                    projections(result, out);
                }
                Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => projections(t, out),
                Ty::FnPtr(args, result) => {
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
    pub fn evidence(&mut self, a: &TraitApplication) -> Result<Evidence<'p>> {
        if self.bound_evidence(a) {
            return Ok(Evidence::Bound);
        }
        if let Some((_, answer)) = self.proven.iter().find(|(goal, _)| goal == a) {
            return Ok(answer.clone());
        }
        let answer = self.query(Query::Evidence(a.clone()), |this| {
            let a = this.normalize_application(a)?;
            if this.bound_evidence(&a) || this.normalized_bound_evidence(&a) {
                return Ok(Evidence::Bound);
            }
            if let Some(parts) = this.components(&a) {
                let met = parts.iter().map(|part| this.evidence(part));
                return Ok(Evidence::Components(met.collect::<Result<_>>()?));
            }
            let (d, m) = matching::select(this.catalog.candidates(&a), &a)?;
            if m.constraints.iter().any(|(lhs, rhs)| lhs != rhs) {
                return Err("logical indices do not agree".into());
            }
            for parameter in &d.parameters {
                let t = m
                    .substitution
                    .types
                    .get(parameter.name)
                    .ok_or("an implementation parameter is undetermined")?;
                this.meets_classes(parameter, t)?;
            }
            let nested = d.bounds.iter();
            let nested = nested.map(|b| this.evidence(&m.substitution.application(b)));
            Ok(Evidence::Implementation(Rc::new(Selected {
                declaration: d,
                nested: nested.collect::<Result<_>>()?,
                matched: m,
            })))
        })?;
        self.proven.push((a.clone(), answer.clone()));
        Ok(answer)
    }
    /// Concrete declarations used by successful evidence queries, including
    /// prerequisites. A declared bound needs no concrete implementation here.
    pub fn selected_implementations(&self) -> impl Iterator<Item = &'p ImplDecl> + '_ {
        self.proven
            .iter()
            .filter_map(|(_, evidence)| match evidence {
                Evidence::Bound | Evidence::Components(_) => None,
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
        match self.evidence(&app)? {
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
        const PLAIN: Classes = Classes {
            copy: true,
            discard: true,
        };
        self.query(Query::Classes(t.clone()), |this| {
            let ty = this.normalize(t)?;
            Ok(match &ty {
                Ty::Param(p) => {
                    let p = this.parameter(*p)?;
                    Classes {
                        copy: p.copy,
                        discard: p.discard,
                    }
                }
                Ty::Assoc(id, _, _, _, member, _) => {
                    let a = this.associated(*id, *member)?;
                    Classes {
                        copy: a.copy,
                        discard: a.discard,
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
                    }
                    c
                }
                Ty::Apply(Data::Item(id), args, indices) => {
                    let d = this.data(*id, args, indices)?;
                    let subst = Substitution::of(&d.parameters, args, &d.indices, indices);
                    let mut c = Classes {
                        copy: d.copy,
                        discard: d.discard,
                    };
                    for f in &d.fields {
                        let f = this.classes(&subst.ty(f))?;
                        c.copy &= f.copy;
                        c.discard &= d.drops || f.discard;
                    }
                    c
                }
            })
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
                self.evidence(&a)?;
            }
            Ty::Ptr(u) | Ty::Array(u, _) | Ty::Slice(u) => self.well_formed(u)?,
            Ty::FnPtr(ps, r) => {
                for (_, t) in ps {
                    self.well_formed(t)?;
                }
                self.well_formed(r)?;
            }
            Ty::ExternFn(ps, r) => {
                for t in ps {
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
        };
        let var = |i| Term::Var(Param::At(i));
        let wrapper = |i| Ty::Apply(WRAP, [Ty::Param(Param::At(i))].into(), List::new());
        // impl<T: Show<k>, k> Show<k> for Wrap<T>
        let catalog = Catalog::of_trait(
            TraitDecl {
                id: SHOW,
                fungible: false,
                scope: false,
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
