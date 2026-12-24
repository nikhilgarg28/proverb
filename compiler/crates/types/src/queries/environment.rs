//! Checked evidence and associated normalization. No caller-specific facts are
//! added to a template's declared scope.

use super::matching::{self, Match};
use super::model::*;
use super::substitute::Substitution;

type Result<T> = std::result::Result<T, String>;

#[derive(Default, Clone, PartialEq, Eq)]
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
    Evidence(TraitApplication, Scope),
    Classes(Ty, Scope),
    Projection(Ty, Scope),
}

#[derive(Clone)]
pub enum Evidence<'p> {
    Bound,
    Implementation(&'p ImplDecl, Match),
}

pub struct Environment<'p> {
    pub program: &'p Declarations,
    queries: Vec<Query>,
    proven_evidence: Vec<(TraitApplication, Scope, Evidence<'p>)>,
}
impl<'p> Environment<'p> {
    pub fn new(program: &'p Declarations) -> Self {
        Self {
            program,
            queries: vec![],
            proven_evidence: vec![],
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
            if let Some(d) = self.program.interfaces().find(|d| d.name == b.name) {
                let mut subst = Substitution::default();
                subst.types.insert("Self".into(), b.receiver.clone());
                subst.types.extend(
                    d.parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(b.types.iter().cloned()),
                );
                subst
                    .indices
                    .extend(d.indices.iter().cloned().zip(b.indices.iter().cloned()));
                pending.extend(d.bounds.iter().map(|b| subst.application(b)));
            }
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
                Ty::Assoc(_, receiver, args, _, _, _) => {
                    out.push(t);
                    projections(receiver, out);
                    for t in args {
                        projections(t, out);
                    }
                }
                Ty::Apply(_, args, _) | Ty::ExternFn(args, _) => {
                    for t in args {
                        projections(t, out);
                    }
                    if let Ty::ExternFn(_, result) = t {
                        projections(result, out);
                    }
                }
                Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => projections(t, out),
                Ty::FnPtr(args, result) => {
                    for (_, t) in args {
                        projections(t, out);
                    }
                    projections(result, out);
                }
                _ => {}
            }
        }
        let mut written = vec![];
        projections(&goal.receiver, &mut written);
        for t in &goal.types {
            projections(t, &mut written);
        }
        let mut candidates = vec![];
        for t in written {
            let Ty::Assoc(name, receiver, args, indices, member, own) = t else {
                unreachable!()
            };
            let Some(tr) = self.program.interfaces().find(|t| &t.name == name) else {
                continue;
            };
            let Some(assoc) = tr.associated.iter().find(|a| &a.name == member) else {
                continue;
            };
            if args.len() != tr.parameters.len()
                || indices.len() != tr.indices.len()
                || own.len() != assoc.indices.len()
            {
                continue;
            }
            let mut subst = Substitution::default();
            subst.types.insert("Self".into(), receiver.as_ref().clone());
            subst.types.extend(
                tr.parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .zip(args.iter().cloned()),
            );
            subst
                .indices
                .extend(tr.indices.iter().cloned().zip(indices.iter().cloned()));
            subst
                .indices
                .extend(assoc.indices.iter().cloned().zip(own.iter().cloned()));
            candidates.push((
                TraitApplication {
                    name: name.clone(),
                    receiver: receiver.as_ref().clone(),
                    types: args.clone(),
                    indices: indices.clone(),
                },
                assoc.bounds.iter().map(|b| subst.application(b)).collect(),
            ));
        }
        candidates
    }
    /// Whether trait `name` requires `wanted` of its receiver, through
    /// its supertraits.
    fn requires(&self, name: &str, wanted: &str, depth: usize) -> bool {
        if name == wanted {
            return true;
        }
        depth < 32
            && self
                .program
                .interfaces()
                .find(|d| d.name == name)
                .is_some_and(|d| {
                    d.bounds
                        .iter()
                        .any(|b| self.requires(&b.name, wanted, depth + 1))
                })
    }
    fn typed_evidence(&mut self, scope: &Scope, a: &TraitApplication) -> Result<Evidence<'p>> {
        let parts: Vec<Ty> = match &a.receiver {
            Ty::Bool | Ty::Unit | Ty::Number(_) => vec![],
            Ty::Ptr(t) | Ty::Slice(t) => vec![(**t).clone()],
            Ty::Array(t, n) => vec![(**t).clone(), (**n).clone()],
            Ty::Apply(name, types, indices) => {
                let indexed = self
                    .program
                    .structure(name)
                    .is_some_and(|d| !d.indices.is_empty());
                if !indices.is_empty() || indexed || name == super::ARROW {
                    return Err(format!("{}: {name} has no type key", a.name));
                }
                types.clone()
            }
            // a parameter by a bound whose trait requires `Typed`
            // (`Corp: Typed`); the direct bound was looked for already
            Ty::Param(_) | Ty::Assoc(..) => {
                let implied = scope
                    .bounds
                    .iter()
                    .filter(|b| b.receiver == a.receiver)
                    .any(|b| self.requires(&b.name, &a.name, 0));
                return if implied {
                    Ok(Evidence::Bound)
                } else {
                    Err(format!(
                        "{}: the parameter is not known to have a type key",
                        a.name
                    ))
                };
            }
            _ => return Err(format!("{}: the receiver has no type key", a.name)),
        };
        for t in parts {
            let part = TraitApplication {
                name: a.name.clone(),
                receiver: t,
                types: vec![],
                indices: vec![],
            };
            self.evidence(scope, &part)?;
        }
        Ok(Evidence::Bound)
    }
    pub fn bound_evidence(&self, scope: &Scope, goal: &TraitApplication) -> bool {
        if self.direct_bound_evidence(goal, scope.bounds.clone()) {
            return true;
        }
        self.associated_candidates(goal)
            .into_iter()
            .any(|(parent, promises)| {
                self.direct_bound_evidence(goal, promises) && self.bound_evidence(scope, &parent)
            })
    }
    /// Compare only relevant declared applications after normalization, inside
    /// the evidence query's cycle guard. Never infer a declaration from an output.
    fn normalized_bound_evidence(&mut self, scope: &Scope, goal: &TraitApplication) -> bool {
        let mut pending = scope.bounds.clone();
        for (parent, promises) in self.associated_candidates(goal) {
            if matches!(self.evidence(scope, &parent), Ok(Evidence::Bound)) {
                pending.extend(promises);
            }
        }
        let mut seen = vec![];
        while let Some(b) = pending.pop() {
            if seen.contains(&b) {
                continue;
            }
            if b.name == goal.name && b.types.len() == goal.types.len() {
                let normalized: Result<TraitApplication> = (|| {
                    Ok(TraitApplication {
                        name: b.name.clone(),
                        receiver: self.normalize(scope, &b.receiver)?,
                        types: b
                            .types
                            .iter()
                            .map(|t| self.normalize(scope, t))
                            .collect::<Result<_>>()?,
                        indices: b.indices.clone(),
                    })
                })();
                if let Ok(candidate) = normalized
                    && &candidate == goal
                {
                    return true;
                }
            }
            if let Some(d) = self.program.interfaces().find(|d| d.name == b.name) {
                let mut subst = Substitution::default();
                subst.types.insert("Self".into(), b.receiver.clone());
                subst.types.extend(
                    d.parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(b.types.iter().cloned()),
                );
                subst
                    .indices
                    .extend(d.indices.iter().cloned().zip(b.indices.iter().cloned()));
                pending.extend(d.bounds.iter().map(|b| subst.application(b)));
            }
            seen.push(b);
        }
        false
    }
    pub fn evidence(&mut self, scope: &Scope, a: &TraitApplication) -> Result<Evidence<'p>> {
        if self.bound_evidence(scope, a) {
            return Ok(Evidence::Bound);
        }
        if let Some((_, _, answer)) = self
            .proven_evidence
            .iter()
            .find(|(goal, context, _)| goal == a && context == scope)
        {
            return Ok(answer.clone());
        }
        let answer = self.query(Query::Evidence(a.clone(), scope.clone()), |this| {
            let a = TraitApplication {
                name: a.name.clone(),
                receiver: this.normalize(scope, &a.receiver)?,
                types: a
                    .types
                    .iter()
                    .map(|t| this.normalize(scope, t))
                    .collect::<Result<_>>()?,
                indices: a.indices.clone(),
            };
            if this.bound_evidence(scope, &a) {
                return Ok(Evidence::Bound);
            }
            if this.normalized_bound_evidence(scope, &a) {
                return Ok(Evidence::Bound);
            }
            // `Typed` by the type's structure (`logic.typeid`), as the
            // type checker decides it: no logical indices, no function
            // pointers, and every type argument `Typed` in turn
            if this
                .program
                .interfaces()
                .any(|d| d.name == a.name && d.typed)
            {
                return this.typed_evidence(scope, &a);
            }
            let (d, m) = matching::select(this.program.candidates(&a), &a)?;
            if m.constraints.iter().any(|(lhs, rhs)| lhs != rhs) {
                return Err(format!("{}: logical indices do not agree", a.name));
            }
            for parameter in &d.parameters {
                let t = m.substitution.types.get(&parameter.name).ok_or_else(|| {
                    format!(
                        "{}: implementation parameter {} is undetermined",
                        d.name, parameter.name
                    )
                })?;
                if parameter.copy || parameter.discard {
                    let c = this.classes(scope, t)?;
                    if parameter.copy && !c.copy {
                        return Err(format!("{}: Copy is required", parameter.name));
                    }
                    if parameter.discard && !c.discard {
                        return Err(format!("{}: Discard is required", parameter.name));
                    }
                }
            }
            for b in &d.bounds {
                this.evidence(scope, &m.substitution.application(b))?;
            }
            Ok(Evidence::Implementation(d, m))
        })?;
        // Only completed successful derivations are cached. The full immutable
        // scope is part of the key; in-progress and failed queries never leak.
        self.proven_evidence
            .push((a.clone(), scope.clone(), answer.clone()));
        Ok(answer)
    }
    /// Concrete declarations used by successful evidence queries, including
    /// prerequisites. A declared bound needs no concrete implementation here.
    pub fn selected_implementations(&self) -> impl Iterator<Item = &'p ImplDecl> + '_ {
        self.proven_evidence
            .iter()
            .filter_map(|(_, _, evidence)| match evidence {
                Evidence::Bound => None,
                Evidence::Implementation(declaration, _) => Some(*declaration),
            })
    }

    pub fn normalize(&mut self, scope: &Scope, t: &Ty) -> Result<Ty> {
        Ok(match t {
            Ty::Apply(n, ts, is) => Ty::Apply(
                n.clone(),
                ts.iter()
                    .map(|t| self.normalize(scope, t))
                    .collect::<Result<_>>()?,
                is.clone(),
            ),
            Ty::Assoc(n, s, ts, is, member, own) => {
                return self.query(Query::Projection(t.clone(), scope.clone()), |this| {
                    let app = TraitApplication {
                        name: n.clone(),
                        receiver: this.normalize(scope, s)?,
                        types: ts
                            .iter()
                            .map(|t| this.normalize(scope, t))
                            .collect::<Result<_>>()?,
                        indices: is.clone(),
                    };
                    let d = this
                        .program
                        .interfaces()
                        .find(|d| d.name == *n)
                        .ok_or_else(|| format!("unknown trait {n}"))?;
                    let assoc = d
                        .associated
                        .iter()
                        .find(|a| a.name == *member)
                        .ok_or_else(|| format!("unknown associated type {member}"))?;
                    if assoc.indices.len() != own.len() {
                        return Err(format!("{member}: wrong logical argument count"));
                    }
                    match this.evidence(scope, &app)? {
                        Evidence::Bound => Ok(Ty::Assoc(
                            n.clone(),
                            Box::new(app.receiver),
                            app.types,
                            app.indices,
                            member.clone(),
                            own.clone(),
                        )),
                        Evidence::Implementation(d, mut m) => {
                            let value =
                                d.associated.iter().find(|a| a.name == *member).ok_or_else(
                                    || format!("{}: missing associated type {member}", d.name),
                                )?;
                            m.substitution
                                .indices
                                .extend(value.indices.iter().cloned().zip(own.iter().cloned()));
                            this.normalize(scope, &m.substitution.ty(&value.value))
                        }
                    }
                });
            }
            Ty::Ptr(u) => Ty::Ptr(Box::new(self.normalize(scope, u)?)),
            Ty::Array(u, n) => Ty::Array(
                Box::new(self.normalize(scope, u)?),
                Box::new(self.normalize(scope, n)?),
            ),
            Ty::Slice(u) => Ty::Slice(Box::new(self.normalize(scope, u)?)),
            Ty::FnPtr(ps, r) => Ty::FnPtr(
                ps.iter()
                    .map(|(m, t)| Ok((*m, self.normalize(scope, t)?)))
                    .collect::<Result<_>>()?,
                Box::new(self.normalize(scope, r)?),
            ),
            Ty::ExternFn(ps, r) => Ty::ExternFn(
                ps.iter()
                    .map(|t| self.normalize(scope, t))
                    .collect::<Result<_>>()?,
                Box::new(self.normalize(scope, r)?),
            ),
            _ => t.clone(),
        })
    }
    pub fn classes(&mut self, scope: &Scope, t: &Ty) -> Result<Classes> {
        self.query(Query::Classes(t.clone(), scope.clone()), |this| {
            let ty = this.normalize(scope, t)?;
            Ok(match &ty {
                Ty::Param(n) => {
                    let p = scope
                        .parameters
                        .iter()
                        .find(|p| p.name == *n)
                        .ok_or_else(|| format!("unbound type parameter {n}"))?;
                    Classes {
                        copy: p.copy,
                        discard: p.discard,
                    }
                }
                Ty::Assoc(n, _, _, _, member, _) => {
                    let a = this
                        .program
                        .interfaces()
                        .find(|d| d.name == *n)
                        .and_then(|d| d.associated.iter().find(|a| a.name == *member))
                        .ok_or_else(|| format!("unknown associated type {member}"))?;
                    Classes {
                        copy: a.copy,
                        discard: a.discard,
                    }
                }
                Ty::Bool
                | Ty::Unit
                | Ty::Ptr(_)
                | Ty::Number(_)
                | Ty::FnPtr(..)
                | Ty::ExternFn(..) => Classes {
                    copy: true,
                    discard: true,
                },
                Ty::Array(u, _) => this.classes(scope, u)?,
                Ty::Slice(_) => Classes::default(),
                Ty::Named(n) => {
                    if let Some(d) = this.program.atom(n) {
                        Classes {
                            copy: d.copy,
                            discard: !d.linear,
                        }
                    } else {
                        return Err(format!("unknown type {n}"));
                    }
                }
                Ty::Apply(n, args, indices) => {
                    if let Some(d) = this.program.permissions.iter().find(|d| d.name == *n) {
                        if args.len() != d.parameters.len() || indices.len() != d.indices.len() {
                            return Err(format!("{n}: wrong permission argument count"));
                        }
                        return Ok(Classes {
                            discard: d.discard,
                            ..Classes::default()
                        });
                    }
                    let (parameters, logical, fields, copy, discard, drops) =
                        if let Some(d) = this.program.structure(n) {
                            (
                                &d.parameters,
                                &d.indices,
                                d.definition
                                    .fields
                                    .iter()
                                    .map(|(_, t)| t)
                                    .collect::<Vec<_>>(),
                                d.definition.copy,
                                !d.definition.linear,
                                d.definition.drops,
                            )
                        } else {
                            return Err(format!("unknown generic type {n}"));
                        };
                    if parameters.len() != args.len() || logical.len() != indices.len() {
                        return Err(format!("{n}: wrong generic argument count"));
                    }
                    let subst = Substitution {
                        types: parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(args.iter().cloned())
                            .collect(),
                        indices: logical
                            .iter()
                            .cloned()
                            .zip(indices.iter().cloned())
                            .collect(),
                    };
                    let mut c = Classes { copy, discard };
                    for f in fields {
                        let f = this.classes(scope, &subst.ty(f))?;
                        c.copy &= f.copy;
                        c.discard &= drops || f.discard;
                    }
                    c
                }
            })
        })
    }
    pub fn arguments(
        &mut self,
        scope: &Scope,
        parameters: &[TypeParameter],
        args: &[Ty],
    ) -> Result<Substitution> {
        if parameters.len() != args.len() {
            return Err("wrong type argument count".into());
        }
        let mut subst = Substitution::default();
        for (p, t) in parameters.iter().zip(args) {
            if p.copy || p.discard {
                let c = self.classes(scope, t)?;
                if p.copy && !c.copy {
                    return Err(format!("{}: Copy is required", p.name));
                }
                if p.discard && !c.discard {
                    return Err(format!("{}: Discard is required", p.name));
                }
            }
            subst.types.insert(p.name.clone(), t.clone());
        }
        Ok(subst)
    }
    pub fn well_formed(&mut self, scope: &Scope, t: &Ty) -> Result<()> {
        match t {
            Ty::Param(n) => {
                if !scope.parameters.iter().any(|p| p.name == *n) {
                    return Err(format!("unbound type parameter {n}"));
                }
            }
            Ty::Apply(n, args, indices) => {
                let (parameters, logical, bounds): (&[_], &[_], &[_]) =
                    if let Some(d) = self.program.structure(n) {
                        (&d.parameters, &d.indices, &d.bounds)
                    } else if let Some(d) = self.program.permissions.iter().find(|d| d.name == *n) {
                        (&d.parameters, &d.indices, &d.bounds)
                    } else {
                        return Err(format!("unknown generic type {n}"));
                    };
                for t in args {
                    self.well_formed(scope, t)?;
                }
                let mut subst = self.arguments(scope, parameters, args)?;
                if logical.len() != indices.len() {
                    return Err(format!("{n}: wrong logical argument count"));
                }
                subst
                    .indices
                    .extend(logical.iter().cloned().zip(indices.iter().cloned()));
                for b in bounds {
                    self.evidence(scope, &subst.application(b))?;
                }
            }
            Ty::Assoc(n, s, ts, is, m, js) => {
                let a = TraitApplication {
                    name: n.clone(),
                    receiver: *s.clone(),
                    types: ts.clone(),
                    indices: is.clone(),
                };
                self.application_well_formed(scope, &a)?;
                let decl = self
                    .program
                    .interfaces()
                    .find(|d| d.name == *n)
                    .and_then(|d| d.associated.iter().find(|a| a.name == *m))
                    .ok_or_else(|| format!("unknown associated type {m}"))?;
                if decl.indices.len() != js.len() {
                    return Err(format!("{m}: wrong logical argument count"));
                }
                self.evidence(scope, &a)?;
            }
            Ty::Ptr(u) | Ty::Slice(u) => self.well_formed(scope, u)?,
            Ty::Array(u, n) => {
                self.well_formed(scope, u)?;
                self.well_formed(scope, n)?;
            }
            Ty::FnPtr(ps, r) => {
                for (_, t) in ps {
                    self.well_formed(scope, t)?;
                }
                self.well_formed(scope, r)?;
            }
            Ty::ExternFn(ps, r) => {
                for t in ps {
                    self.well_formed(scope, t)?;
                }
                self.well_formed(scope, r)?;
            }
            Ty::Named(n) => {
                if self.program.atom(n).is_none() {
                    return Err(format!("unknown type {n}"));
                }
            }
            Ty::Bool | Ty::Unit | Ty::Number(_) => {}
        }
        Ok(())
    }
    pub fn application_well_formed(&mut self, scope: &Scope, a: &TraitApplication) -> Result<()> {
        let d = self
            .program
            .interfaces()
            .find(|d| d.name == a.name)
            .ok_or_else(|| format!("unknown trait {}", a.name))?;
        self.well_formed(scope, &a.receiver)?;
        for t in &a.types {
            self.well_formed(scope, t)?;
        }
        self.arguments(scope, &d.parameters, &a.types)?;
        if d.indices.len() != a.indices.len() {
            return Err(format!("{}: wrong logical argument count", a.name));
        }
        Ok(())
    }
    pub(super) fn check_runtime_type(&self, ty: &Ty) -> Result<()> {
        let name = match ty {
            Ty::Apply(name, _, _) | Ty::Named(name) => Some(name),
            _ => None,
        };
        if let Some(name) = name
            && self.program.permissions.iter().any(|d| &d.name == name)
        {
            return Err(format!(
                "{name}: an erased permission has no runtime layout"
            ));
        }
        match ty {
            Ty::Apply(_, args, _) => {
                args.iter().try_for_each(|ty| self.check_runtime_type(ty))?;
            }
            Ty::ExternFn(args, ret) => {
                args.iter().try_for_each(|ty| self.check_runtime_type(ty))?;
                self.check_runtime_type(ret)?;
            }
            Ty::Ptr(ty) | Ty::Slice(ty) | Ty::Array(ty, _) => {
                self.check_runtime_type(ty)?;
            }
            Ty::FnPtr(params, ret) => {
                for (_, ty) in params {
                    self.check_runtime_type(ty)?;
                }
                self.check_runtime_type(ret)?;
            }
            _ => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_resolve::ItemId;

    fn obligation(name: &str, receiver: Ty, index: Term) -> TraitApplication {
        TraitApplication {
            name: name.into(),
            receiver,
            types: vec![],
            indices: vec![index],
        }
    }

    #[test]
    fn cached_evidence_depends_on_scope_and_exact_index_identity() {
        let var = |name: &str| Term::Var(name.into());
        let parameter = |name: &str| TypeParameter {
            name: name.into(),
            copy: false,
            discard: false,
        };
        let wrapper = |name: &str| Ty::Apply("Wrap".into(), vec![Ty::Param(name.into())], vec![]);
        let declarations = Declarations {
            impls: vec![ImplDecl {
                source: Some(crate::ImplId(0)),
                name: "lift".into(),
                parameters: vec![parameter("T")],
                indices: vec!["k".into()],
                application: obligation("Show", wrapper("T"), var("k")),
                bounds: vec![obligation("Show", Ty::Param("T".into()), var("k"))],
                associated: vec![],
            }],
            ..Default::default()
        };
        let key = Term::Scope(1, ItemId(2));
        let goal = obligation("Show", wrapper("X"), key.clone());
        let scope = Scope {
            parameters: vec![parameter("X")],
            bounds: vec![obligation("Show", Ty::Param("X".into()), key)],
        };
        let mut solver = Environment::new(&declarations);
        assert!(solver.evidence(&scope, &goal).is_ok());
        assert!(solver.evidence(&scope, &goal).is_ok());
        let missing = Scope {
            bounds: vec![],
            ..scope.clone()
        };
        assert!(solver.evidence(&missing, &goal).is_err());
        for other in [Term::Scope(2, ItemId(2)), Term::Scope(1, ItemId(3))] {
            assert!(
                solver
                    .evidence(&scope, &obligation("Show", wrapper("X"), other))
                    .is_err()
            );
        }
        assert!(solver.evidence(&scope, &goal).is_ok());
        assert_eq!(solver.selected_implementations().count(), 1);
    }
}
