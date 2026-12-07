//! Checked evidence and associated normalization. No caller-specific facts are
//! added to a template's declared scope.

use super::matching::{self, Match};
use super::substitute::Substitution;
use crate::syntax::*;

type Result<T> = std::result::Result<T, String>;

#[derive(Default, Clone, PartialEq, Eq)]
pub struct Scope {
    pub parameters: Vec<TypeParameter>,
    pub bounds: Vec<TraitApplication>,
    pub equalities: Vec<(Ty, Ty)>,
    pub rewrites: Vec<(Term, Term)>,
}

impl Scope {
    /// The scope inside a trait value type, or inside a destructure: its
    /// binders are type parameters with its bounds. A binder shadows an outer
    /// parameter of the same name, and an outer bound on it does not apply.
    pub fn enter_exist(&self, binders: &[TypeParameter], bounds: &[ExistBound]) -> Scope {
        let shadowed = |n: &str| binders.iter().any(|b| b.name == n);
        let mut s = self.clone();
        s.parameters.retain(|p| !shadowed(&p.name));
        s.parameters.extend(binders.iter().cloned());
        s.bounds
            .retain(|b| !matches!(&b.receiver, Ty::Param(n) if shadowed(n)));
        s.bounds.extend(exist_bounds(bounds));
        s
    }
}

/// The bounds of a trait value type as trait applications.
pub fn exist_bounds(bounds: &[ExistBound]) -> impl Iterator<Item = TraitApplication> + '_ {
    bounds.iter().map(|b| TraitApplication {
        name: b.name.clone(),
        receiver: b.receiver.clone(),
        types: b.types.clone(),
        indices: vec![],
    })
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Classes {
    pub copy: bool,
    pub discard: bool,
    pub plain: bool,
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
    pub program: &'p Program,
    queries: Vec<Query>,
    proven_evidence: Vec<(TraitApplication, Scope, Evidence<'p>)>,
}

/// Closed arithmetic reduction and explicitly installed rewrites only. A fact
/// about equality is not automatically an equality of indexed types.
pub fn indices_equal(scope: &Scope, a: &Term, b: &Term) -> bool {
    let mut names = crate::intern::Names::default();
    let mut store = crate::store::Store::default();
    let ops = crate::store::Ops::default();
    let rewrites: Vec<_> = scope
        .rewrites
        .iter()
        .map(|(a, b)| {
            (
                store.lower_term(a, &mut |n| names.intern_owned(n.to_string())),
                store.lower_term(b, &mut |n| names.intern_owned(n.to_string())),
            )
        })
        .collect();
    let mut lower = |t: &Term| {
        let id = store.lower_term(t, &mut |n| names.intern_owned(n.to_string()));
        let mut id = store.eval(id, &ops);
        for &(a, b) in &rewrites {
            id = store.replace(id, a, b);
            id = store.eval(id, &ops);
        }
        id
    };
    lower(a) == lower(b)
}

impl<'p> Environment<'p> {
    pub fn new(program: &'p Program) -> Self {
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
    fn application_equal(&self, scope: &Scope, a: &TraitApplication, b: &TraitApplication) -> bool {
        a.name == b.name
            && a.receiver == b.receiver
            && a.types == b.types
            && a.indices.len() == b.indices.len()
            && a.indices
                .iter()
                .zip(&b.indices)
                .all(|(a, b)| indices_equal(scope, a, b))
    }
    fn direct_bound_evidence(
        &self,
        scope: &Scope,
        goal: &TraitApplication,
        mut pending: Vec<TraitApplication>,
    ) -> bool {
        let mut seen = vec![];
        while let Some(b) = pending.pop() {
            if self.application_equal(scope, &b, goal) {
                return true;
            }
            if seen.contains(&b) {
                continue;
            }
            if let Some(d) = self
                .program
                .generics
                .traits
                .iter()
                .find(|d| d.name == b.name)
            {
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
                Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) | Ty::Ref(_, _, t) => {
                    projections(t, out)
                }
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
            let Some(tr) = self
                .program
                .generics
                .traits
                .iter()
                .find(|t| &t.name == name)
            else {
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
    pub fn bound_evidence(&self, scope: &Scope, goal: &TraitApplication) -> bool {
        if self.direct_bound_evidence(scope, goal, scope.bounds.clone()) {
            return true;
        }
        self.associated_candidates(goal)
            .into_iter()
            .any(|(parent, promises)| {
                self.direct_bound_evidence(scope, goal, promises)
                    && self.bound_evidence(scope, &parent)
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
                    && self.application_equal(scope, &candidate, goal)
                {
                    return true;
                }
            }
            if let Some(d) = self
                .program
                .generics
                .traits
                .iter()
                .find(|d| d.name == b.name)
            {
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
            let (d, m) = matching::select(&this.program.generics.impls, &a)?;
            for constraint in &m.constraints {
                let lhs = if constraint.pattern_owned {
                    m.substitution.term(&constraint.left)
                } else {
                    constraint.left.clone()
                };
                if !indices_equal(scope, &lhs, &constraint.right) {
                    return Err(format!("{}: logical indices do not agree", a.name));
                }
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
            for (a, b) in &d.equalities {
                if this.normalize(scope, &m.substitution.ty(a))?
                    != this.normalize(scope, &m.substitution.ty(b))?
                {
                    return Err(format!(
                        "{}: an associated equality is not established",
                        d.name
                    ));
                }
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
        if let Some((_, u)) = scope.equalities.iter().find(|(a, b)| a == t && a != b) {
            let mut scope = scope.clone();
            scope.equalities.retain(|(a, _)| a != t);
            return self.normalize(&scope, u);
        }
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
                        .generics
                        .traits
                        .iter()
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
            Ty::Array(u, n) => Ty::Array(Box::new(self.normalize(scope, u)?), *n),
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
            Ty::Ref(i, m, u) => Ty::Ref(i.clone(), *m, Box::new(self.normalize(scope, u)?)),
            Ty::Exist(binders, bounds, body) => {
                let inner = scope.enter_exist(binders, bounds);
                Ty::Exist(
                    binders.clone(),
                    bounds
                        .iter()
                        .map(|b| {
                            Ok(ExistBound {
                                name: b.name.clone(),
                                receiver: self.normalize(&inner, &b.receiver)?,
                                types: b
                                    .types
                                    .iter()
                                    .map(|t| self.normalize(&inner, t))
                                    .collect::<Result<_>>()?,
                            })
                        })
                        .collect::<Result<_>>()?,
                    Box::new(self.normalize(&inner, body)?),
                )
            }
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
                        plain: false,
                    }
                }
                Ty::Exist(binders, bounds, body) => {
                    // gen.any.class: the classes of the body, each binder a
                    // parameter so bounded
                    let binders: Vec<_> = binders
                        .iter()
                        .map(|b| TypeParameter {
                            copy: false,
                            ..b.clone()
                        })
                        .collect();
                    let c = this.classes(&scope.enter_exist(&binders, bounds), body)?;
                    Classes {
                        copy: false,
                        discard: c.discard,
                        plain: false,
                    }
                }
                Ty::Assoc(n, _, _, _, member, _) => {
                    let a = this
                        .program
                        .generics
                        .traits
                        .iter()
                        .find(|d| d.name == *n)
                        .and_then(|d| d.associated.iter().find(|a| a.name == *member))
                        .ok_or_else(|| format!("unknown associated type {member}"))?;
                    Classes {
                        copy: a.copy,
                        discard: a.discard,
                        plain: false,
                    }
                }
                Ty::Int(_)
                | Ty::SInt(_)
                | Ty::TargetInt(..)
                | Ty::Bool
                | Ty::Char
                | Ty::Float(_)
                | Ty::Unit
                | Ty::Ptr(_)
                | Ty::FnPtr(..)
                | Ty::ExternFn(..) => Classes {
                    copy: true,
                    discard: true,
                    plain: true,
                },
                Ty::Perm(n, _) => Classes {
                    discard: !this
                        .program
                        .perms
                        .iter()
                        .find(|(m, _)| m == n)
                        .is_none_or(|(_, l)| *l),
                    ..Classes::default()
                },
                Ty::Array(u, _) => this.classes(scope, u)?,
                Ty::Slice(_) | Ty::Str => Classes::default(),
                Ty::Ref(_, exclusive, _) => Classes {
                    copy: !*exclusive,
                    discard: true,
                    plain: true,
                },
                Ty::Named(n) | Ty::Indexed(n, _) => {
                    if let Some(d) = this.program.struct_(n) {
                        Classes {
                            copy: d.copy,
                            discard: d.plain,
                            plain: d.plain,
                        }
                    } else if let Some(d) = this.program.enum_(n) {
                        Classes {
                            copy: d.copy,
                            discard: d.plain,
                            plain: d.plain,
                        }
                    } else {
                        return Err(format!("unknown type {n}"));
                    }
                }
                Ty::Apply(n, args, indices) => {
                    let (parameters, logical, fields, copy, discard, plain) = if let Some(d) = this
                        .program
                        .generics
                        .structs
                        .iter()
                        .find(|d| d.definition.name == *n)
                    {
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
                            d.definition.plain && !d.definition.linear,
                        )
                    } else if let Some(d) = this
                        .program
                        .generics
                        .enums
                        .iter()
                        .find(|d| d.definition.name == *n)
                    {
                        (
                            &d.parameters,
                            &d.indices,
                            d.definition
                                .variants
                                .iter()
                                .flat_map(|(_, ts)| ts)
                                .collect(),
                            d.definition.copy,
                            !d.linear,
                            d.definition.plain && !d.linear,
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
                    let mut c = Classes {
                        copy,
                        discard,
                        plain,
                    };
                    for f in fields {
                        let f = this.classes(scope, &subst.ty(f))?;
                        c.copy &= f.copy;
                        c.discard &= f.discard;
                        c.plain &= f.plain;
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
                let (parameters, logical, bounds) = if let Some(d) = self
                    .program
                    .generics
                    .structs
                    .iter()
                    .find(|d| d.definition.name == *n)
                {
                    (&d.parameters, &d.indices, &d.bounds)
                } else if let Some(d) = self
                    .program
                    .generics
                    .enums
                    .iter()
                    .find(|d| d.definition.name == *n)
                {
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
                    .generics
                    .traits
                    .iter()
                    .find(|d| d.name == *n)
                    .and_then(|d| d.associated.iter().find(|a| a.name == *m))
                    .ok_or_else(|| format!("unknown associated type {m}"))?;
                if decl.indices.len() != js.len() {
                    return Err(format!("{m}: wrong logical argument count"));
                }
                self.evidence(scope, &a)?;
            }
            Ty::Ptr(u) | Ty::Array(u, _) | Ty::Slice(u) | Ty::Ref(_, _, u) => {
                self.well_formed(scope, u)?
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
            Ty::Named(n) | Ty::Indexed(n, _) => {
                if self.program.struct_(n).is_none() && self.program.enum_(n).is_none() {
                    return Err(format!("unknown type {n}"));
                }
            }
            Ty::Perm(n, _) => {
                if !self.program.perms.iter().any(|(k, _)| k == n) {
                    return Err(format!("unknown permission type {n}"));
                }
            }
            Ty::TargetInt(n, _) => {
                if !matches!(n, 32 | 64) {
                    return Err("unsupported resolved pointer width".into());
                }
            }
            Ty::Int(n) | Ty::SInt(n) => {
                if !matches!(n, 8 | 16 | 32 | 64 | 128) {
                    return Err("unsupported fixed integer width".into());
                }
            }
            Ty::Bool | Ty::Unit | Ty::Str | Ty::Char => {}
            Ty::Exist(binders, bounds, body) => {
                if binders.is_empty() {
                    return Err("a trait value type has at least one binder".into());
                }
                let mut seen = std::collections::BTreeSet::new();
                if !binders.iter().all(|b| seen.insert(&b.name)) {
                    return Err("a trait value type names a binder twice".into());
                }
                let inner = scope.enter_exist(binders, bounds);
                for a in exist_bounds(bounds) {
                    self.application_well_formed(&inner, &a)?;
                }
                self.well_formed(&inner, body)?;
            }
            Ty::Float(w) => {
                if !matches!(w, 32 | 64) {
                    return Err("unsupported floating-point width".into());
                }
            }
        }
        Ok(())
    }
    pub fn application_well_formed(&mut self, scope: &Scope, a: &TraitApplication) -> Result<()> {
        let d = self
            .program
            .generics
            .traits
            .iter()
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
    pub fn normalize_signature(&mut self, scope: &Scope, f: &FnDecl) -> Result<FnDecl> {
        let mut f = f.clone();
        for p in f.params.iter_mut().chain(&mut f.needs) {
            p.ty = self.normalize(scope, &p.ty)?;
        }
        for (_, t) in &mut f.gives {
            *t = self.normalize(scope, t)?;
        }
        f.ret = self.normalize(scope, &f.ret)?;
        Ok(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completed_evidence_keeps_its_declared_scope() {
        let fixture: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../../litmus-core/a-generic-logical-witness-passes-its-checked-bound.accept.json"
        )).unwrap();
        let program: Program = serde_json::from_value(fixture["program"].clone()).unwrap();
        let implementation = &program.generics.impls[1];
        let mut substitution = Substitution::default();
        substitution.types.insert("T".into(), Ty::Param("X".into()));
        let application = substitution.application(&implementation.application);
        let mut parameter = implementation.parameters[0].clone();
        parameter.name = "X".into();
        let supplied = Scope {
            parameters: vec![parameter],
            bounds: implementation
                .bounds
                .iter()
                .map(|b| substitution.application(b))
                .collect(),
            ..Scope::default()
        };
        let missing = Scope {
            bounds: vec![],
            ..supplied.clone()
        };
        let mut environment = Environment::new(&program);
        assert!(environment.evidence(&supplied, &application).is_ok());
        assert!(environment.evidence(&supplied, &application).is_ok());
        assert!(environment.evidence(&missing, &application).is_err());
        assert!(environment.evidence(&supplied, &application).is_ok());
    }
}
