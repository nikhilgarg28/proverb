//! Checked evidence and associated normalization. No caller-specific facts are
//! added to a template's declared scope.

use super::matching::{self, Match};
use super::model::*;
use super::substitute::Substitution;
use crate::founded::{BOUND_LIMIT, DEPTH_LIMIT, SIZE_LIMIT};
use std::collections::HashMap;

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
    /// Its values can be written out in full (`types.class.literal`).
    pub literal: bool,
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
    proven_evidence: Vec<(TraitApplication, Scope, Evidence<'p>, Cost)>,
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
    /// than elsewhere, so these are found by hash. All are in one scope.
    counted: HashMap<TraitApplication, Option<(Evidence<'p>, Cost)>>,
    /// the classes of the types met under a projected bound: each goal there
    /// tends to hold the types of the one before
    classed: HashMap<Ty, Classes>,
    /// the search passed a limit: nothing it asks is answered any more
    endless: bool,
}
impl<'p> Environment<'p> {
    pub fn new(program: &'p Declarations) -> Self {
        Self {
            program,
            queries: vec![],
            proven_evidence: vec![],
            cost: Cost::default(),
            spent: 0,
            counting: false,
            depth: 0,
            counted: HashMap::new(),
            classed: HashMap::new(),
            endless: false,
        }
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
                Ty::Ptr(t) | Ty::Static(t) | Ty::Array(t, _) | Ty::Slice(t) => {
                    projections(t, out);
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
            Ty::Ptr(t) | Ty::Static(t) | Ty::Slice(t) => vec![(**t).clone()],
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
    fn follow(&mut self, scope: &Scope, b: &TraitApplication, projected: bool) -> Result<()> {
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
        let answer = counted.and_then(|()| self.evidence(scope, b));
        let under = self.cost;
        (self.cost, self.counting, self.depth) = outer;
        let all = under.all.saturating_add(1);
        self.cost.add(Cost {
            counted: if projected { all } else { under.counted },
            all,
            height: under.height.saturating_add(1),
        });
        answer.map(|_| ())
    }
    /// The parameters of `d` that only a binding fixes take the associated
    /// types they stand for (`core.check.impl.founded`).
    fn fix(&mut self, scope: &Scope, d: &ImplDecl, m: &mut Match) -> Result<()> {
        for (parameter, projection) in &d.fixed {
            let counting = std::mem::replace(&mut self.counting, true);
            let value = self.normalize(scope, &m.substitution.ty(projection));
            self.counting = counting;
            m.substitution.types.insert(parameter.clone(), value?);
        }
        Ok(())
    }
    pub fn evidence(&mut self, scope: &Scope, a: &TraitApplication) -> Result<Evidence<'p>> {
        if self.queries.is_empty() {
            self.begin();
        } else if self.endless {
            return self.stop();
        }
        if self.bound_evidence(scope, a) {
            return Ok(Evidence::Bound);
        }
        if self.counting {
            return self.counted_evidence(scope, a);
        }
        if let Some((_, _, answer, cost)) = self
            .proven_evidence
            .iter()
            .find(|(goal, context, ..)| goal == a && context == scope)
        {
            let (answer, cost) = (answer.clone(), *cost);
            self.spend(cost.counted, 0)?;
            self.cost.add(cost);
            return Ok(answer);
        }
        let outer = std::mem::take(&mut self.cost);
        let answer = self.query(Query::Evidence(a.clone(), scope.clone()), |this| {
            this.derive(scope, a)
        });
        let cost = std::mem::replace(&mut self.cost, outer);
        self.cost.add(cost);
        let answer = answer?;
        // Only completed successful derivations are cached. The full immutable
        // scope is part of the key; in-progress and failed queries never leak.
        self.proven_evidence
            .push((a.clone(), scope.clone(), answer.clone(), cost));
        Ok(answer)
    }
    /// Evidence for a goal under a projected bound. One that needs itself
    /// follows bounds without end.
    fn counted_evidence(&mut self, scope: &Scope, a: &TraitApplication) -> Result<Evidence<'p>> {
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
        let answer = self.derive(scope, a);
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
    fn derive(&mut self, scope: &Scope, a: &TraitApplication) -> Result<Evidence<'p>> {
        let a = TraitApplication {
            name: a.name.clone(),
            receiver: self.normalize(scope, &a.receiver)?,
            types: a
                .types
                .iter()
                .map(|t| self.normalize(scope, t))
                .collect::<Result<_>>()?,
            indices: a.indices.clone(),
        };
        if self.bound_evidence(scope, &a) {
            return Ok(Evidence::Bound);
        }
        if self.normalized_bound_evidence(scope, &a) {
            return Ok(Evidence::Bound);
        }
        // `Typed` by the type's structure (`logic.typeid`), as the type
        // checker decides it: no logical indices, no function pointers, and
        // every type argument `Typed` in turn
        if (self.program.interfaces()).any(|d| d.name == a.name && d.typed) {
            return self.typed_evidence(scope, &a);
        }
        let (d, mut m) = matching::select(self.program.candidates(&a), &a)?;
        self.fix(scope, d, &mut m)?;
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
            if parameter.asked != Asked::default()
                && let Some(class) = parameter.asked.missing(self.classes(scope, t)?)
            {
                return Err(format!("{}: {} is required", parameter.name, class.name()));
            }
        }
        for (i, b) in d.bounds.iter().enumerate() {
            let b = m.substitution.application(b);
            self.follow(scope, &b, d.projected.contains(&i))?;
        }
        Ok(Evidence::Implementation(d, m))
    }
    /// Concrete declarations used by successful evidence queries, including
    /// prerequisites. A declared bound needs no concrete implementation here.
    pub fn selected_implementations(&self) -> impl Iterator<Item = &'p ImplDecl> + '_ {
        self.proven_evidence
            .iter()
            .filter_map(|(_, _, evidence, _)| match evidence {
                Evidence::Bound => None,
                Evidence::Implementation(declaration, _) => Some(*declaration),
            })
    }

    /// Work out the associated type `t`.
    fn project(&mut self, scope: &Scope, t: &Ty) -> Result<Ty> {
        let Ty::Assoc(n, s, ts, is, member, own) = t else {
            return self.normalize(scope, t);
        };
        let app = TraitApplication {
            name: n.clone(),
            receiver: self.normalize(scope, s)?,
            types: ts
                .iter()
                .map(|t| self.normalize(scope, t))
                .collect::<Result<_>>()?,
            indices: is.clone(),
        };
        let d = self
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
        // Under a projected bound the head alone decides: that
        // the receiver implements the trait is a requirement of
        // its own (`core.check.impl.founded.assoc`).
        let evidence = if self.counting {
            self.sized(std::iter::once(&app.receiver).chain(&app.types))?;
            if self.bound_evidence(scope, &app) || self.normalized_bound_evidence(scope, &app) {
                Evidence::Bound
            } else {
                let (d, mut m) = matching::select(self.program.candidates(&app), &app)?;
                self.fix(scope, d, &mut m)?;
                Evidence::Implementation(d, m)
            }
        } else {
            self.evidence(scope, &app)?
        };
        match evidence {
            Evidence::Bound => Ok(Ty::Assoc(
                n.clone(),
                Box::new(app.receiver),
                app.types,
                app.indices,
                member.clone(),
                own.clone(),
            )),
            Evidence::Implementation(d, mut m) => {
                let value = d
                    .associated
                    .iter()
                    .find(|a| a.name == *member)
                    .ok_or_else(|| format!("{}: missing associated type {member}", d.name))?;
                m.substitution
                    .indices
                    .extend(value.indices.iter().cloned().zip(own.iter().cloned()));
                self.normalize(scope, &m.substitution.ty(&value.value))
            }
        }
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
            Ty::Assoc(..) => {
                // Heads alone decide under a projected bound, and each
                // definition names smaller types, so no cycle is possible.
                if self.counting {
                    return self.project(scope, t);
                }
                return self.query(Query::Projection(t.clone(), scope.clone()), |this| {
                    this.project(scope, t)
                });
            }
            Ty::Ptr(u) => Ty::Ptr(Box::new(self.normalize(scope, u)?)),
            Ty::Static(u) => Ty::Static(Box::new(self.normalize(scope, u)?)),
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
        if !self.counting {
            return self.derive_classes(scope, t);
        }
        if let Some(c) = self.classed.get(t) {
            return Ok(*c);
        }
        let c = self.derive_classes(scope, t)?;
        self.classed.insert(t.clone(), c);
        Ok(c)
    }
    fn derive_classes(&mut self, scope: &Scope, t: &Ty) -> Result<Classes> {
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
                        copy: p.asked.copy,
                        discard: p.asked.discard,
                        literal: p.asked.literal,
                        plain: p.asked.copy,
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
                        copy: a.asked.copy,
                        discard: a.asked.discard,
                        literal: a.asked.literal,
                        plain: a.asked.copy,
                    }
                }
                Ty::Bool
                | Ty::Unit
                | Ty::Ptr(_)
                | Ty::Static(_)
                | Ty::Number(_)
                | Ty::FnPtr(..)
                | Ty::ExternFn(..) => Classes {
                    copy: true,
                    discard: true,
                    literal: matches!(ty, Ty::Bool | Ty::Unit | Ty::Static(_) | Ty::Number(_)),
                    plain: true,
                },
                Ty::Array(u, _) => this.classes(scope, u)?,
                // no value of it is copied out of its place
                Ty::Slice(u) => Classes {
                    copy: false,
                    ..this.classes(scope, u)?
                },
                Ty::Named(n) => {
                    if let Some(d) = this.program.atom(n) {
                        Classes {
                            copy: d.copy,
                            discard: !d.linear,
                            literal: d.literal,
                            plain: !d.linear && !d.drops,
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
                    let Some(d) = this.program.structure(n) else {
                        return Err(format!("unknown generic type {n}"));
                    };
                    if d.parameters.len() != args.len() || d.indices.len() != indices.len() {
                        return Err(format!("{n}: wrong generic argument count"));
                    }
                    let subst = Substitution {
                        types: (d.parameters)
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(args.iter().cloned())
                            .collect(),
                        indices: (d.indices)
                            .iter()
                            .cloned()
                            .zip(indices.iter().cloned())
                            .collect(),
                    };
                    let d = &d.definition;
                    let mut c = Classes {
                        copy: d.copy,
                        discard: !d.linear,
                        literal: d.literal,
                        plain: !d.linear && !d.drops,
                    };
                    for (_, f) in &d.fields {
                        let f = this.classes(scope, &subst.ty(f))?;
                        c.copy &= f.copy;
                        c.discard &= d.drops || f.discard;
                        c.literal &= f.literal;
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
            if p.asked != Asked::default()
                && let Some(class) = p.asked.missing(self.classes(scope, t)?)
            {
                return Err(format!("{}: {} is required", p.name, class.name()));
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
            Ty::Static(u) => {
                self.well_formed(scope, u)?;
                if !self.classes(scope, u)?.literal {
                    return Err("Static: Literal is required".into());
                }
            }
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
            Ty::Ptr(ty) | Ty::Static(ty) | Ty::Slice(ty) | Ty::Array(ty, _) => {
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
        Ty::Ptr(t) | Ty::Static(t) | Ty::Array(t, _) | Ty::Slice(t) => fits(t, left),
        Ty::FnPtr(ps, r) => ps.iter().all(|(_, t)| fits(t, left)) && fits(r, left),
        Ty::ExternFn(ps, r) => ps.iter().all(|t| fits(t, left)) && fits(r, left),
        Ty::Param(_) | Ty::Named(_) | Ty::Number(_) | Ty::Bool | Ty::Unit => true,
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
            asked: Asked::default(),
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
                projected: vec![],
                fixed: vec![],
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
