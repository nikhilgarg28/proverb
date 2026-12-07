//! Structural candidate selection is separate from applicability. Indices and
//! bounds cannot rescue overlapping heads or select a fallback implementation.

use super::substitute::{Substitution, term_variables};
use crate::syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Variable(usize),
    Constructor(String, Vec<Pattern>),
}

pub fn pattern(t: &Ty, parameters: &[TypeParameter], side: usize) -> Option<Pattern> {
    let (key, children): (String, Vec<&Ty>) = match t {
        Ty::Param(n) => {
            return parameters
                .iter()
                .position(|p| p.name == *n)
                .map(|n| Pattern::Variable(2 * n + side));
        }
        Ty::Apply(n, ts, _) => (format!("apply:{n}"), ts.iter().collect()),
        Ty::Named(n) | Ty::Indexed(n, _) => (format!("named:{n}"), vec![]),
        Ty::Int(n) => (format!("u{n}"), vec![]),
        Ty::SInt(n) => (format!("i{n}"), vec![]),
        Ty::TargetInt(n, signed) => (format!("target:{signed}:{n}"), vec![]),
        Ty::Char => ("char".into(), vec![]),
        Ty::Float(w) => (format!("f{w}"), vec![]),
        Ty::Bool => ("bool".into(), vec![]),
        Ty::Str => ("str".into(), vec![]),
        Ty::Unit => ("unit".into(), vec![]),
        Ty::Ptr(u) => ("ptr".into(), vec![u]),
        Ty::Array(u, n) => (format!("array:{n}"), vec![u]),
        Ty::Slice(u) => ("slice".into(), vec![u]),
        Ty::Perm(n, _) => (format!("permission:{n}"), vec![]),
        Ty::Ref(_, m, u) => (format!("ref:{m}"), vec![u]),
        Ty::FnPtr(ps, r) => (
            format!("fn:{:?}", ps.iter().map(|(m, _)| m).collect::<Vec<_>>()),
            std::iter::once(r.as_ref())
                .chain(ps.iter().map(|(_, t)| t))
                .collect(),
        ),
        Ty::ExternFn(ps, r) => (
            "extern".into(),
            std::iter::once(r.as_ref()).chain(ps).collect(),
        ),
        Ty::Assoc(..) | Ty::Exist(..) => return None,
    };
    Some(Pattern::Constructor(
        key,
        children
            .into_iter()
            .map(|t| pattern(t, parameters, side))
            .collect::<Option<_>>()?,
    ))
}

fn chase<'a>(mut p: &'a Pattern, bindings: &'a BTreeMap<usize, Pattern>) -> &'a Pattern {
    while let Pattern::Variable(v) = p {
        if let Some(t) = bindings.get(v) {
            p = t;
        } else {
            break;
        }
    }
    p
}
fn occurs(v: usize, p: &Pattern, bindings: &BTreeMap<usize, Pattern>) -> bool {
    match chase(p, bindings) {
        Pattern::Variable(w) => v == *w,
        Pattern::Constructor(_, cs) => cs.iter().any(|c| occurs(v, c, bindings)),
    }
}

pub fn overlaps(equations: Vec<(Pattern, Pattern)>) -> bool {
    solve_observed(equations, &[]).is_some()
}

/// Unify scoped heads and apply the same solution to size observations.
pub fn solve_observed(
    mut equations: Vec<(Pattern, Pattern)>,
    observed: &[Pattern],
) -> Option<Vec<Pattern>> {
    let mut bindings = BTreeMap::new();
    while let Some((a, b)) = equations.pop() {
        let (a, b) = (chase(&a, &bindings), chase(&b, &bindings));
        if a == b {
            continue;
        }
        match (a, b) {
            (Pattern::Variable(v), t) | (t, Pattern::Variable(v)) => {
                if occurs(*v, t, &bindings) {
                    return None;
                }
                bindings.insert(*v, t.clone());
            }
            (Pattern::Constructor(a, as_), Pattern::Constructor(b, bs)) => {
                if a != b || as_.len() != bs.len() {
                    return None;
                }
                equations.extend(as_.iter().cloned().zip(bs.iter().cloned()));
            }
        }
    }
    fn apply(p: &Pattern, bindings: &BTreeMap<usize, Pattern>) -> Pattern {
        match chase(p, bindings) {
            Pattern::Variable(v) => Pattern::Variable(*v),
            Pattern::Constructor(n, cs) => {
                Pattern::Constructor(n.clone(), cs.iter().map(|c| apply(c, bindings)).collect())
            }
        }
    }
    Some(observed.iter().map(|p| apply(p, &bindings)).collect())
}

pub fn check_coherence(impls: &[ImplDecl]) -> Result<(), String> {
    let mut traits: BTreeMap<&str, Vec<(&str, Vec<Pattern>)>> = BTreeMap::new();
    for d in impls {
        let head = std::iter::once(&d.application.receiver)
            .chain(&d.application.types)
            .map(|t| pattern(t, &d.parameters, 1))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| format!("{}: an implementation head is not structural", d.name))?;
        let previous = traits.entry(&d.application.name).or_default();
        for (name, other) in previous.iter() {
            if head.len() != other.len() {
                continue;
            }
            let rename = |p: &Pattern| -> Pattern { even(p) };
            if overlaps(other.iter().map(rename).zip(head.iter().cloned()).collect()) {
                return Err(format!("{}: implementation overlaps {name}", d.name));
            }
        }
        previous.push((&d.name, head));
    }
    Ok(())
}
fn even(p: &Pattern) -> Pattern {
    match p {
        Pattern::Variable(v) => Pattern::Variable(v - 1),
        Pattern::Constructor(k, cs) => {
            Pattern::Constructor(k.clone(), cs.iter().map(even).collect())
        }
    }
}

#[derive(Clone)]
pub struct Constraint {
    /// Only a pattern-owned term receives the implementation substitution.
    pub pattern_owned: bool,
    pub left: Term,
    pub right: Term,
}
#[derive(Default, Clone)]
pub struct Match {
    pub substitution: Substitution,
    pub constraints: Vec<Constraint>,
}

impl Match {
    fn index(&mut self, p: &Term, v: &Term, parameters: &[String]) {
        if let Term::Var(n) = p
            && parameters.contains(n)
        {
            match self.substitution.indices.get(n) {
                None => {
                    self.substitution.indices.insert(n.clone(), v.clone());
                }
                Some(old) => self.constraints.push(Constraint {
                    pattern_owned: false,
                    left: old.clone(),
                    right: v.clone(),
                }),
            }
            return;
        }
        let mut names = BTreeSet::new();
        term_variables(p, &mut names);
        self.constraints.push(Constraint {
            pattern_owned: parameters.iter().any(|n| names.contains(n)),
            left: p.clone(),
            right: v.clone(),
        });
    }
    fn indices(&mut self, ps: &[Term], vs: &[Term], parameters: &[String]) -> bool {
        if ps.len() != vs.len() {
            return false;
        }
        for (p, v) in ps.iter().zip(vs) {
            self.index(p, v, parameters);
        }
        true
    }
    fn ty(&mut self, p: &Ty, v: &Ty, types: &[TypeParameter], logical: &[String]) -> bool {
        if let Ty::Param(n) = p
            && types.iter().any(|p| p.name == *n)
        {
            return if let Some(old) = self.substitution.types.get(n).cloned() {
                self.ty(&old, v, &[], &[])
            } else {
                self.substitution.types.insert(n.clone(), v.clone());
                true
            };
        }
        match (p, v) {
            (Ty::Apply(n, ts, is), Ty::Apply(m, us, js)) => {
                n == m && self.types(ts, us, types, logical) && self.indices(is, js, logical)
            }
            (Ty::Indexed(n, is), Ty::Indexed(m, js)) => n == m && self.indices(is, js, logical),
            (Ty::Perm(n, i), Ty::Perm(m, j)) => {
                if n != m {
                    return false;
                }
                self.index(i, j, logical);
                true
            }
            (Ty::Ptr(t), Ty::Ptr(u)) | (Ty::Slice(t), Ty::Slice(u)) => {
                self.ty(t, u, types, logical)
            }
            (Ty::Array(t, n), Ty::Array(u, m)) => n == m && self.ty(t, u, types, logical),
            (Ty::Ref(i, m, t), Ty::Ref(j, n, u)) => {
                if m != n || !self.ty(t, u, types, logical) {
                    return false;
                }
                self.index(i, j, logical);
                true
            }
            (Ty::FnPtr(ps, r), Ty::FnPtr(qs, s)) => {
                ps.len() == qs.len()
                    && self.ty(r, s, types, logical)
                    && ps
                        .iter()
                        .zip(qs)
                        .all(|((m, t), (n, u))| m == n && self.ty(t, u, types, logical))
            }
            (Ty::ExternFn(ps, r), Ty::ExternFn(qs, s)) => {
                self.types(ps, qs, types, logical) && self.ty(r, s, types, logical)
            }
            _ => p == v,
        }
    }
    fn types(&mut self, ps: &[Ty], vs: &[Ty], types: &[TypeParameter], logical: &[String]) -> bool {
        ps.len() == vs.len()
            && ps
                .iter()
                .zip(vs)
                .all(|(p, v)| self.ty(p, v, types, logical))
    }
}

/// Match an applied receiver in the caller's scope. Index constraints are
/// retained for the caller to discharge after choosing the declaration.
pub fn match_receiver(
    head: &Ty,
    actual: &Ty,
    parameters: &[TypeParameter],
    indices: &[String],
) -> Option<Match> {
    let mut matched = Match::default();
    matched
        .ty(head, actual, parameters, indices)
        .then_some(matched)
}

pub fn match_application(d: &ImplDecl, a: &TraitApplication) -> Option<Match> {
    if d.application.name != a.name {
        return None;
    }
    let mut m = match_receiver(
        &d.application.receiver,
        &a.receiver,
        &d.parameters,
        &d.indices,
    )?;
    (m.types(&d.application.types, &a.types, &d.parameters, &d.indices)
        && m.indices(&d.application.indices, &a.indices, &d.indices))
    .then_some(m)
}

pub fn select<'a>(
    impls: &'a [ImplDecl],
    a: &TraitApplication,
) -> Result<(&'a ImplDecl, Match), String> {
    let mut matches = impls
        .iter()
        .filter_map(|d| match_application(d, a).map(|m| (d, m)));
    let candidate = matches.next().ok_or_else(|| {
        format!(
            "no implementation of {} matches the receiver and ordinary arguments",
            a.name
        )
    })?;
    if matches.next().is_some() {
        return Err(format!("ambiguous implementations of {}", a.name));
    }
    Ok(candidate)
}
