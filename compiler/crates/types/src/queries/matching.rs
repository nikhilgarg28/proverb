//! Structural candidate selection is separate from applicability. Indices and
//! bounds cannot rescue overlapping heads or select a fallback implementation.

use super::model::*;
use super::substitute::Substitution;
use crate::ty::FastMap;

use proverb_unify::{Pattern, overlaps};

fn pattern(t: &Ty, parameters: &[TypeParameter], side: usize) -> Option<Pattern> {
    let children: Vec<&Ty> = match t {
        Ty::Param(p) => {
            return parameters
                .iter()
                .position(|q| q.name == *p)
                .map(|n| Pattern::Variable(2 * n + side));
        }
        Ty::Array(u, n) => {
            let length = match n {
                Term::Length(n) => Pattern::Constructor(format!("length:{n}"), vec![]),
                Term::Var(Param::At(i)) => {
                    Pattern::Variable(2 * (parameters.len() + *i as usize) + side)
                }
                _ => return None,
            };
            return Some(Pattern::Constructor(
                "array".into(),
                vec![pattern(u, parameters, side)?, length],
            ));
        }
        Ty::Assoc(..) => return None,
        Ty::Atom(_) => vec![],
        Ty::Apply(_, ts, _) => ts.iter().collect(),
        Ty::Ptr(u) | Ty::Slice(u) => vec![&**u],
        Ty::FnPtr(ps, r) => std::iter::once(r.as_ref())
            .chain(ps.iter().map(|(_, t)| t))
            .collect(),
        Ty::ExternFn(ps, r) => std::iter::once(r.as_ref()).chain(ps).collect(),
    };
    let modes: Vec<_> = match t {
        Ty::FnPtr(ps, _) => ps.iter().map(|(m, _)| m).collect(),
        _ => vec![],
    };
    Some(Pattern::Constructor(
        format!("{:?} {modes:?}", t.head()),
        children
            .into_iter()
            .map(|t| pattern(t, parameters, side))
            .collect::<Option<_>>()?,
    ))
}

/// No two implementations of one trait apply to one type.
pub fn check_coherence(t: &TraitDecl, impls: &[ImplDecl]) -> Result<(), String> {
    let tuple = |d: &ImplDecl| {
        let head = d.application.receiver.head();
        matches!(head, Some(Head::Data(Data::Tuple, n)) if n >= 2)
    };
    if t.componentwise() && impls.iter().any(tuple) {
        return Err("an implementation overlaps the compiler's own for tuples".into());
    }
    let heads = impls
        .iter()
        .map(|d| {
            std::iter::once(&d.application.receiver)
                .chain(&d.application.types)
                .map(|t| pattern(t, &d.parameters, 1))
                .collect::<Option<Vec<_>>>()
                .ok_or("an implementation head is not structural")
        })
        .collect::<Result<Vec<_>, _>>()?;
    // heads with different outermost constructors do not overlap
    let mut by_head: FastMap<Option<Head>, Vec<usize>> = FastMap::default();
    for (i, d) in impls.iter().enumerate() {
        let head = d.application.receiver.head();
        let others = match head {
            None => (0..i).collect(),
            Some(_) => [head, None]
                .iter()
                .filter_map(|h| by_head.get(h))
                .flatten()
                .copied()
                .collect::<Vec<_>>(),
        };
        for j in others {
            if heads[i].len() == heads[j].len()
                && overlaps(
                    heads[j]
                        .iter()
                        .map(even)
                        .zip(heads[i].iter().cloned())
                        .collect(),
                )
            {
                return Err("two implementations overlap".into());
            }
        }
        by_head.entry(head).or_default().push(i);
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

#[derive(Default, Clone)]
pub struct Match {
    pub substitution: Substitution,
    pub constraints: Vec<(Term, Term)>,
}

impl Match {
    fn index(&mut self, p: &Term, v: &Term, parameters: &[Param]) {
        if let Term::Var(n) = p
            && parameters.contains(n)
        {
            match self.substitution.indices.get(*n) {
                None => self.substitution.indices.insert(*n, v.clone()),
                Some(old) => self.constraints.push((old.clone(), v.clone())),
            }
            return;
        }
        // A source index is atomic. The only pattern variable that
        // could be instantiated was handled above.
        self.constraints.push((p.clone(), v.clone()));
    }
    fn indices(&mut self, ps: &[Term], vs: &[Term], parameters: &[Param]) -> bool {
        if ps.len() != vs.len() {
            return false;
        }
        for (p, v) in ps.iter().zip(vs) {
            self.index(p, v, parameters);
        }
        true
    }
    fn ty(&mut self, p: &Ty, v: &Ty, types: &[TypeParameter], logical: &[Param]) -> bool {
        if let Ty::Param(n) = p
            && types.iter().any(|p| p.name == *n)
        {
            return if let Some(old) = self.substitution.types.get(*n).cloned() {
                self.ty(&old, v, &[], &[])
            } else {
                self.substitution.types.insert(*n, v.clone());
                true
            };
        }
        match (p, v) {
            (Ty::Apply(n, ts, is), Ty::Apply(m, us, js)) => {
                n == m && self.types(ts, us, types, logical) && self.indices(is, js, logical)
            }
            (Ty::Ptr(t), Ty::Ptr(u)) | (Ty::Slice(t), Ty::Slice(u)) => {
                self.ty(t, u, types, logical)
            }
            (Ty::Array(t, n), Ty::Array(u, m)) => {
                if let Term::Var(k) = n
                    && logical.contains(k)
                {
                    match self.substitution.indices.get(*k) {
                        None => self.substitution.indices.insert(*k, m.clone()),
                        Some(bound) if bound != m => return false,
                        Some(_) => {}
                    }
                } else if n != m {
                    return false;
                }
                self.ty(t, u, types, logical)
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
    fn types(&mut self, ps: &[Ty], vs: &[Ty], types: &[TypeParameter], logical: &[Param]) -> bool {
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
    indices: &[Param],
) -> Option<Match> {
    let mut matched = Match::default();
    matched
        .ty(head, actual, parameters, indices)
        .then_some(matched)
}

fn match_application(d: &ImplDecl, a: &TraitApplication) -> Option<Match> {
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

/// The one of a trait's implementations that matches an application of it.
pub fn select<'a>(
    impls: impl Iterator<Item = &'a ImplDecl>,
    a: &TraitApplication,
) -> Result<(&'a ImplDecl, Match), String> {
    let mut matches = impls.filter_map(|d| match_application(d, a).map(|m| (d, m)));
    let candidate = matches
        .next()
        .ok_or("no implementation matches the receiver and ordinary arguments")?;
    if matches.next().is_some() {
        return Err("ambiguous implementations".into());
    }
    Ok(candidate)
}
