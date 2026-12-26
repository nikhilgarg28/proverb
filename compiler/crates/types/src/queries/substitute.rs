use super::model::*;
use std::collections::BTreeMap;

#[derive(Default, Clone)]
pub struct Substitution {
    pub types: BTreeMap<String, Ty>,
    pub indices: BTreeMap<String, Term>,
}

impl Substitution {
    pub fn term(&self, t: &Term) -> Term {
        match t {
            Term::Var(n) => (self.indices.get(n).cloned())
                // a const parameter written as a logical argument is its value
                .or_else(|| match self.types.get(n)? {
                    Ty::Param(m) => Some(Term::Var(m.clone())),
                    Ty::Number(k) => Some(Term::Number(*k)),
                    _ => None,
                })
                .unwrap_or_else(|| t.clone()),
            Term::Part(j, k) => Term::Part(*j, Box::new(self.term(k))),
            Term::Scope(..) | Term::Constant(_) | Term::Number(_) => t.clone(),
        }
    }
    pub fn ty(&self, t: &Ty) -> Ty {
        match t {
            Ty::Param(n) => self.types.get(n).cloned().unwrap_or_else(|| t.clone()),
            Ty::Apply(n, ts, is) => Ty::Apply(
                n.clone(),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
            ),
            Ty::Assoc(n, s, ts, is, m, js) => Ty::Assoc(
                n.clone(),
                Box::new(self.ty(s)),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
                m.clone(),
                js.iter().map(|t| self.term(t)).collect(),
            ),
            Ty::Ptr(u) => Ty::Ptr(Box::new(self.ty(u))),
            Ty::Static(u) => Ty::Static(Box::new(self.ty(u))),
            Ty::Array(u, n) => Ty::Array(Box::new(self.ty(u)), Box::new(self.ty(n))),
            Ty::Slice(u) => Ty::Slice(Box::new(self.ty(u))),
            Ty::FnPtr(ps, r) => Ty::FnPtr(
                ps.iter().map(|(m, t)| (*m, self.ty(t))).collect(),
                Box::new(self.ty(r)),
            ),
            Ty::ExternFn(ps, r) => Ty::ExternFn(
                ps.iter().map(|t| self.ty(t)).collect(),
                Box::new(self.ty(r)),
            ),
            _ => t.clone(),
        }
    }
    pub fn application(&self, a: &TraitApplication) -> TraitApplication {
        TraitApplication {
            name: a.name.clone(),
            receiver: self.ty(&a.receiver),
            types: a.types.iter().map(|t| self.ty(t)).collect(),
            indices: a.indices.iter().map(|t| self.term(t)).collect(),
        }
    }
}
