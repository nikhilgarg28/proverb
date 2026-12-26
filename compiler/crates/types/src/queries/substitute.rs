use super::model::*;
use crate::ty::Kind;

/// What the parameters of one declaration stand for. A declaration has few,
/// so they are searched in order.
#[derive(Clone)]
pub struct Bindings<T>(Vec<(Param, T)>);

impl<T> Default for Bindings<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> Bindings<T> {
    pub fn get(&self, p: Param) -> Option<&T> {
        self.0.iter().find(|(q, _)| *q == p).map(|(_, t)| t)
    }
    pub fn insert(&mut self, p: Param, t: T) {
        debug_assert!(self.get(p).is_none(), "a parameter is bound once");
        self.0.push((p, t));
    }
}

#[derive(Default, Clone)]
pub struct Substitution {
    pub types: Bindings<Ty>,
    pub indices: Bindings<Term>,
}

impl Substitution {
    /// A declaration's parameters at the arguments of one use of it.
    pub fn of(
        parameters: &[TypeParameter],
        args: &[Ty],
        logical: &[Param],
        indices: &[Term],
    ) -> Self {
        let mut subst = Self::default();
        for (p, t) in parameters.iter().zip(args) {
            subst.types.insert(p.name, t.clone());
        }
        for (p, t) in logical.iter().zip(indices) {
            subst.indices.insert(*p, t.clone());
        }
        subst
    }
    /// The same with an associated type's own parameters at `terms`.
    pub fn at_member(mut self, own: &[Param], terms: &[Term]) -> Self {
        for (p, t) in own.iter().zip(terms) {
            self.indices.insert(*p, t.clone());
        }
        self
    }
    /// A trait's parameters, `Self` with them, at one application of it.
    pub fn of_trait(d: &TraitDecl, a: &TraitApplication) -> Self {
        let mut subst = Self::of(&d.parameters, &a.types, &d.indices, &a.indices);
        subst.types.insert(Param::Own, a.receiver.clone());
        subst
    }
    pub fn term(&self, t: &Term) -> Term {
        match t {
            Term::Var(p) => (self.indices.get(*p).cloned())
                // a const parameter written as a logical argument is its value
                .or_else(|| match self.types.get(*p)? {
                    Ty::Param(q) => Some(Term::Var(*q)),
                    Ty::Atom(Kind::Numeral(n)) => Some(Term::Number(*n)),
                    _ => None,
                })
                .unwrap_or_else(|| t.clone()),
            Term::Part(j, k) => Term::Part(*j, Box::new(self.term(k))),
            Term::Scope(..) | Term::Constant(_) | Term::Number(_) => t.clone(),
        }
    }
    pub fn ty(&self, t: &Ty) -> Ty {
        match t {
            Ty::Param(p) => self.types.get(*p).cloned().unwrap_or_else(|| t.clone()),
            Ty::Apply(data, ts, is) => Ty::Apply(
                *data,
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
            ),
            Ty::Assoc(id, s, ts, is, member, own) => Ty::Assoc(
                *id,
                Box::new(self.ty(s)),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
                *member,
                own.iter().map(|t| self.term(t)).collect(),
            ),
            Ty::Atom(_) => t.clone(),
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
        }
    }
    pub fn application(&self, a: &TraitApplication) -> TraitApplication {
        TraitApplication {
            interface: a.interface,
            receiver: self.ty(&a.receiver),
            types: a.types.iter().map(|t| self.ty(t)).collect(),
            indices: a.indices.iter().map(|t| self.term(t)).collect(),
        }
    }
}
