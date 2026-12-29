use super::model::*;
use crate::ty::Kind;
use std::convert::Infallible;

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
    pub fn ty(&self, t: &Ty) -> Ty {
        let mut this = self;
        let Ok(new) = Change::ty(&mut this, t);
        new.unwrap_or_else(|| t.clone())
    }
    pub fn application(&self, a: &TraitApplication) -> TraitApplication {
        let mut this = self;
        let Ok(types) = this.types(&a.types);
        TraitApplication {
            interface: a.interface,
            receiver: self.ty(&a.receiver),
            types: types.unwrap_or_else(|| a.types.clone()),
            indices: this.terms(&a.indices).unwrap_or_else(|| a.indices.clone()),
        }
    }
}

impl Change for &Substitution {
    type Error = Infallible;
    fn ty(&mut self, t: &Ty) -> Result<Option<Ty>, Infallible> {
        match t {
            Ty::Param(p) => Ok(self.types.get(*p).cloned()),
            _ => self.parts(t),
        }
    }
    fn term(&mut self, t: &Term) -> Option<Term> {
        match t {
            Term::Var(p) => self.indices.get(*p).cloned().or_else(|| {
                // a const parameter written as a logical argument is its value
                match self.types.get(*p)? {
                    Ty::Param(q) => Some(Term::Var(*q)),
                    Ty::Atom(Kind::Numeral(n)) => Some(Term::Number(*n)),
                    _ => None,
                }
            }),
            Term::Part(j, k) => Some(Term::Part(*j, Box::new(Change::term(self, k)?))),
            Term::Scope(..) | Term::Constant(_) | Term::Number(_) => None,
        }
    }
}
