//! Logical terms: substitution, matching, and the proof search that stands
//! in for holes. Each function mirrors the one of the same name in
//! `lean/Proverb/Syntax.lean`.

use crate::syntax::{Term, Ty};

/// An association list in which the first entry for a name wins.
pub type Binds = Vec<(String, Term)>;

pub fn lookup<'a, T>(list: &'a [(String, T)], key: &str) -> Option<&'a T> {
    list.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn app(f: Term, a: Term) -> Term {
    Term::App(Box::new(f), Box::new(a))
}

impl Term {
    pub fn var(x: impl Into<String>) -> Term {
        Term::Var(x.into())
    }

    pub fn subst_many(&self, m: &[(String, Term)]) -> Term {
        match self {
            Term::Var(y) => lookup(m, y).cloned().unwrap_or_else(|| self.clone()),
            Term::App(f, a) => app(f.subst_many(m), a.subst_many(m)),
            t => t.clone(),
        }
    }

    /// The snapshot of field `f` of the value this term describes.
    pub fn proj(&self, f: &str) -> Term {
        app(Term::Const(format!(".{f}")), self.clone())
    }

    pub fn mk2(op: &str, a: Term, b: Term) -> Term {
        app(app(Term::Const(op.to_string()), a), b)
    }

    pub fn negated(self) -> Term {
        app(Term::Const("not".to_string()), self)
    }

    /// Replace every occurrence of `a` by `b`.
    pub fn replace(&self, a: &Term, b: &Term) -> Term {
        if self == a {
            return b.clone();
        }
        match self {
            Term::App(f, x) => app(f.replace(a, b), x.replace(a, b)),
            t => t.clone(),
        }
    }

    /// If this is `op x y`, its parts.
    fn as_binary(&self) -> Option<(&str, &Term, &Term)> {
        if let Term::App(f, y) = self
            && let Term::App(c, x) = &**f
            && let Term::Const(op) = &**c
        {
            return Some((op, x, y));
        }
        None
    }

    /// Evaluate what is closed: arithmetic and comparison of literals.
    pub fn eval(&self) -> Term {
        if let Some((op, x, y)) = self.as_binary() {
            let (x, y) = (x.eval(), y.eval());
            let value = match (op, &x, &y) {
                ("add", Term::Nat(m), Term::Nat(n)) => m.checked_add(*n).map(Term::Nat),
                ("mul", Term::Nat(m), Term::Nat(n)) => m.checked_mul(*n).map(Term::Nat),
                ("sub", Term::Nat(m), Term::Nat(n)) => (n <= m).then(|| Term::Nat(m - n)),
                ("div", Term::Nat(m), Term::Nat(n)) => (*n != 0).then(|| Term::Nat(m / n)),
                ("lt", Term::Nat(m), Term::Nat(n)) => Some(Term::Bool(m < n)),
                ("ne", Term::Nat(m), Term::Nat(n)) => Some(Term::Bool(m != n)),
                ("eq", Term::Nat(m), Term::Nat(n)) => Some(Term::Bool(m == n)),
                ("eq", Term::Bool(m), Term::Bool(n)) => Some(Term::Bool(m == n)),
                ("eq", a, b) => (a == b).then_some(Term::Bool(true)),
                _ => None,
            };
            return value.unwrap_or_else(|| Term::mk2(op, x, y));
        }
        match self {
            Term::App(f, x) => {
                if matches!(&**f, Term::Const(c) if c == "not") {
                    return match x.eval() {
                        Term::Bool(b) => Term::Bool(!b),
                        other => other.negated(),
                    };
                }
                app(f.eval(), x.eval())
            }
            t => t.clone(),
        }
    }

    /// Rewrite with the equalities among `facts`, left to right.
    pub fn rewrite_with(&self, facts: &[Term]) -> Term {
        let mut t = self.clone();
        for fact in facts {
            if let Some(("eq", l, r)) = fact.as_binary()
                && !matches!(l, Term::Nat(_) | Term::Bool(_))
            {
                t = t.replace(l, r);
            }
        }
        t
    }

    pub fn norm(&self, facts: &[Term]) -> Term {
        self.rewrite_with(facts)
            .rewrite_with(facts)
            .rewrite_with(facts)
            .eval()
    }

    /// One-way matching of this pattern against `t`. `vars` are the variables
    /// of the pattern that may be bound.
    pub fn match_t(&self, vars: &[String], t: &Term, mut b: Binds) -> Option<Binds> {
        match (self, t) {
            (Term::Var(x), _) => {
                if vars.contains(x) {
                    match lookup(&b, x) {
                        Some(u) => (u == t).then_some(b),
                        None => {
                            b.insert(0, (x.clone(), t.clone()));
                            Some(b)
                        }
                    }
                } else {
                    (t == self).then_some(b)
                }
            }
            (Term::App(f, a), Term::App(g, c)) => {
                let b = f.match_t(vars, g, b)?;
                a.match_t(vars, c, b)
            }
            (p, t) => (p == t).then_some(b),
        }
    }
}

/// The proof search of this fragment: evaluation after rewriting with known
/// equalities, a known fact, negated equality, or `t != 0` from `k < t`.
pub fn provable(facts: &[Term], p: &Term) -> bool {
    let q = p.norm(facts);
    if q == Term::Bool(true) || facts.contains(p) || facts.iter().any(|f| f.norm(facts) == q) {
        return true;
    }
    if let Some(("ne", x, y)) = q.as_binary() {
        let unequal = Term::mk2("eq", x.clone(), y.clone()).negated();
        return facts.iter().any(|f| {
            let n = f.norm(facts);
            n == unequal
                || (*y == Term::Nat(0)
                    && matches!(n.as_binary(), Some(("lt", Term::Nat(_), u)) if u == x))
        });
    }
    false
}

impl Ty {
    /// Substitute in the index of a permission type.
    pub fn subst_idx(&self, m: &[(String, Term)]) -> Ty {
        match self {
            Ty::Perm(k, i) => Ty::Perm(k.clone(), i.subst_many(m)),
            t => t.clone(),
        }
    }

    /// Substitute in every logical index, including the key of a reference.
    pub fn subst_keys(&self, m: &[(String, Term)]) -> Ty {
        match self {
            Ty::Perm(k, i) => Ty::Perm(k.clone(), i.subst_many(m)),
            Ty::Ref(k, e, t) => Ty::Ref(k.subst_many(m), *e, t.clone()),
            t => t.clone(),
        }
    }

    pub fn is_perm(&self) -> bool {
        matches!(self, Ty::Perm(..))
    }

    /// Match a parameter's type against an argument's. Only the key of a
    /// reference may be a variable of the pattern.
    pub fn match_t(&self, vars: &[String], t: &Ty, b: Binds) -> Option<Binds> {
        match (self, t) {
            (Ty::Ref(k, e, u), Ty::Ref(k2, e2, u2)) => {
                if e == e2 && u == u2 {
                    k.match_t(vars, k2, b)
                } else {
                    None
                }
            }
            _ => (self == t).then_some(b),
        }
    }
}
