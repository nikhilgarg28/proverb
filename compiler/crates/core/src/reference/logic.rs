//! Logical terms: substitution, matching, and the proof search that stands
//! in for holes. Each function mirrors the one of the same name in
//! `lean/Proverb/Syntax.lean`.

use crate::syntax::{Term, Ty};

/// An association list in which the first entry for a name wins.
pub type Binds = Vec<(String, Term)>;

pub fn lookup<'a, T>(list: &'a [(String, T)], key: &str) -> Option<&'a T> {
    list.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

pub(super) fn app(f: Term, a: Term) -> Term {
    Term::App(Box::new(f), Box::new(a))
}

impl Term {
    pub fn mentions(&self, x: &str) -> bool {
        match self {
            Self::Var(y) => x == y,
            Self::App(f, a) => f.mentions(x) || a.mentions(x),
            _ => false,
        }
    }
    pub fn has_final(&self) -> bool {
        match self {
            Self::Var(x) => x.starts_with("final "),
            Self::App(f, a) => f.has_final() || a.has_final(),
            _ => false,
        }
    }
    fn arr_elems(&self) -> Option<Vec<Term>> {
        match self {
            Self::Const(x) if x == "arr" => Some(Vec::new()),
            Self::App(f, a) => {
                let mut xs = f.arr_elems()?;
                xs.push((**a).clone());
                Some(xs)
            }
            _ => None,
        }
    }
    fn index_of(&self, i: &Term) -> Term {
        if let Self::App(f, v) = self {
            if let Some(("update", t, j)) = f.as_binary() {
                if j == i {
                    return (**v).clone();
                }
                if matches!((j, i), (Self::Nat(_), Self::Nat(_))) {
                    return t.index_of(i);
                }
            }
            if let Some(("slice", t, lo)) = f.as_binary() {
                match (lo, i) {
                    (Self::Nat(l), Self::Nat(k)) => {
                        if let Some(n) = l.checked_add(*k) {
                            return t.index_of(&Self::Nat(n));
                        }
                    }
                    (Self::Nat(0), _) => return t.index_of(i),
                    _ => (),
                }
            }
        }
        if let (Some(es), Self::Nat(k)) = (self.arr_elems(), i)
            && let Some(t) = usize::try_from(*k).ok().and_then(|k| es.get(k))
        {
            return t.clone();
        }
        Self::mk2("index", self.clone(), i.clone())
    }
    fn len_of(&self) -> Term {
        if let Self::App(f, hi) = self {
            if let Some(("update", t, _)) = f.as_binary() {
                return t.len_of();
            }
            if let Some(("slice", _, lo)) = f.as_binary() {
                return match (lo, &**hi) {
                    (Self::Nat(l), Self::Nat(h)) if l <= h => Self::Nat(h - l),
                    (Self::Nat(0), _) => (**hi).clone(),
                    _ => Self::mk2("sub", (**hi).clone(), lo.clone()),
                };
            }
        }
        self.arr_elems()
            .map(|es| Self::Nat(es.len() as u64))
            .unwrap_or_else(|| app(Self::Const("len".into()), self.clone()))
    }
    fn proj_of(&self, field: &str) -> Term {
        if let Some((op, t, v)) = self.as_binary() {
            if op == format!("set.{field}") {
                return v.clone();
            }
            if op.starts_with("set.") {
                return t.proj_of(field);
            }
        }
        self.proj(field)
    }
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
                ("le", Term::Nat(m), Term::Nat(n)) => Some(Term::Bool(m <= n)),
                ("index", t, i) => Some(t.index_of(i)),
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
                if let Term::Const(c) = &**f {
                    if c == "len" {
                        return x.eval().len_of();
                    }
                    if let Some(field) = c.strip_prefix('.') {
                        return x.eval().proj_of(field);
                    }
                }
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
                || n == Term::mk2("eq", y.clone(), x.clone()).negated()
                || n == Term::mk2("ne", y.clone(), x.clone())
                || (*y == Term::Nat(0)
                    && matches!(n.as_binary(), Some(("lt", Term::Nat(_), u)) if u == x))
        });
    }
    if let Some(("le", x, y)) = q.as_binary() {
        return x == y
            || facts
                .iter()
                .any(|f| f.norm(facts) == Term::mk2("lt", x.clone(), y.clone()));
    }
    false
}

impl Ty {
    pub fn decl_name(&self) -> Option<&str> {
        match self {
            Self::Named(n) | Self::Indexed(n, _) => Some(n),
            _ => None,
        }
    }
    pub fn is_unsized(&self) -> bool {
        matches!(self, Self::Slice(_))
    }
    pub fn mentions(&self, x: &str) -> bool {
        match self {
            Self::Perm(_, i) => i.mentions(x),
            Self::Indexed(_, is) => is.iter().any(|i| i.mentions(x)),
            _ => false,
        }
    }
    /// Substitute in the index of a permission type.
    pub fn subst_idx(&self, m: &[(String, Term)]) -> Ty {
        match self {
            Ty::Perm(k, i) => Ty::Perm(k.clone(), i.subst_many(m)),
            Ty::Indexed(n, is) => {
                Ty::Indexed(n.clone(), is.iter().map(|i| i.subst_many(m)).collect())
            }
            t => t.clone(),
        }
    }

    /// Substitute in every logical index, including the key of a reference.
    pub fn subst_keys(&self, m: &[(String, Term)]) -> Ty {
        match self {
            Ty::Perm(k, i) => Ty::Perm(k.clone(), i.subst_many(m)),
            Ty::Ref(k, e, t) => Ty::Ref(k.subst_many(m), *e, t.clone()),
            t => t.subst_idx(m),
        }
    }

    pub fn is_perm(&self) -> bool {
        matches!(self, Ty::Perm(..))
    }

    /// Match a parameter's type against an argument's. Only the key of a
    /// reference may be a variable of the pattern.
    pub fn match_t(&self, vars: &[String], t: &Ty, b: Binds) -> Option<Binds> {
        match (self, t) {
            (Ty::Perm(k, i), Ty::Perm(j, u)) if k == j => i.match_t(vars, u, b),
            (Ty::Indexed(n, is), Ty::Indexed(m, js)) if n == m && is.len() == js.len() => is
                .iter()
                .zip(js)
                .try_fold(b, |b, (i, j)| i.match_t(vars, j, b)),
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
