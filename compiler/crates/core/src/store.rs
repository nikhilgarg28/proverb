//! Terms and types, each stored once.
//!
//! A `TermId` or `TyId` is a position in a `Store`. Building a term that
//! already exists returns the position it has, so two terms are equal
//! exactly when their ids are, and equality costs one comparison. The
//! operations here are those of `lean/Proverb/Syntax.lean`, on ids.
//!
//! There is one store for the program's declarations, built once and then
//! only read, and one store per function being checked. An id means nothing
//! outside its store; `G` marks an id of the declarations' store so that the
//! two cannot be confused.

use crate::intern::{ADD, DIV, EQ, FxMap, LT, MUL, NE, NOT, Name, SUB};
use crate::syntax::{Term, Ty};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TermId(pub(crate) u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TyId(pub(crate) u32);

/// An id of the declarations' store.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct G<T>(pub T);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Var(Name),
    Nat(u64),
    Bool(bool),
    Const(Name),
    App(TermId, TermId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TyNode {
    Int(u32),
    Bool,
    Unit,
    Ptr(TyId),
    Named(Name),
    /// A permission type `K(index)`.
    Perm(Name, TermId),
    /// `Ref<k, T>`, or with `true`, `RefMut<k, T>`.
    Ref(TermId, bool, TyId),
}

/// Bindings of names to terms. The entry added last is found first.
pub type Binds = Vec<(Name, TermId)>;

pub fn find(m: &[(Name, TermId)], x: Name) -> Option<TermId> {
    m.iter().rev().find(|(k, _)| *k == x).map(|(_, v)| *v)
}

#[derive(Default)]
pub struct Store {
    nodes: Vec<Node>,
    ids: FxMap<Node, u32>,
    tys: Vec<TyNode>,
    ty_ids: FxMap<TyNode, u32>,
}

impl Store {
    /// Forget everything, keeping the memory.
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.ids.clear();
        self.tys.clear();
        self.ty_ids.clear();
    }

    pub fn term(&mut self, n: Node) -> TermId {
        if let Some(&i) = self.ids.get(&n) {
            return TermId(i);
        }
        let i = self.nodes.len() as u32;
        self.nodes.push(n);
        self.ids.insert(n, i);
        TermId(i)
    }

    #[inline]
    pub fn node(&self, t: TermId) -> Node {
        self.nodes[t.0 as usize]
    }

    pub fn ty(&mut self, n: TyNode) -> TyId {
        if let Some(&i) = self.ty_ids.get(&n) {
            return TyId(i);
        }
        let i = self.tys.len() as u32;
        self.tys.push(n);
        self.ty_ids.insert(n, i);
        TyId(i)
    }

    #[inline]
    pub fn ty_node(&self, t: TyId) -> TyNode {
        self.tys[t.0 as usize]
    }

    pub fn is_perm(&self, t: TyId) -> bool {
        matches!(self.ty_node(t), TyNode::Perm(..))
    }

    pub fn var(&mut self, x: Name) -> TermId {
        self.term(Node::Var(x))
    }

    pub fn nat(&mut self, n: u64) -> TermId {
        self.term(Node::Nat(n))
    }

    pub fn boolean(&mut self, b: bool) -> TermId {
        self.term(Node::Bool(b))
    }

    pub fn konst(&mut self, c: Name) -> TermId {
        self.term(Node::Const(c))
    }

    pub fn app(&mut self, f: TermId, a: TermId) -> TermId {
        self.term(Node::App(f, a))
    }

    pub fn mk2(&mut self, op: Name, a: TermId, b: TermId) -> TermId {
        let c = self.konst(op);
        let f = self.app(c, a);
        self.app(f, b)
    }

    pub fn negated(&mut self, t: TermId) -> TermId {
        let c = self.konst(NOT);
        self.app(c, t)
    }

    /// The snapshot of a field of the value `t` describes. `proj` is the
    /// name of the field's projection, `.f`.
    pub fn proj(&mut self, t: TermId, proj: Name) -> TermId {
        let c = self.konst(proj);
        self.app(c, t)
    }

    /// If `t` is `op x y`, its parts.
    pub fn as_binary(&self, t: TermId) -> Option<(Name, TermId, TermId)> {
        if let Node::App(f, y) = self.node(t)
            && let Node::App(c, x) = self.node(f)
            && let Node::Const(op) = self.node(c)
        {
            return Some((op, x, y));
        }
        None
    }

    /// Read a term of the serialized form. `name` numbers a name.
    pub fn lower_term<'p>(
        &mut self,
        t: &'p Term,
        name: &mut impl FnMut(&'p str) -> Name,
    ) -> TermId {
        match t {
            Term::Var(x) => {
                let x = name(x);
                self.var(x)
            }
            Term::Nat(n) => self.nat(*n),
            Term::Bool(b) => self.boolean(*b),
            Term::Const(c) => {
                let c = name(c);
                self.konst(c)
            }
            Term::App(f, a) => {
                let f = self.lower_term(f, name);
                let a = self.lower_term(a, name);
                self.app(f, a)
            }
        }
    }

    pub fn lower_ty<'p>(&mut self, t: &'p Ty, name: &mut impl FnMut(&'p str) -> Name) -> TyId {
        let node = match t {
            Ty::Int(w) => TyNode::Int(*w),
            Ty::Bool => TyNode::Bool,
            Ty::Unit => TyNode::Unit,
            Ty::Ptr(u) => TyNode::Ptr(self.lower_ty(u, name)),
            Ty::Named(n) => TyNode::Named(name(n)),
            Ty::Perm(k, i) => {
                let k = name(k);
                TyNode::Perm(k, self.lower_term(i, name))
            }
            Ty::Ref(k, exclusive, u) => {
                let k = self.lower_term(k, name);
                TyNode::Ref(k, *exclusive, self.lower_ty(u, name))
            }
            _ => unreachable!("extended type is dispatched before interned lowering"),
        };
        self.ty(node)
    }

    /// Substitute for variables: `f` gives the term for a name, if it has one.
    pub fn subst(&mut self, t: TermId, f: &mut impl FnMut(Name) -> Option<TermId>) -> TermId {
        match self.node(t) {
            Node::Var(y) => f(y).unwrap_or(t),
            Node::App(g, a) => {
                let g2 = self.subst(g, f);
                let a2 = self.subst(a, f);
                if g2 == g && a2 == a {
                    t
                } else {
                    self.app(g2, a2)
                }
            }
            _ => t,
        }
    }

    /// Bring a term of the declarations into this store, substituting for
    /// its variables on the way.
    pub fn import(
        &mut self,
        from: &Store,
        t: G<TermId>,
        f: &mut impl FnMut(Name) -> Option<TermId>,
    ) -> TermId {
        match from.node(t.0) {
            Node::Var(y) => match f(y) {
                Some(u) => u,
                None => self.var(y),
            },
            Node::App(g, a) => {
                let g = self.import(from, G(g), f);
                let a = self.import(from, G(a), f);
                self.app(g, a)
            }
            n => self.term(n),
        }
    }

    /// Bring a type of the declarations into this store as it stands.
    pub fn import_ty(&mut self, from: &Store, t: G<TyId>) -> TyId {
        let none = &mut |_| None;
        let node = match from.ty_node(t.0) {
            TyNode::Ptr(u) => TyNode::Ptr(self.import_ty(from, G(u))),
            TyNode::Perm(k, i) => TyNode::Perm(k, self.import(from, G(i), none)),
            TyNode::Ref(k, e, u) => {
                let k = self.import(from, G(k), none);
                TyNode::Ref(k, e, self.import_ty(from, G(u)))
            }
            n => n,
        };
        self.ty(node)
    }

    /// Bring a type in, substituting in the index of a permission type.
    pub fn import_ty_idx(
        &mut self,
        from: &Store,
        t: G<TyId>,
        f: &mut impl FnMut(Name) -> Option<TermId>,
    ) -> TyId {
        match from.ty_node(t.0) {
            TyNode::Perm(k, i) => {
                let i = self.import(from, G(i), f);
                self.ty(TyNode::Perm(k, i))
            }
            _ => self.import_ty(from, t),
        }
    }

    /// Bring a type in, substituting in every logical index, including the
    /// key of a reference.
    pub fn import_ty_keys(
        &mut self,
        from: &Store,
        t: G<TyId>,
        f: &mut impl FnMut(Name) -> Option<TermId>,
    ) -> TyId {
        match from.ty_node(t.0) {
            TyNode::Ref(k, e, u) => {
                let k = self.import(from, G(k), f);
                let u = self.import_ty(from, G(u));
                self.ty(TyNode::Ref(k, e, u))
            }
            _ => self.import_ty_idx(from, t, f),
        }
    }

    /// Replace every occurrence of `a` by `b`.
    pub fn replace(&mut self, t: TermId, a: TermId, b: TermId) -> TermId {
        if t == a {
            return b;
        }
        match self.node(t) {
            Node::App(f, x) => {
                let f2 = self.replace(f, a, b);
                let x2 = self.replace(x, a, b);
                if f2 == f && x2 == x {
                    t
                } else {
                    self.app(f2, x2)
                }
            }
            _ => t,
        }
    }

    /// Evaluate what is closed: arithmetic and comparison of literals.
    pub fn eval(&mut self, t: TermId) -> TermId {
        if let Some((op, x, y)) = self.as_binary(t) {
            let (x, y) = (self.eval(x), self.eval(y));
            let value = match (self.node(x), self.node(y)) {
                (Node::Nat(m), Node::Nat(n)) => match op {
                    ADD => m.checked_add(n).map(Node::Nat),
                    MUL => m.checked_mul(n).map(Node::Nat),
                    SUB => (n <= m).then(|| Node::Nat(m - n)),
                    DIV => (n != 0).then(|| Node::Nat(m / n)),
                    LT => Some(Node::Bool(m < n)),
                    NE => Some(Node::Bool(m != n)),
                    EQ => Some(Node::Bool(m == n)),
                    _ => None,
                },
                (Node::Bool(m), Node::Bool(n)) if op == EQ => Some(Node::Bool(m == n)),
                _ if op == EQ => (x == y).then_some(Node::Bool(true)),
                _ => None,
            };
            return match value {
                Some(v) => self.term(v),
                None => self.mk2(op, x, y),
            };
        }
        match self.node(t) {
            Node::App(f, x) => {
                if self.node(f) == Node::Const(NOT) {
                    let x = self.eval(x);
                    return match self.node(x) {
                        Node::Bool(b) => self.boolean(!b),
                        _ => self.negated(x),
                    };
                }
                let f2 = self.eval(f);
                let x2 = self.eval(x);
                self.app(f2, x2)
            }
            _ => t,
        }
    }

    /// One-way matching of the pattern `p` against `t`. `vars` are the
    /// variables of the pattern that may be bound; bindings are added to `b`.
    /// On failure `b` may hold bindings made before the failure.
    pub fn match_term(&self, p: TermId, vars: &[Name], t: TermId, b: &mut Binds) -> bool {
        match (self.node(p), self.node(t)) {
            (Node::Var(x), _) => {
                if vars.contains(&x) {
                    match find(b, x) {
                        Some(u) => u == t,
                        None => {
                            b.push((x, t));
                            true
                        }
                    }
                } else {
                    p == t
                }
            }
            (Node::App(f, a), Node::App(g, c)) => {
                self.match_term(f, vars, g, b) && self.match_term(a, vars, c, b)
            }
            _ => p == t,
        }
    }

    /// Match a parameter's type against an argument's. Only the key of a
    /// reference may be a variable of the pattern.
    pub fn match_ty(&self, p: TyId, vars: &[Name], t: TyId, b: &mut Binds) -> bool {
        match (self.ty_node(p), self.ty_node(t)) {
            (TyNode::Ref(k, e, u), TyNode::Ref(k2, e2, u2)) => {
                e == e2 && u == u2 && self.match_term(k, vars, k2, b)
            }
            _ => p == t,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::Names;

    #[test]
    fn equal_terms_have_equal_ids() {
        let mut names = Names::default();
        let x = names.intern("x");
        let mut st = Store::default();
        let (a, b) = (st.var(x), st.nat(1));
        let t = st.mk2(ADD, a, b);
        let u = st.mk2(ADD, a, b);
        assert_eq!(t, u);
        assert_ne!(t, st.mk2(ADD, b, a));
    }

    #[test]
    fn evaluation_matches_the_reference() {
        let mut st = Store::default();
        let (two, three) = (st.nat(2), st.nat(3));
        let sum = st.mk2(ADD, two, three);
        let five = st.nat(5);
        assert_eq!(st.eval(sum), five);
        // subtraction below zero and division by zero stay as they are
        let under = st.mk2(SUB, two, three);
        assert_eq!(st.eval(under), under);
        let zero = st.nat(0);
        let by_zero = st.mk2(DIV, two, zero);
        assert_eq!(st.eval(by_zero), by_zero);
        // a term equals itself even when nothing is known of it
        let mut names = Names::default();
        let x = st.var(names.intern("x"));
        let same = st.mk2(EQ, x, x);
        let yes = st.boolean(true);
        assert_eq!(st.eval(same), yes);
        let lt = st.mk2(LT, two, three);
        let not = st.negated(lt);
        let no = st.boolean(false);
        assert_eq!(st.eval(not), no);
    }

    #[test]
    fn replace_and_match() {
        let mut names = Names::default();
        let (x, k) = (names.intern("x"), names.intern("k"));
        let mut st = Store::default();
        let (vx, vk, one) = (st.var(x), st.var(k), st.nat(1));
        let t = st.mk2(ADD, vx, vx);
        let want = st.mk2(ADD, one, one);
        assert_eq!(st.replace(t, vx, one), want);
        let pat = st.mk2(ADD, vk, vk);
        let mut b = Binds::new();
        assert!(st.match_term(pat, &[k], want, &mut b));
        assert_eq!(find(&b, k), Some(one));
        let uneven = st.mk2(ADD, one, vx);
        assert!(!st.match_term(pat, &[k], uneven, &mut Binds::new()));
    }
}
