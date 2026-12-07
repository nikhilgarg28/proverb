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

use crate::intern::{
    ADD, ARR, BAND, BOR, BXOR, DIV, EQ, FxMap, INDEX, LE, LEN, LT, MOD, MUL, NE, NEG, NONE, NOT,
    Name, SHL32, SHR32, SLICE, SUB, UPDATE,
};
use crate::syntax::{Mode, Term, Ty};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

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
    BigNat(u32),
    Bool(bool),
    Const(Name),
    Bytes(u32),
    App(TermId, TermId),
}

/// A list of terms or of types, stored once like a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ListId(pub(crate) u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TyNode {
    /// An abstract declaration-bound type, with evidence held by Decls.
    Param(Name),
    /// An unprepared application/projection, retained without losing identity.
    Generic(u32),
    Int(u32),
    SInt(u32),
    TargetInt(u32, bool),
    Char,
    Float(u32),
    Bool,
    Unit,
    Ptr(TyId),
    Named(Name),
    /// A struct or enum applied to logical indices: a list of terms.
    Indexed(Name, ListId),
    /// A permission type `K(index)`.
    Perm(Name, TermId),
    /// `Ref<k, T>`, or with `true`, `RefMut<k, T>`.
    Ref(TermId, bool, TyId),
    /// `[T; n]`: the length is the term of a literal, `n`
    Array(TyId, TermId),
    Slice(TyId),
    Str,
    /// `fn(M T, ..) -> T`: a list of a mode and a type for each parameter.
    FnPtr(ListId, TyId),
    /// `extern fn(T, ..) -> T`: a list of types.
    ExternFn(ListId, TyId),
}

/// What evaluation needs to know of names: which constants project a field
/// out of a value, `.f`, and which replace one, `set.f`, and of which field.
#[derive(Default)]
pub struct Ops {
    proj: Vec<u32>,
    set: Vec<u32>,
}

impl Ops {
    pub fn new(len: usize) -> Ops {
        Ops {
            proj: vec![NONE; len],
            set: vec![NONE; len],
        }
    }
    pub fn add(&mut self, field: Name, proj: Name, set: Name) {
        for (table, n) in [(&mut self.proj, proj), (&mut self.set, set)] {
            if let Some(slot) = table.get_mut(n.index()) {
                *slot = field.0;
            }
        }
    }
    #[inline]
    fn proj_field(&self, c: Name) -> Option<Name> {
        self.proj
            .get(c.index())
            .filter(|&&f| f != NONE)
            .map(|&f| Name(f))
    }
    #[inline]
    fn set_field(&self, c: Name) -> Option<Name> {
        self.set
            .get(c.index())
            .filter(|&&f| f != NONE)
            .map(|&f| Name(f))
    }
}

/// Bindings of names to terms. The entry added last is found first.
pub type Binds = Vec<(Name, TermId)>;

pub fn find(m: &[(Name, TermId)], x: Name) -> Option<TermId> {
    m.iter().rev().find(|(k, _)| *k == x).map(|(_, v)| *v)
}

/// The types every body uses, at the same place in every store.
pub const TY_U32: TyId = TyId(0);
pub const TY_BOOL: TyId = TyId(1);
pub const TY_UNIT: TyId = TyId(2);

// Use distinct discriminants for the packed interning key.
enum TyTag {
    Int,
    SInt,
    Bool,
    Unit,
    Ptr,
    Named,
    Indexed,
    Perm,
    Ref,
    Array,
    Slice,
    FnPtr,
    ExternFn,
    Param,
    Generic,
    TargetInt,
    Str,
    Char,
    Float,
}

impl TyNode {
    /// The type as one number, to be hashed and compared cheaply: a tag and
    /// up to three words.
    #[inline]
    fn key(self) -> u128 {
        let (tag, a, b, c): (TyTag, u32, u32, u32) = match self {
            TyNode::Param(n) => (TyTag::Param, n.0, 0, 0),
            TyNode::Generic(n) => (TyTag::Generic, n, 0, 0),
            TyNode::Int(w) => (TyTag::Int, w, 0, 0),
            TyNode::SInt(w) => (TyTag::SInt, w, 0, 0),
            TyNode::TargetInt(w, signed) => (TyTag::TargetInt, w, u32::from(signed), 0),
            TyNode::Bool => (TyTag::Bool, 0, 0, 0),
            TyNode::Unit => (TyTag::Unit, 0, 0, 0),
            TyNode::Ptr(u) => (TyTag::Ptr, u.0, 0, 0),
            TyNode::Named(n) => (TyTag::Named, n.0, 0, 0),
            TyNode::Indexed(n, l) => (TyTag::Indexed, n.0, l.0, 0),
            TyNode::Perm(k, i) => (TyTag::Perm, k.0, i.0, 0),
            TyNode::Ref(k, e, u) => (TyTag::Ref, k.0, u32::from(e), u.0),
            TyNode::Array(u, n) => (TyTag::Array, u.0, n.0, 0),
            TyNode::Slice(u) => (TyTag::Slice, u.0, 0, 0),
            TyNode::Float(w) => (TyTag::Float, w, 0, 0),
            TyNode::Char => (TyTag::Char, 0, 0, 0),
            TyNode::Str => (TyTag::Str, 0, 0, 0),
            TyNode::FnPtr(l, r) => (TyTag::FnPtr, l.0, r.0, 0),
            TyNode::ExternFn(l, r) => (TyTag::ExternFn, l.0, r.0, 0),
        };
        (tag as u128) << 96 | u128::from(a) << 64 | u128::from(b) << 32 | u128::from(c)
    }
}

pub struct Store {
    generic_types: Vec<Ty>,
    nodes: Vec<Node>,
    big_nats: Vec<BigUint>,
    byte_strings: Vec<String>,
    byte_ids: FxMap<String, u32>,
    big_nat_ids: FxMap<BigUint, u32>,
    ids: FxMap<Node, u32>,
    tys: Vec<TyNode>,
    ty_ids: FxMap<u128, u32>,
    /// the words of every list, and where each list starts and ends
    words: Vec<u32>,
    lists: Vec<(u32, u32)>,
    list_ids: FxMap<Box<[u32]>, u32>,
}

impl Default for Store {
    fn default() -> Store {
        let mut st = Store {
            generic_types: Vec::new(),
            nodes: Vec::new(),
            big_nats: Vec::new(),
            byte_strings: Vec::new(),
            byte_ids: FxMap::default(),
            big_nat_ids: FxMap::default(),
            ids: FxMap::default(),
            tys: Vec::new(),
            ty_ids: FxMap::default(),
            words: Vec::new(),
            lists: Vec::new(),
            list_ids: FxMap::default(),
        };
        st.clear();
        st
    }
}

impl Store {
    fn generic_ty(&mut self, ty: Ty) -> TyId {
        let at = self
            .generic_types
            .iter()
            .position(|t| *t == ty)
            .unwrap_or_else(|| {
                let at = self.generic_types.len();
                self.generic_types.push(ty);
                at
            });
        self.ty(TyNode::Generic(at as u32))
    }
    pub fn generic_type(&self, at: u32) -> &Ty {
        &self.generic_types[at as usize]
    }
    pub fn is_prepared(&self, t: TyId, abstract_known: &impl Fn(Name) -> bool) -> bool {
        match self.ty_node(t) {
            TyNode::Param(n) => abstract_known(n),
            TyNode::Generic(_) => false,
            TyNode::Ptr(u) | TyNode::Array(u, _) | TyNode::Slice(u) | TyNode::Ref(_, _, u) => {
                self.is_prepared(u, abstract_known)
            }
            TyNode::FnPtr(ps, r) => {
                self.is_prepared(r, abstract_known)
                    && self
                        .modes_tys(ps)
                        .all(|(_, t)| self.is_prepared(t, abstract_known))
            }
            TyNode::ExternFn(ps, r) => {
                self.is_prepared(r, abstract_known)
                    && self.tys(ps).all(|t| self.is_prepared(t, abstract_known))
            }
            _ => true,
        }
    }
    /// Forget everything, keeping the memory.
    pub fn clear(&mut self) {
        self.generic_types.clear();
        self.nodes.clear();
        self.big_nats.clear();
        self.byte_strings.clear();
        self.byte_ids.clear();
        self.big_nat_ids.clear();
        self.ids.clear();
        self.tys.clear();
        self.ty_ids.clear();
        self.words.clear();
        self.lists.clear();
        self.list_ids.clear();
        for (t, n) in [
            (TY_U32, TyNode::Int(32)),
            (TY_BOOL, TyNode::Bool),
            (TY_UNIT, TyNode::Unit),
        ] {
            let id = self.ty(n);
            debug_assert_eq!(id, t);
        }
    }

    pub fn list(&mut self, words: &[u32]) -> ListId {
        if let Some(&i) = self.list_ids.get(words) {
            return ListId(i);
        }
        let i = self.lists.len() as u32;
        let at = self.words.len() as u32;
        self.words.extend_from_slice(words);
        self.lists.push((at, words.len() as u32));
        self.list_ids.insert(words.into(), i);
        ListId(i)
    }

    #[inline]
    pub fn words(&self, l: ListId) -> &[u32] {
        let (at, len) = self.lists[l.0 as usize];
        &self.words[at as usize..(at + len) as usize]
    }

    /// The terms of a list of terms.
    pub fn terms(&self, l: ListId) -> impl Iterator<Item = TermId> + '_ {
        self.words(l).iter().map(|&w| TermId(w))
    }

    /// The types of a list of types.
    pub fn tys(&self, l: ListId) -> impl Iterator<Item = TyId> + '_ {
        self.words(l).iter().map(|&w| TyId(w))
    }

    /// The parameters of a function pointer type.
    pub fn modes_tys(&self, l: ListId) -> impl Iterator<Item = (Mode, TyId)> + '_ {
        self.words(l).chunks(2).map(|w| {
            let mode = match w[0] {
                0 => Mode::Val,
                1 => Mode::Shr,
                _ => Mode::Mut,
            };
            (mode, TyId(w[1]))
        })
    }

    pub fn term_list(&mut self, ts: &[TermId]) -> ListId {
        let words: Vec<u32> = ts.iter().map(|t| t.0).collect();
        self.list(&words)
    }

    pub fn ty_list(&mut self, ts: &[TyId]) -> ListId {
        let words: Vec<u32> = ts.iter().map(|t| t.0).collect();
        self.list(&words)
    }

    pub fn mode_ty_list(&mut self, ps: &[(Mode, TyId)]) -> ListId {
        let mut words = Vec::with_capacity(ps.len() * 2);
        for (m, t) in ps {
            words.push(match m {
                Mode::Val => 0,
                Mode::Shr => 1,
                Mode::Mut => 2,
            });
            words.push(t.0);
        }
        self.list(&words)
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
        let key = n.key();
        if let Some(&i) = self.ty_ids.get(&key) {
            return TyId(i);
        }
        let i = self.tys.len() as u32;
        self.tys.push(n);
        self.ty_ids.insert(key, i);
        TyId(i)
    }

    #[inline]
    pub fn ty_node(&self, t: TyId) -> TyNode {
        self.tys[t.0 as usize]
    }

    pub fn target_widths_valid(&self, t: TyId) -> bool {
        match self.ty_node(t) {
            TyNode::TargetInt(w, _) | TyNode::Float(w) => matches!(w, 32 | 64),
            TyNode::Ptr(t) | TyNode::Ref(_, _, t) | TyNode::Array(t, _) | TyNode::Slice(t) => {
                self.target_widths_valid(t)
            }
            TyNode::FnPtr(ps, r) => {
                self.target_widths_valid(r)
                    && self.modes_tys(ps).all(|(_, t)| self.target_widths_valid(t))
            }
            TyNode::ExternFn(ps, r) => {
                self.target_widths_valid(r) && self.tys(ps).all(|t| self.target_widths_valid(t))
            }
            _ => true,
        }
    }

    pub fn is_perm(&self, t: TyId) -> bool {
        matches!(self.ty_node(t), TyNode::Perm(..))
    }

    /// `[T]`: a type whose values are only behind a borrow.
    pub fn is_unsized(&self, t: TyId) -> bool {
        matches!(self.ty_node(t), TyNode::Slice(_) | TyNode::Str)
    }

    /// The declaration a named or indexed type refers to.
    pub fn decl_name(&self, t: TyId) -> Option<Name> {
        match self.ty_node(t) {
            TyNode::Named(n) | TyNode::Indexed(n, _) => Some(n),
            _ => None,
        }
    }

    pub fn var(&mut self, x: Name) -> TermId {
        self.term(Node::Var(x))
    }

    pub fn nat(&mut self, n: u64) -> TermId {
        self.term(Node::Nat(n))
    }

    /// Large values are interned separately, keeping common term nodes Copy.
    pub fn big_nat(&mut self, n: BigUint) -> TermId {
        if let Some(n) = n.to_u64() {
            return self.nat(n);
        }
        let id = match self.big_nat_ids.get(&n) {
            Some(&id) => id,
            None => {
                let id = self.big_nats.len() as u32;
                self.big_nats.push(n.clone());
                self.big_nat_ids.insert(n, id);
                id
            }
        };
        self.term(Node::BigNat(id))
    }

    /// The value of a large literal.
    pub(crate) fn big_nat_value(&self, i: u32) -> &BigUint {
        &self.big_nats[i as usize]
    }

    pub fn is_nat(&self, t: TermId) -> bool {
        matches!(self.node(t), Node::Nat(_) | Node::BigNat(_))
    }

    fn natural(&self, t: TermId) -> Option<BigUint> {
        match self.node(t) {
            Node::Nat(n) => Some(n.into()),
            Node::BigNat(i) => Some(self.big_nats[i as usize].clone()),
            _ => None,
        }
    }

    pub fn big_nat_text(&self, i: u32) -> String {
        self.big_nats[i as usize].to_str_radix(10)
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
    fn bytes(&mut self, text: &str) -> TermId {
        let id = match self.byte_ids.get(text).copied() {
            Some(id) => id,
            None => {
                let id = self.byte_strings.len() as u32;
                self.byte_strings.push(text.into());
                self.byte_ids.insert(text.into(), id);
                id
            }
        };
        self.term(Node::Bytes(id))
    }

    pub(crate) fn byte_string(&self, id: u32) -> &str {
        &self.byte_strings[id as usize]
    }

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
            Term::BigNat(n) => self.big_nat(n.clone()),
            Term::Bytes(text) => self.bytes(text),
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
            Ty::Param(n) => TyNode::Param(name(n)),
            Ty::Apply(..) | Ty::Assoc(..) | Ty::Exist(..) => return self.generic_ty(t.clone()),
            Ty::Int(w) => TyNode::Int(*w),
            Ty::SInt(w) => TyNode::SInt(*w),
            Ty::TargetInt(w, signed) => TyNode::TargetInt(*w, *signed),
            Ty::Bool => TyNode::Bool,
            Ty::Char => TyNode::Char,
            Ty::Float(w) => TyNode::Float(*w),
            Ty::Unit => TyNode::Unit,
            Ty::Ptr(u) => TyNode::Ptr(self.lower_ty(u, name)),
            Ty::Named(n) => TyNode::Named(name(n)),
            Ty::Indexed(n, is) => {
                let n = name(n);
                let is: Vec<TermId> = is.iter().map(|i| self.lower_term(i, name)).collect();
                TyNode::Indexed(n, self.term_list(&is))
            }
            Ty::Perm(k, i) => {
                let k = name(k);
                TyNode::Perm(k, self.lower_term(i, name))
            }
            Ty::Ref(k, exclusive, u) => {
                let k = self.lower_term(k, name);
                TyNode::Ref(k, *exclusive, self.lower_ty(u, name))
            }
            Ty::Array(u, n) => {
                let u = self.lower_ty(u, name);
                TyNode::Array(u, self.nat(*n))
            }
            Ty::Slice(u) => TyNode::Slice(self.lower_ty(u, name)),
            Ty::Str => TyNode::Str,
            Ty::FnPtr(ps, r) => {
                let ps: Vec<(Mode, TyId)> = ps
                    .iter()
                    .map(|(m, t)| (*m, self.lower_ty(t, name)))
                    .collect();
                let ps = self.mode_ty_list(&ps);
                TyNode::FnPtr(ps, self.lower_ty(r, name))
            }
            Ty::ExternFn(ps, r) => {
                let ps: Vec<TyId> = ps.iter().map(|t| self.lower_ty(t, name)).collect();
                let ps = self.ty_list(&ps);
                TyNode::ExternFn(ps, self.lower_ty(r, name))
            }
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
            Node::BigNat(i) => self.big_nat(from.big_nats[i as usize].clone()),
            Node::Bytes(i) => self.bytes(from.byte_string(i)),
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
        self.import_ty_with(from, t, &mut |_| None)
    }

    /// Bring a type in, substituting for variables in its terms. What is
    /// substituted is left to the callers: see `import_ty_idx`.
    pub(crate) fn import_ty_with(
        &mut self,
        from: &Store,
        t: G<TyId>,
        f: &mut impl FnMut(Name) -> Option<TermId>,
    ) -> TyId {
        let none = &mut |_| None;
        let node = match from.ty_node(t.0) {
            TyNode::Generic(at) => return self.generic_ty(from.generic_type(at).clone()),
            TyNode::Ptr(u) => TyNode::Ptr(self.import_ty_with(from, G(u), f)),
            TyNode::Perm(k, i) => TyNode::Perm(k, self.import(from, G(i), f)),
            TyNode::Indexed(n, is) => {
                let is: Vec<TermId> = from
                    .terms(is)
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|i| self.import(from, G(i), f))
                    .collect();
                TyNode::Indexed(n, self.term_list(&is))
            }
            TyNode::Ref(k, e, u) => {
                let k = self.import(from, G(k), f);
                TyNode::Ref(k, e, self.import_ty_with(from, G(u), f))
            }
            TyNode::Array(u, n) => {
                let u = self.import_ty_with(from, G(u), f);
                let n = self.import(from, G(n), none);
                TyNode::Array(u, n)
            }
            TyNode::Slice(u) => TyNode::Slice(self.import_ty_with(from, G(u), f)),
            TyNode::FnPtr(ps, r) => {
                let ps: Vec<(Mode, TyId)> = from
                    .modes_tys(ps)
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|(m, t)| (m, self.import_ty_with(from, G(t), f)))
                    .collect();
                let ps = self.mode_ty_list(&ps);
                TyNode::FnPtr(ps, self.import_ty_with(from, G(r), f))
            }
            TyNode::ExternFn(ps, r) => {
                let ps: Vec<TyId> = from
                    .tys(ps)
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|t| self.import_ty_with(from, G(t), f))
                    .collect();
                let ps = self.ty_list(&ps);
                TyNode::ExternFn(ps, self.import_ty_with(from, G(r), f))
            }
            n => n,
        };
        self.ty(node)
    }

    /// Bring a type in, substituting in the logical indices of a permission
    /// type or an indexed type (`Ty.substIdx`).
    pub fn import_ty_idx(
        &mut self,
        from: &Store,
        t: G<TyId>,
        f: &mut impl FnMut(Name) -> Option<TermId>,
    ) -> TyId {
        match from.ty_node(t.0) {
            TyNode::Perm(..) | TyNode::Indexed(..) => self.import_ty_with(from, t, f),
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

    /// Substitute in the logical indices of a type of this store.
    pub fn subst_idx(&mut self, t: TyId, f: &mut impl FnMut(Name) -> Option<TermId>) -> TyId {
        match self.ty_node(t) {
            TyNode::Perm(k, i) => {
                let i = self.subst(i, f);
                self.ty(TyNode::Perm(k, i))
            }
            TyNode::Indexed(n, is) => {
                let is: Vec<TermId> = self.terms(is).collect();
                let is: Vec<TermId> = is.into_iter().map(|i| self.subst(i, f)).collect();
                let is = self.term_list(&is);
                self.ty(TyNode::Indexed(n, is))
            }
            TyNode::Ptr(u) => {
                let u = self.subst_idx(u, f);
                self.ty(TyNode::Ptr(u))
            }
            TyNode::Array(u, n) => {
                let u = self.subst_idx(u, f);
                self.ty(TyNode::Array(u, n))
            }
            TyNode::Slice(u) => {
                let u = self.subst_idx(u, f);
                self.ty(TyNode::Slice(u))
            }
            TyNode::Ref(k, e, u) => {
                let k = self.subst(k, f);
                let u = self.subst_idx(u, f);
                self.ty(TyNode::Ref(k, e, u))
            }
            _ => t,
        }
    }

    /// The variables of a term, each once, in the order they first occur.
    pub fn vars(&self, t: TermId, out: &mut Vec<Name>) {
        match self.node(t) {
            Node::Var(x) => {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            Node::App(f, a) => {
                self.vars(f, out);
                self.vars(a, out);
            }
            _ => {}
        }
    }

    /// Whether a variable occurs in a term.
    pub fn mentions(&self, t: TermId, x: Name) -> bool {
        match self.node(t) {
            Node::Var(y) => y == x,
            Node::App(f, a) => self.mentions(f, x) || self.mentions(a, x),
            _ => false,
        }
    }

    /// Whether a variable occurs in the logical indices of a type.
    pub fn ty_mentions(&self, t: TyId, x: Name) -> bool {
        match self.ty_node(t) {
            TyNode::Perm(_, i) => self.mentions(i, x),
            TyNode::Indexed(_, is) => self.terms(is).any(|i| self.mentions(i, x)),
            TyNode::Ptr(u) | TyNode::Array(u, _) | TyNode::Slice(u) => self.ty_mentions(u, x),
            TyNode::Ref(k, _, u) => self.mentions(k, x) || self.ty_mentions(u, x),
            TyNode::FnPtr(ps, r) => {
                self.ty_mentions(r, x) || self.modes_tys(ps).any(|(_, t)| self.ty_mentions(t, x))
            }
            TyNode::ExternFn(ps, r) => {
                self.ty_mentions(r, x) || self.tys(ps).any(|t| self.ty_mentions(t, x))
            }
            _ => false,
        }
    }

    /// Whether a type mentions one of `names`, as a type parameter or as the
    /// name of a declaration: preparation names every abstract type and
    /// prepared shape that mentions a destructured type.
    pub fn ty_scoped(&self, t: TyId, names: &[Name]) -> bool {
        match self.ty_node(t) {
            TyNode::Param(n) | TyNode::Named(n) | TyNode::Indexed(n, _) => names.contains(&n),
            TyNode::Ptr(u) | TyNode::Array(u, _) | TyNode::Slice(u) | TyNode::Ref(_, _, u) => {
                self.ty_scoped(u, names)
            }
            TyNode::FnPtr(ps, r) => {
                self.ty_scoped(r, names) || self.modes_tys(ps).any(|(_, t)| self.ty_scoped(t, names))
            }
            TyNode::ExternFn(ps, r) => {
                self.ty_scoped(r, names) || self.tys(ps).any(|t| self.ty_scoped(t, names))
            }
            _ => false,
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

    /// Evaluate what is closed: arithmetic and comparison of literals, and
    /// the element, field and length of a value built by an update or a
    /// literal (`eval` of the model).
    pub fn integer_term(&mut self, n: i128) -> TermId {
        let magnitude = self.unsigned_term(n.unsigned_abs());
        if n < 0 {
            let neg = self.konst(NEG);
            self.app(neg, magnitude)
        } else {
            magnitude
        }
    }

    pub fn unsigned_term(&mut self, n: u128) -> TermId {
        if let Ok(n) = u64::try_from(n) {
            self.nat(n)
        } else {
            self.big_nat(n.into())
        }
    }

    fn signed_term(&mut self, n: num_bigint::BigInt) -> TermId {
        let magnitude = self.big_nat(n.magnitude().clone());
        if n.sign() == num_bigint::Sign::Minus {
            let neg = self.konst(NEG);
            self.app(neg, magnitude)
        } else {
            magnitude
        }
    }

    fn signed_value(&self, t: TermId) -> Option<num_bigint::BigInt> {
        if let Node::App(f, x) = self.node(t)
            && self.node(f) == Node::Const(NEG)
        {
            return Some(-num_bigint::BigInt::from(self.natural(x)?));
        }
        self.natural(t).map(num_bigint::BigInt::from)
    }

    fn eval_integer(&mut self, op: Name, x: TermId, y: TermId) -> Option<TermId> {
        use num_bigint::BigInt;
        let typed = op.integer_op();
        if typed.is_none() && !matches!(op, EQ | NE | LT | LE) {
            return None;
        }
        let (x, y) = (self.signed_value(x)?, self.signed_value(y)?);
        let Some((base, bits, signed)) = typed else {
            return Some(self.boolean(match op {
                EQ => x == y,
                NE => x != y,
                LT => x < y,
                _ => x <= y,
            }));
        };
        let zero = BigInt::from(0);
        let modulus = BigInt::from(1) << bits;
        let (low, high) = if signed {
            let high = BigInt::from(1) << (bits - 1);
            (-&high, high)
        } else {
            (zero.clone(), modulus.clone())
        };
        if x < low || x >= high {
            return None;
        }
        let count = if matches!(base, SHL32 | SHR32) {
            y.to_u32().filter(|n| *n < bits)?
        } else {
            if y < low || y >= high {
                return None;
            }
            0
        };
        let mask = &modulus - 1;
        let decode = |z: BigInt| {
            let z = z & &mask;
            if signed && z >= high { z - &modulus } else { z }
        };
        let n = match base {
            ADD => x + y,
            SUB => x - y,
            MUL => x * y,
            DIV if y != zero => x / y,
            MOD if y != zero => x % y,
            SHL32 => decode(x << count),
            SHR32 => x >> count,
            BAND => decode(x & y),
            BOR => decode(x | y),
            BXOR => decode(x ^ y),
            _ => return None,
        };
        Some(self.signed_term(n))
    }

    pub fn eval(&mut self, t: TermId, ops: &Ops) -> TermId {
        if let Some((op, x, y)) = self.as_binary(t) {
            let (x, y) = (self.eval(x, ops), self.eval(y, ops));
            let value = match (self.node(x), self.node(y)) {
                (Node::Nat(m), Node::Nat(n)) => match op {
                    ADD => m.checked_add(n).map(Node::Nat),
                    MUL => m.checked_mul(n).map(Node::Nat),
                    SUB => (n <= m).then(|| Node::Nat(m - n)),
                    DIV => (n != 0).then(|| Node::Nat(m / n)),
                    MOD => (n != 0).then(|| Node::Nat(m % n)),
                    SHL32 => (m <= u64::from(u32::MAX) && n < 32)
                        .then(|| Node::Nat((m << n) & u64::from(u32::MAX))),
                    SHR32 => (m <= u64::from(u32::MAX) && n < 32).then(|| Node::Nat(m >> n)),
                    BAND => Some(Node::Nat(m & n)),
                    BOR => Some(Node::Nat(m | n)),
                    BXOR => Some(Node::Nat(m ^ n)),
                    LT => Some(Node::Bool(m < n)),
                    LE => Some(Node::Bool(m <= n)),
                    NE => Some(Node::Bool(m != n)),
                    EQ => Some(Node::Bool(m == n)),
                    _ => None,
                },
                (Node::Bool(m), Node::Bool(n)) => match op {
                    EQ => Some(Node::Bool(m == n)),
                    BAND => Some(Node::Bool(m & n)),
                    BOR => Some(Node::Bool(m | n)),
                    BXOR => Some(Node::Bool(m ^ n)),
                    LT => Some(Node::Bool(!m && n)),
                    NE => Some(Node::Bool(m != n)),
                    _ => None,
                },
                _ if op == EQ => (x == y).then_some(Node::Bool(true)),
                _ => None,
            };
            return match value {
                Some(v) => self.term(v),
                None if op.integer_op().is_some() => self
                    .eval_integer(op, x, y)
                    .unwrap_or_else(|| self.mk2(op, x, y)),
                None if (matches!(op, ADD | MUL)
                    || matches!(self.node(x), Node::BigNat(_))
                    || matches!(self.node(y), Node::BigNat(_)))
                    && self.is_nat(x)
                    && self.is_nat(y) =>
                {
                    self.eval_big(op, x, y)
                }
                None if op == INDEX => self.index_of(x, y),
                None => self
                    .eval_integer(op, x, y)
                    .unwrap_or_else(|| self.mk2(op, x, y)),
            };
        }
        match self.node(t) {
            Node::App(f, x) => {
                if let Node::Const(c) = self.node(f) {
                    if c == NOT {
                        let x = self.eval(x, ops);
                        return match self.node(x) {
                            Node::Bool(b) => self.boolean(!b),
                            _ => self.negated(x),
                        };
                    }
                    if c == LEN {
                        let x = self.eval(x, ops);
                        return self.len_of(x);
                    }
                    if let Some(field) = ops.proj_field(c) {
                        let x = self.eval(x, ops);
                        return self.proj_of(c, field, x, ops);
                    }
                }
                let f2 = self.eval(f, ops);
                let x2 = self.eval(x, ops);
                self.app(f2, x2)
            }
            _ => t,
        }
    }

    /// Slow path only for overflow or a large operand. The bounded linear
    /// procedure remains separate from this unbounded closed evaluation.
    fn eval_big(&mut self, op: Name, x: TermId, y: TermId) -> TermId {
        let m = self.natural(x).unwrap();
        let n = self.natural(y).unwrap();
        match op {
            ADD => self.big_nat(m + n),
            MUL => self.big_nat(m * n),
            SUB if n <= m => self.big_nat(m - n),
            DIV if n != BigUint::default() => self.big_nat(m / n),
            MOD if n != BigUint::default() => self.big_nat(m % n),
            BAND => self.big_nat(m & n),
            BOR => self.big_nat(m | n),
            BXOR => self.big_nat(m ^ n),
            LT => self.boolean(m < n),
            LE => self.boolean(m <= n),
            NE => self.boolean(m != n),
            EQ => self.boolean(m == n),
            _ => self.mk2(op, x, y),
        }
    }

    /// If `t` is `op a b c`, its parts.
    fn as_ternary(&self, t: TermId, op: Name) -> Option<(TermId, TermId, TermId)> {
        if let Node::App(f, c) = self.node(t)
            && let Some((o, a, b)) = self.as_binary(f)
            && o == op
        {
            return Some((a, b, c));
        }
        None
    }

    /// The elements of an array literal's term, `arr e0 e1 ..`.
    fn arr_elems(&self, t: TermId, out: &mut Vec<TermId>) -> bool {
        match self.node(t) {
            Node::Const(c) => c == ARR,
            Node::App(f, e) => {
                let ok = self.arr_elems(f, out);
                out.push(e);
                ok
            }
            _ => false,
        }
    }

    /// `index t i`, simplified where `t` is an update, a range or a literal.
    fn index_of(&mut self, t: TermId, i: TermId) -> TermId {
        if let Some((u, j, v)) = self.as_ternary(t, UPDATE) {
            if j == i {
                return v;
            }
            return match (self.node(j), self.node(i)) {
                _ if self.is_nat(j) && self.is_nat(i) => self.index_of(u, i),
                _ => self.mk2(INDEX, t, i),
            };
        }
        if let Some((u, lo, _)) = self.as_ternary(t, SLICE) {
            return match (self.node(lo), self.node(i)) {
                (Node::Nat(l), Node::Nat(k)) => match l.checked_add(k) {
                    Some(n) => {
                        let n = self.nat(n);
                        self.index_of(u, n)
                    }
                    None => {
                        let n = self.big_nat(BigUint::from(l) + k);
                        self.index_of(u, n)
                    }
                },
                _ if self.is_nat(lo) && self.is_nat(i) => {
                    let n = self.big_nat(self.natural(lo).unwrap() + self.natural(i).unwrap());
                    self.index_of(u, n)
                }
                (Node::Nat(0), _) => self.index_of(u, i),
                _ => self.mk2(INDEX, t, i),
            };
        }
        if let Some((crate::intern::ARR_REPEAT, v, n)) = self.as_binary(t)
            && let (Node::Nat(i), Node::Nat(n)) = (self.node(i), self.node(n))
            && i < n
        {
            return v;
        }
        let mut es = Vec::new();
        if self.arr_elems(t, &mut es)
            && let Node::Nat(k) = self.node(i)
            && let Some(&e) = usize::try_from(k).ok().and_then(|k| es.get(k))
        {
            return e;
        }
        self.mk2(INDEX, t, i)
    }

    /// The length of a sequence, simplified through updates, ranges and
    /// literals.
    fn len_of(&mut self, t: TermId) -> TermId {
        if let Node::Bytes(i) = self.node(t) {
            return self.nat(self.byte_string(i).len() as u64);
        }
        if let Some((u, _, _)) = self.as_ternary(t, UPDATE) {
            return self.len_of(u);
        }
        if let Node::App(f, _) = self.node(t)
            && let Some((u, _, _)) = self.as_ternary(f, crate::intern::SPLICE)
        {
            return self.len_of(u);
        }
        if let Some((_, lo, hi)) = self.as_ternary(t, SLICE) {
            return match (self.node(lo), self.node(hi)) {
                (Node::Nat(l), Node::Nat(h)) if l <= h => self.nat(h - l),
                _ if self.is_nat(lo) && self.is_nat(hi) => self.eval_big(SUB, hi, lo),
                (Node::Nat(0), _) => hi,
                _ => self.mk2(SUB, hi, lo),
            };
        }
        if let Some((crate::intern::ARR_REPEAT, _, n)) = self.as_binary(t) {
            return n;
        }
        let mut es = Vec::new();
        if self.arr_elems(t, &mut es) {
            return self.nat(es.len() as u64);
        }
        let len = self.konst(LEN);
        self.app(len, t)
    }

    /// The snapshot of a field, simplified through field updates. `proj` is
    /// the field's projection.
    fn proj_of(&mut self, proj: Name, field: Name, t: TermId, ops: &Ops) -> TermId {
        if let Some((op, u, v)) = self.as_binary(t)
            && let Some(g) = ops.set_field(op)
        {
            return if g == field {
                v
            } else {
                self.proj_of(proj, field, u, ops)
            };
        }
        self.proj(t, proj)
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

    /// Match a parameter's type against an argument's: the logical indices
    /// of the parameter's type, and the key of a reference, may be
    /// variables of the pattern.
    #[inline]
    pub fn match_ty(&self, p: TyId, vars: &[Name], t: TyId, b: &mut Binds) -> bool {
        match self.ty_node(p) {
            TyNode::Indexed(..) | TyNode::Perm(..) | TyNode::Ref(..) => {
                self.match_indexed(p, vars, t, b)
            }
            _ => p == t,
        }
    }

    fn match_indexed(&self, p: TyId, vars: &[Name], t: TyId, b: &mut Binds) -> bool {
        match (self.ty_node(p), self.ty_node(t)) {
            (TyNode::Indexed(n, is), TyNode::Indexed(m, js)) => {
                n == m
                    && self.words(is).len() == self.words(js).len()
                    && self
                        .terms(is)
                        .zip(self.terms(js))
                        .all(|(i, j)| self.match_term(i, vars, j, b))
            }
            (TyNode::Perm(k, i), TyNode::Perm(j, u)) => k == j && self.match_term(i, vars, u, b),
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
    fn character_string_and_float_types_have_distinct_ids() {
        let mut st = Store::default();
        let kinds = [
            TyNode::Char,
            TyNode::Str,
            TyNode::Float(32),
            TyNode::Float(64),
        ];
        let ids = kinds.map(|kind| st.ty(kind));
        for (kind, id) in kinds.into_iter().zip(ids) {
            assert_eq!(st.ty_node(id), kind);
        }
    }

    #[test]
    fn literal_bytes_do_not_intern_as_symbols() {
        let mut st = Store::default();
        let mut names = Names::default();
        let eq = st.konst(names.intern("eq"));
        let bytes = st.bytes("eq");
        assert_ne!(bytes, eq);
        assert_eq!(bytes, st.bytes("eq"));
    }

    #[test]
    fn evaluation_matches_the_reference() {
        let mut st = Store::default();
        let (two, three) = (st.nat(2), st.nat(3));
        let sum = st.mk2(ADD, two, three);
        let five = st.nat(5);
        let ops = Ops::default();
        assert_eq!(st.eval(sum, &ops), five);
        // subtraction below zero and division by zero stay as they are
        let under = st.mk2(SUB, two, three);
        assert_eq!(st.eval(under, &ops), under);
        let zero = st.nat(0);
        let by_zero = st.mk2(DIV, two, zero);
        assert_eq!(st.eval(by_zero, &ops), by_zero);
        // a term equals itself even when nothing is known of it
        let mut names = Names::default();
        let x = st.var(names.intern("x"));
        let same = st.mk2(EQ, x, x);
        let yes = st.boolean(true);
        assert_eq!(st.eval(same, &ops), yes);
        let lt = st.mk2(LT, two, three);
        let not = st.negated(lt);
        let no = st.boolean(false);
        assert_eq!(st.eval(not, &ops), no);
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
