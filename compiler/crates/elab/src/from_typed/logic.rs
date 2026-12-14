//! Logical terms and propositions of the typed tree as Core terms
//! (`core.syntax.terms`): the generic logical group, `needs` and `gives`
//! of a signature, and the logical arguments of a call.
//!
//! A run-time value appears in logic only as `Model(e)` (chapter 5), at its
//! model: an unsigned integer's is a `Nat`, a signed integer's an `Int`
//! (the value of its snapshot, as `ops.by.prop` states it), a `bool`'s the
//! `Bool` it is. In a signature `e` is a parameter or the result, or a
//! field of one, named by its snapshot. In a body the model of a local is
//! the content it has where the term stands: a current value `now i x`,
//! which the checker's fill pass resolves (`logic.capture`).
//!
//! The operators of the logic map to the prelude's: `Nat.add`, `Nat.mul`,
//! `Nat.le`, `Int.add` .. `Int.lt`; `a < b` on `Nat` is `Nat.le (a + 1) b`;
//! `Nat - Nat` is the `Int` `Int.subNatNat a b`; a `Nat` operand of an `Int`
//! operation is `Int.ofNat a`. `==` and `===` on `Nat`, `Int`, `Bool` and
//! `Prop` are both `Eq`; `!p` is `p -> False`; `p ==> q` is `p -> q`;
//! `p <==> q` is `(p -> q) && (q -> p)`; `forall x: A. p` is `(x: A) -> p`.

use super::{R, Types, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel as k;
use proverb_core::chapter13::tree as t_;
use proverb_typed as t;
use std::collections::{BTreeMap, BTreeSet};

/// The logical sorts a term of the logic has (chapter 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sort {
    Nat,
    Int,
    Bool,
    Prop,
    /// A logical struct or enum, or a type parameter (`core.decl.inductive`).
    Other(t::TyId),
}

/// Where a term is lowered: which locals it may name, and the binders of
/// the quantifiers and implications around it, innermost last (`None`
/// for a binder no source name refers to).
pub(super) struct Scope<'s> {
    /// The locals of the logic: the generic group, `needs` and `gives`.
    pub logical: &'s [t::LocalId],
    /// The run-time locals whose model a term may take: the parameters and
    /// the result of a signature; none in a body yet.
    pub modeled: &'s [t::LocalId],
    pub names: &'s [String],
    /// The named parts of a tuple result (`-> (r: T, o: bool)`), each the
    /// component of the result's snapshot.
    pub parts: Vec<(t::LocalId, c::TmTree)>,
    binders: Vec<Option<t::LocalId>>,
    /// `logic.match.refine`: in an arm of a `match` on a logical variable,
    /// the variable, the depth of `binders` there and the arm's
    /// constructor at that depth.
    refined: Vec<(t::LocalId, usize, c::TmTree)>,
    /// In a logic fn's body: the fn, for structural recursion
    /// (`logic.fn.total.nested`).
    this: Option<This>,
    /// The induction hypotheses in scope: for a field bound by a `match` on
    /// parameter `p`, the binder (its position in `binders`) whose type is
    /// the fn at that field, and whether the hypothesis takes the other
    /// parameters and the `needs` proofs (see [`This::generalized`]).
    ih: Vec<(t::LocalId, usize, usize, bool)>,
    /// In a body, the next id for a current value (`now i x`): the model
    /// of a local is its content where the term stands, which the
    /// checker's fill pass writes in.
    pub next_id: Option<u32>,
    /// In a logic fn's body, the holes its calls leave to the search
    /// (`elab.hole`); elsewhere `None`, and a call must be given its proof.
    pub holes: Option<Vec<super::holes::Hole>>,
    /// In a trait's logical member's signature, the trait: a call of one
    /// of its members at `Self` is that member's field of the interface
    /// (`core.check.trait`), named by [`field_var`].
    interface: Option<String>,
    /// What the term about to be lowered proves, where a proof is due and
    /// its proposition is the one expected there (a `match`, a block):
    /// taken by the next term lowered, so it reaches only that one.
    goal: Option<c::TmTree>,
    /// The proofs a `rewrite` has bound again (`logic.rewrite.compare`):
    /// the local, the depth of `binders` it is bound at, and its rewritten
    /// proposition over the binders before it; the newest of a local is
    /// its proposition, not the one it was declared with.
    rewritten: Vec<(t::LocalId, usize, c::TmTree)>,
}

/// The short name of the logic fn being defined, for a hole's message.
fn this_name(this: &Option<This>) -> String {
    let path = this.as_ref().map_or("", |t| t.path.as_str());
    path.rsplit("::").next().unwrap_or(path).to_string()
}

/// The logic fn whose body is being lowered.
struct This {
    path: String,
    /// Its parameters.
    params: Vec<t::LocalId>,
    /// Its result type, over `locals`.
    ret: c::TmTree,
    /// Its binders in order: logical parameters, parameters, `needs`.
    locals: Vec<t::LocalId>,
    /// The type of each of `locals`, over those before it.
    domains: Vec<c::TmTree>,
    /// How many of `locals` are logical parameters.
    logical: usize,
    /// For a fn with a measure, `#[decreases(m)]`, the measure over
    /// `locals`: a recursive call is a call of the recursion, the binder
    /// after `locals` (`logic.fn.total`).
    fuel: Option<c::TmTree>,
}

impl This {
    /// The binders a `match` on parameter `p` takes into its motive
    /// (`logic.fn.total.nested`): the other parameters and the `needs`
    /// proofs, whose types may mention `p`, so a recursive call may pass
    /// any arguments for them. Empty when there are none.
    fn generalized(&self, p: t::LocalId) -> Vec<usize> {
        // A fn with a measure recurses through its recursion, never a
        // hypothesis, and the measure's bound is the fn's own binders.
        if self.fuel.is_some() {
            return vec![];
        }
        (self.logical..self.locals.len())
            .filter(|&j| self.locals[j] != p)
            .collect()
    }
}

/// `t`, a term over the first `n` binders of a [`This`], with binder `j`
/// replaced by `vals[j]`, each a term where the result stands.
fn rebase(t: &c::TmTree, n: usize, vals: &[c::TmTree]) -> c::TmTree {
    super::holes::map_free(t, 0, &|j, d| {
        let j = j as usize;
        if j < n {
            super::holes::shift(&vals[n - 1 - j], d)
        } else {
            c::TmTree::Bound {
                i: (j - n) as u32 + d,
            }
        }
    })
}

/// The type of a logical entry as lowering builds it, a tree, before it
/// is put in the program's store as a [`c::LogicalTy`].
#[derive(Debug, Clone, PartialEq)]
pub(super) enum Entry {
    /// A proposition or a logical value's type.
    Ty(c::TmTree),
    /// A permission type of a name, at its indices.
    Perm {
        name: String,
        indices: Vec<c::TmTree>,
    },
    /// A root permission.
    Root(c::RootPerm),
    /// An entry over a runtime type not yet known, at that type's model
    /// type (`core.entry.held`).
    Held(c::TmTree),
}

impl Entry {
    /// The entry's type in the store `st`.
    pub(super) fn core(&self, st: &mut proverb_store::terms::Store) -> c::LogicalTy {
        match self {
            Entry::Ty(t) => c::LogicalTy::Ty {
                r#type: t_::id(st, t),
            },
            Entry::Perm { name, indices } => c::LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|i| t_::id(st, i)).collect(),
            },
            Entry::Root(r) => c::LogicalTy::Root { r: *r },
            Entry::Held(m) => c::LogicalTy::Held {
                model: t_::id(st, m),
            },
        }
    }
}

impl<'s> Scope<'s> {
    pub fn new(
        logical: &'s [t::LocalId],
        modeled: &'s [t::LocalId],
        names: &'s [String],
    ) -> Scope<'s> {
        Scope {
            logical,
            modeled,
            names,
            parts: vec![],
            binders: vec![],
            refined: vec![],
            this: None,
            ih: vec![],
            next_id: None,
            holes: None,
            interface: None,
            goal: None,
            rewritten: vec![],
        }
    }

    /// A scope in a body, its current values numbered from `next_id`.
    pub fn in_body(logical: &'s [t::LocalId], names: &'s [String], next_id: u32) -> Scope<'s> {
        Scope {
            next_id: Some(next_id),
            ..Scope::new(logical, &[], names)
        }
    }

    /// The binder of local `x` where a term stands.
    fn local_at(&self, x: t::LocalId) -> Option<c::TmTree> {
        let i = self.binders.iter().rev().position(|b| *b == Some(x));
        // An arm's constructor stands for the variable it refines, unless
        // a binder of the arm shadows it.
        if let Some((_, depth, v)) = self.refined.iter().rev().find(|(y, _, _)| *y == x)
            && i.is_none_or(|i| self.binders.len() - 1 - i < *depth)
        {
            return Some(super::holes::shift(v, (self.binders.len() - depth) as u32));
        }
        Some(c::TmTree::Bound { i: i? as u32 })
    }

    fn under<T>(&mut self, b: Option<t::LocalId>, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.binders.push(b);
        let r = f(self);
        self.binders.pop();
        r
    }
}

/// The type `t` names the constant `name`: a field type in which a logical
/// type mentions itself other than as the whole field.
fn names_const(t: &c::TmTree, name: &str) -> bool {
    match t {
        c::TmTree::Const { name: n, .. } => n == name,
        c::TmTree::App { f, a } => names_const(f, name) || names_const(a, name),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            names_const(domain, name) || names_const(body, name)
        }
        c::TmTree::LetE { ty, value, body } => {
            names_const(ty, name) || names_const(value, name) || names_const(body, name)
        }
        _ => false,
    }
}

/// A record holding only proofs and deeds has no state beyond its
/// indices (types.logical.snapshot.perm). Its nominal type marker
/// cannot be observed. Use the unique constructor, still checking
/// that the operand is live and of that type. An inner permission
/// record can have state of its own and is never treated as a deed.
pub(super) fn record_equality(
    record: &c::PermRecord,
    ty: c::TmTree,
    a: c::TmTree,
    b: c::TmTree,
) -> c::TmTree {
    let observe = |value| {
        if let c::TmTree::ShapeTy { s } = &ty
            && record.values.is_empty()
            && record.fields.iter().all(|(_, t)| match t {
                c::LogicalTy::Ty { .. } => true,
                c::LogicalTy::Perm { name, .. } => name == "Deed",
                _ => false,
            })
        {
            c::TmTree::LetE {
                ty: Box::new(ty.clone()),
                value: Box::new(value),
                body: Box::new(c::TmTree::Record {
                    s: s.clone(),
                    values: vec![],
                }),
            }
        } else {
            value
        }
    };
    let (a, b) = (observe(a), observe(b));
    t_::eq(ty, a, b)
}

/// The type of the values of a shape (`Shape.asType`): a scalar's type,
/// or the shape's own type.
fn shape_type(s: c::ShapeTree) -> c::TmTree {
    match s {
        c::ShapeTree::Scalar { r#type } => *r#type,
        s => c::TmTree::ShapeTy { s },
    }
}

/// The name a type argument left to elaboration stands under while the
/// arguments of the call find it ([`Types::generic_args`]).
const OPEN_TYPE: &str = "?type";

/// Matches `pattern`, whose variables in `solved` stand for what is to be
/// found, against `given`, recording what each stands for where `given`
/// has the same shape: first-order, with no unfolding. A variable met
/// again must match what it was found to be; a mismatch leaves it as is,
/// and the kernel reports the call.
pub(super) fn first_order_match(
    pattern: &c::TmTree,
    given: &c::TmTree,
    solved: &mut Vec<(String, Option<c::TmTree>)>,
) {
    match_under(pattern, given, 0, solved)
}

/// [`first_order_match`] under `depth` binders of both.
fn match_under(
    pattern: &c::TmTree,
    given: &c::TmTree,
    depth: u32,
    solved: &mut Vec<(String, Option<c::TmTree>)>,
) {
    use c::TmTree as T;
    match (pattern, given) {
        (T::Var { x }, _) if solved.iter().any(|(y, _)| y == x) => {
            let slot = solved
                .iter_mut()
                .find(|(y, _)| y == x)
                .expect("a variable to find");
            if slot.1.is_none() {
                slot.1 = super::holes::unshift(given, depth);
            }
        }
        (T::App { f, a }, T::App { f: g, a: b }) => {
            match_under(f, g, depth, solved);
            match_under(a, b, depth, solved);
        }
        (T::Pi { domain: d, body: p }, T::Pi { domain: e, body: q })
        | (T::Lam { domain: d, body: p }, T::Lam { domain: e, body: q }) => {
            match_under(d, e, depth, solved);
            match_under(p, q, depth + 1, solved);
        }
        _ => {}
    }
}

/// The local an expression names, read in place or moved out.
pub(super) fn named_local(a: &t::Expr) -> Option<t::LocalId> {
    match &a.kind {
        t::ExprKind::Local(x) => Some(*x),
        t::ExprKind::Use { place, .. } => match &place.kind {
            t::ExprKind::Local(x) => Some(*x),
            _ => None,
        },
        _ => None,
    }
}

/// `a === b` on `Bool`, decided: `b` when `a`, else `!b`.
fn bool_eq(a: c::TmTree, b: c::TmTree) -> c::TmTree {
    let motive = c::TmTree::Lam {
        domain: Box::new(t_::c("Bool", &[])),
        body: Box::new(t_::c("Bool", &[])),
    };
    let not_b = t_::app(t_::c("Bool.not", &[]), b.clone());
    t_::apps(t_::c("Bool.rec", &[1]), [motive, not_b, b, a])
}

/// The `Nat` quotients `a / m` and `a % m` written in `t` that mention
/// no variable bound inside `t`, as `(a, m)`, each pair once, in the order
/// met. Each gives its facts where it is written (owner decision of
/// 2026-12-10: `%` acts as a call whose `gives` carry them; no rule yet).
pub(super) fn quotients(t: &c::TmTree) -> Vec<(c::TmTree, c::TmTree)> {
    fn closed(t: &c::TmTree, depth: u32) -> bool {
        match t {
            c::TmTree::Bound { i } => *i < depth,
            c::TmTree::Var { .. }
            | c::TmTree::Const { .. }
            | c::TmTree::Nat { .. }
            | c::TmTree::Sort { .. }
            | c::TmTree::Now { .. } => true,
            c::TmTree::App { f, a } => closed(f, depth) && closed(a, depth),
            c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
                closed(domain, depth) && closed(body, depth + 1)
            }
            c::TmTree::Field { t, .. } => closed(t, depth),
            _ => false,
        }
    }
    fn walk(t: &c::TmTree, out: &mut Vec<(c::TmTree, c::TmTree)>) {
        if let c::TmTree::App { f, a: m } = t
            && let c::TmTree::App { f: head, a } = &**f
            && let c::TmTree::Const { name, .. } = &**head
            && matches!(name.as_str(), "Nat.mod" | "Nat.div")
            && closed(a, 0)
            && closed(m, 0)
        {
            let pair = ((**a).clone(), (**m).clone());
            if !out.contains(&pair) {
                out.push(pair);
            }
        }
        match t {
            c::TmTree::App { f, a } => {
                walk(f, out);
                walk(a, out);
            }
            c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
                walk(domain, out);
                walk(body, out);
            }
            c::TmTree::LetE { ty, value, body } => {
                walk(ty, out);
                walk(value, out);
                walk(body, out);
            }
            c::TmTree::Field { t, .. } | c::TmTree::IsBool { t, .. } => walk(t, out),
            _ => {}
        }
    }
    let mut out = vec![];
    walk(t, &mut out);
    out
}

/// What `a % m` and `a / m` on `Nat` give, as `(proposition, proof)`: the
/// remainder is below a positive divisor (outright when the divisor is a
/// positive numeral), and `a = (a / m) * m + a % m`, by the prelude's
/// `Nat.mod_lt` and `Nat.div_mod_eq`.
pub(super) fn quotient_gives(a: &c::TmTree, m: &c::TmTree) -> [(c::TmTree, c::TmTree); 2] {
    let positive = matches!(m, c::TmTree::Nat { n } if n.bytes().any(|b| b != b'0'));
    quotient_facts(a, m, positive)
}

/// [`quotient_gives`] for a divisor known positive, such as a power of two
/// at a numeral, whose `1 <= m` the kernel decides by computing.
pub(super) fn quotient_gives_positive(a: &c::TmTree, m: &c::TmTree) -> [(c::TmTree, c::TmTree); 2] {
    quotient_facts(a, m, true)
}

fn quotient_facts(a: &c::TmTree, m: &c::TmTree, positive: bool) -> [(c::TmTree, c::TmTree); 2] {
    let r = t_::nat_op("Nat.mod", a.clone(), m.clone());
    let q = t_::nat_op("Nat.div", a.clone(), m.clone());
    let one = c::TmTree::Nat { n: "1".into() };
    // A positive divisor: the fact holds outright, its premise `1 <= m`
    // decided by the kernel (`Nat.ble.sound 1 m rfl`).
    let below = if positive {
        t_::nat_lt(r.clone(), m.clone())
    } else {
        pi(
            t_::nat_le(one.clone(), m.clone()),
            t_::nat_lt(r.clone(), m.clone()),
        )
    };
    let split = t_::eq(
        t_::c("Nat", &[]),
        a.clone(),
        t_::nat_op("Nat.add", t_::nat_op("Nat.mul", q, m.clone()), r),
    );
    let lemma = |name: &str| t_::apps(t_::c(name, &[]), [a.clone(), m.clone()]);
    let below_proof = if positive {
        let decided = t_::apps(
            t_::c("Eq.refl", &[1]),
            [t_::bool_ty(), t_::c("Bool.true", &[])],
        );
        t_::app(
            lemma("Nat.mod_lt"),
            t_::apps(t_::c("Nat.ble.sound", &[]), [one, m.clone(), decided]),
        )
    } else {
        lemma("Nat.mod_lt")
    };
    [(below, below_proof), (split, lemma("Nat.div_mod_eq"))]
}

/// The name a binder of the scope stands under while a term is taken
/// apart as if closed.
fn binder_var(i: u32) -> String {
    format!("%binder{i}")
}

/// `t` with each of the `n` innermost binders of the scope, free in `t`,
/// a variable, so that a walk that wants a closed term can take it.
fn close_binders(t: &c::TmTree, n: u32) -> c::TmTree {
    super::holes::map_free(t, 0, &|j, d| {
        if j < n {
            c::TmTree::Var { x: binder_var(j) }
        } else {
            c::TmTree::Bound { i: j + d }
        }
    })
}

/// `t` with those variables the binders again, under `extra` more binders
/// than where they were taken; `None` where `t` has a form the walk does
/// not look into.
fn open_binders(t: &c::TmTree, n: u32, extra: u32) -> Option<c::TmTree> {
    let mut t = t.clone();
    for i in 0..n {
        t = super::search::abstract_var(&t, &binder_var(i), i + extra)?;
    }
    Some(t)
}

fn pi(domain: c::TmTree, body: c::TmTree) -> c::TmTree {
    c::TmTree::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}

fn variant_selected(shape: c::ShapeTree, value: c::TmTree, variant: &str) -> c::TmTree {
    let c::ShapeTree::Enum { variants, .. } = &shape else {
        unreachable!()
    };
    let arms = variants
        .iter()
        .map(|(name, payload)| {
            let c::ShapeTree::Record { fields, .. } = payload else {
                unreachable!()
            };
            let selected = if name == variant {
                "Bool.true"
            } else {
                "Bool.false"
            };
            fields
                .iter()
                .rev()
                .fold(t_::c(selected, &[]), |arm, (_, field)| {
                    t_::lam(c::TmTree::ShapeTy { s: field.clone() }, arm)
                })
        })
        .collect();
    let bool_ty = t_::c("Bool", &[]);
    let test = c::TmTree::Cases {
        s: shape,
        t: Box::new(value),
        r: Box::new(bool_ty.clone()),
        arms,
    };
    t_::eq(bool_ty, test, t_::c("Bool.true", &[]))
}

impl Types<'_> {
    /// The type parameter whose bound meets a bound at `ty`: `ty` itself,
    /// or the parameter whose model `<a as Model>::M` is, since a bound
    /// `a: I` is over `a`'s model (`core.check.trait`).
    fn bound_param(&self, ty: t::TyId) -> Option<&str> {
        match self.d.ty(ty) {
            t::Ty::Param(a) => Some(a),
            t::Ty::Assoc { r#trait, args, .. } if self.d.path_of(*r#trait) == super::MODEL => {
                match args.first().map(|a| self.d.ty(*a)) {
                    Some(t::Ty::Param(a)) => Some(a),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `<X as Model>::M` at a concrete `X`: `X`, which logic reads as its
    /// structural model (a type's own `Model` impl is refused).
    fn concrete_model(&self, ty: t::TyId) -> Option<t::TyId> {
        match self.d.ty(ty) {
            t::Ty::Assoc { r#trait, args, .. }
                if self.d.path_of(*r#trait) == super::MODEL
                    && !matches!(args.first().map(|a| self.d.ty(*a)), Some(t::Ty::Param(_))) =>
            {
                args.first().copied()
            }
            _ => None,
        }
    }

    fn sort(&self, node: t::NodeId, ty: t::TyId) -> R<Sort> {
        if let Some(x) = self.concrete_model(ty) {
            return Ok(match self.d.ty(x) {
                t::Ty::Int(i) if self.int(*i).1 => Sort::Int,
                t::Ty::Int(_) => Sort::Nat,
                t::Ty::Bool => Sort::Bool,
                _ => match self.sort(node, x)? {
                    Sort::Other(_) => Sort::Other(ty),
                    s => s,
                },
            });
        }
        Ok(match self.d.ty(ty) {
            t::Ty::Nat => Sort::Nat,
            t::Ty::IntLogic => Sort::Int,
            // a run-time integer in logic, as `p.len()` gives, is its model
            t::Ty::Int(i) if self.int(*i).1 => Sort::Int,
            t::Ty::Int(_) => Sort::Nat,
            t::Ty::Bool => Sort::Bool,
            t::Ty::Prop => Sort::Prop,
            t::Ty::Param(_) | t::Ty::Snap(_) | t::Ty::Arrow { .. } => Sort::Other(ty),
            t::Ty::Tuple(_) | t::Ty::Float { .. } => Sort::Other(ty),
            // Ptr is an opaque definition. Function binders may refer
            // to it, but inductives (including structural models) are
            // admitted before those definitions.
            t::Ty::Ptr(_)
                if matches!(self.d.kind, t::DeclKind::Fn(_) | t::DeclKind::LogicFn(_)) =>
            {
                Sort::Other(ty)
            }
            t::Ty::Assoc { args, .. }
                if matches!(args.first().map(|a| self.d.ty(*a)), Some(t::Ty::Param(_)))
                    || args.first().is_some_and(|a| self.bound_param(*a).is_some()) =>
            {
                Sort::Other(ty)
            }
            t::Ty::Adt { path, .. }
                if self.adt(self.d.path_of(*path)).is_some()
                    || self.env.bound.contains_key(self.d.path_of(*path))
                    || self.env.own_models.contains_key(self.d.path_of(*path)) =>
            {
                Sort::Other(ty)
            }
            _ => return unsupported(node, "a logical value of this type"),
        })
    }

    /// The sort of a value's model: a run-time integer's is `Nat` or `Int`,
    /// a `bool`'s `Bool` (`logic.model`).
    fn model_sort(&self, node: t::NodeId, ty: t::TyId) -> R<Sort> {
        Ok(match self.d.ty(ty) {
            t::Ty::Int(i) if self.int(*i).1 => Sort::Int,
            t::Ty::Int(_) => Sort::Nat,
            _ => self.sort(node, ty)?,
        })
    }

    /// The Core type of a logical type: `Nat`, `Int`, `Bool` or `Prop`.
    pub(super) fn logical_type(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.sort(node, ty)? {
            Sort::Other(_) => self.type_term(node, ty),
            s => Ok(sort_type(s)),
        }
    }

    /// The Core type of a logical struct or enum at its arguments, or of a
    /// type parameter, named by its name.
    fn type_term(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        if let Some(x) = self.concrete_model(ty) {
            return self.model_type(node, x);
        }
        match self.d.ty(ty) {
            t::Ty::Float { .. } | t::Ty::Ptr(_) => self.snapshot_type(node, ty),
            t::Ty::Param(n) => Ok(c::TmTree::Var {
                x: self.model_var(n),
            }),
            t::Ty::Tuple(ts) if ts.is_empty() => Ok(t_::unit_ty()),
            // a tuple of models, as Core's model of a tuple
            // (`Kernel::model_of_ty`): the positional record of its
            // components' models
            t::Ty::Tuple(ts) => {
                let parts = ts
                    .iter()
                    .map(|u| {
                        Ok(c::ShapeTree::Scalar {
                            r#type: Box::new(self.model_type(node, *u)?),
                        })
                    })
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TmTree::ShapeTy {
                    s: t_::positional("()", parts),
                })
            }
            t::Ty::Snap(u) => self.snapshot_type(node, *u),
            t::Ty::Arrow { param, ret } => Ok(pi(
                self.logical_type(node, *param)?,
                super::holes::shift(&self.logical_type(node, *ret)?, 1),
            )),
            // `<a as I<..>>::N`: the variable Core gives the bound `a: I`
            // for it (`core.ty.assoc`).
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => match args.first().map(|a| self.d.ty(*a)) {
                // `ModelOf<a>`: in logic a type parameter stands for its
                // model, as the kernel's model of it does
                // (`core.check.trait`).
                Some(t::Ty::Param(a)) if self.d.path_of(*r#trait) == super::MODEL => {
                    Ok(c::TmTree::Var {
                        x: self.model_var(a),
                    })
                }
                Some(t::Ty::Param(a)) => self.assoc_term(node, a, self.d.path_of(*r#trait), name),
                Some(_) => self.bound_assoc(node, self.d.path_of(*r#trait), args, name),
                None => unsupported(node, "an associated type of a concrete type in logic"),
            },
            // a struct with its own model is seen as that model
            // (`types.logical.model.replace`)
            t::Ty::Adt { path, args, .. }
                if self.env.own_models.contains_key(self.d.path_of(*path)) =>
            {
                self.own_model_type(node, self.d.path_of(*path), args)
            }
            t::Ty::Adt { indices, .. } if !indices.is_empty() => {
                unsupported(node, "a logical type with indices")
            }
            t::Ty::Adt { path, args, .. } => {
                // a std type bound to Core's own by language item
                // (`Asset C`) is Core's at its arguments' models
                if let Some(core) = self.env.bound.get(self.d.path_of(*path)) {
                    let args = args
                        .iter()
                        .map(|a| self.model_type(node, *a))
                        .collect::<R<Vec<_>>>()?;
                    return Ok(t_::apps(t_::c(core, &[]), args));
                }
                let Some(adt) = self.adt(self.d.path_of(*path)) else {
                    return unsupported(node, "a logical value of this type");
                };
                let args = args
                    .iter()
                    .map(|a| self.model_type(node, *a))
                    .collect::<R<Vec<_>>>()?;
                Ok(t_::apps(t_::c(&adt.name, &[]), args))
            }
            _ => self.logical_type(node, ty),
        }
    }

    /// A logical struct or enum, or the model of a runtime one, by the
    /// declaration's path.
    fn adt(&self, path: &str) -> Option<&super::LogicalAdt> {
        self.env
            .logical_adts
            .get(path)
            .or_else(|| self.env.models.get(path))
    }

    /// A logical struct or enum type's inductive type (its name and
    /// declaration) and arguments; for a runtime struct or enum, its
    /// model's.
    fn adt_at(
        &self,
        node: t::NodeId,
        ty: t::TyId,
    ) -> R<(&str, &super::LogicalAdt, Vec<c::TmTree>)> {
        let ty = self.concrete_model(ty).unwrap_or(ty);
        let t::Ty::Adt { path, args, .. } = self.d.ty(ty) else {
            return unsupported(node, "a logical value of this type");
        };
        let Some(adt) = self.adt(self.d.path_of(*path)) else {
            return unsupported(node, "a logical value of this type");
        };
        let args = args
            .iter()
            .map(|a| self.model_type(node, *a))
            .collect::<R<Vec<_>>>()?;
        Ok((&adt.name, adt, args))
    }

    /// A constructor of a logical struct or enum applied to its fields
    /// (`core.decl.inductive`): the type's arguments first.
    fn construct(&self, e: &t::Expr, ctor: &str, fields: Vec<c::TmTree>) -> R<c::TmTree> {
        let (path, adt, args) = self.adt_at(e.node, e.ty)?;
        if !adt.ctors.iter().any(|(c, _)| c == ctor) {
            return unsupported(e.node, "this constructor in logic");
        }
        Ok(t_::apps(
            t_::c(&format!("{path}.{ctor}"), &[]),
            args.into_iter().chain(fields),
        ))
    }

    /// A `match` in logic on a logical struct or enum (`core.decl.inductive`):
    /// its recursor, with one minor premise per constructor, in declaration
    /// order, from the first arm that covers it. The motive does not depend
    /// on the value. A minor premise takes the constructor's fields, then an
    /// induction hypothesis per recursive field, which a non-recursive body
    /// does not use. An arm's pattern is the constructor with a binding or
    /// `_` per field, or `_` or a binding for the whole value; a binding of
    /// the whole value is the constructor applied to the fields.
    fn logic_match(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        arms: &[t::Arm],
        goal: Option<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let proves = matches!(self.d.ty(e.ty), t::Ty::Proof(_));
        // `match p {}` on a proof of `False`: what is due here, from it
        if arms.is_empty() && matches!(self.d.ty(scrutinee.ty), t::Ty::Proof(_)) {
            let proof = self.term(scrutinee, s)?;
            // typed `!` where a proof is due: that proof
            let never = matches!(self.d.ty(e.ty), t::Ty::Never);
            let (ty, level) = match goal {
                Some(g) if proves || never => (g, 0),
                _ if proves => {
                    return unsupported(
                        e.node,
                        "a proof by `match` whose proposition is not known here",
                    );
                }
                _ => (self.logical_type(e.node, e.ty)?, 1),
            };
            return Ok(t_::apps(t_::c("False.elim", &[level]), [ty, proof]));
        }
        let (path, adt, args) = self.adt_at(scrutinee.node, scrutinee.ty)?;
        let inst: Vec<(String, c::TmTree)> = adt.params.iter().cloned().zip(args.clone()).collect();
        let whole_decl = t_::apps(
            t_::c(path, &[]),
            adt.params.iter().map(|p| c::TmTree::Var { x: p.clone() }),
        );
        let whole = t_::apps(t_::c(path, &[]), args.clone());
        // A `match` that proves: its proposition is the one due where it
        // stands, at each arm's constructor (`logic.match.refine`).
        let result = match (proves, goal) {
            (true, Some(g)) => g,
            (true, None) => {
                return unsupported(
                    e.node,
                    "a proof by `match` whose proposition is not known here",
                );
            }
            (false, _) => self.logical_type(e.node, e.ty)?,
        };
        // A match on a parameter of the fn being defined, at its result
        // type, gives each recursive field bound by name its hypothesis.
        let on_param = match (named_local(scrutinee), &s.this) {
            (Some(x), Some(this)) if this.ret == result => this.params.iter().position(|q| *q == x),
            _ => None,
        };
        // Its motive takes the other parameters and the `needs` proofs
        // when there are any, so a recursive call may pass other arguments.
        let general = match (on_param, &s.this) {
            (Some(p), Some(this)) => {
                let g = this.generalized(this.params[p]);
                (!g.is_empty()).then_some((p, g))
            }
            _ => None,
        };
        let motive = match &general {
            Some((p, g)) => self.general_motive(e.node, &whole, *p, g, s)?,
            None if proves => {
                // the proposition at the scrutinee abstracted: each arm
                // proves it at its constructor
                let n = s.binders.len() as u32;
                let x = close_binders(&self.term(scrutinee, s)?, n);
                let body = super::search::abstract_term(&close_binders(&result, n), &x, 0)
                    .and_then(|b| open_binders(&b, n, 1));
                let Some(body) = body else {
                    return unsupported(e.node, "a proof by `match` of a proposition of this form");
                };
                c::TmTree::Lam {
                    domain: Box::new(whole.clone()),
                    body: Box::new(body),
                }
            }
            None => c::TmTree::Lam {
                domain: Box::new(whole.clone()),
                body: Box::new(result.clone()),
            },
        };
        // A scrutinee that is a variable of the logic (`logic.match.refine`).
        let refined = named_local(scrutinee).filter(|x| s.local_at(*x).is_some());
        let mut minors = vec![];
        for (ctor, fields) in &adt.ctors {
            // The first arm that covers the constructor.
            let mut chosen = None;
            for a in arms {
                if a.guard.is_some() {
                    return unsupported(a.pat.node, "a guard in logic");
                }
                let covers = match &a.pat.kind {
                    t::PatKind::Wild | t::PatKind::Bind { sub: None, .. } => true,
                    t::PatKind::Variant { variant, .. } => variant == ctor,
                    t::PatKind::Struct { .. } => true,
                    _ => return unsupported(a.pat.node, "this pattern in logic"),
                };
                if covers {
                    chosen = Some(a);
                    break;
                }
            }
            let Some(arm) = chosen else {
                return unsupported(e.node, "a `match` in logic that misses a case");
            };
            // An arm whose fields have patterns of their own: the arms
            // that cover the constructor, matched on those fields in turn
            // (`logic.match`).
            let nested = match &arm.pat.kind {
                t::PatKind::Variant { fields: ps, .. } => ps.iter().any(tests_a_shape),
                t::PatKind::Struct { fields: ps, .. } => ps.iter().any(|(_, p)| tests_a_shape(p)),
                _ => false,
            };
            if nested {
                if proves || general.is_some() || refined.is_some() {
                    return unsupported(arm.pat.node, "a nested pattern in a proof by `match`");
                }
                let mut rows = vec![];
                let outer = s.binders.len();
                for a in arms {
                    let cols: Vec<Option<&t::Pat>> = match &a.pat.kind {
                        t::PatKind::Variant {
                            variant,
                            fields: ps,
                        } if variant == ctor => ps.iter().map(Some).collect(),
                        t::PatKind::Variant { .. } => continue,
                        t::PatKind::Struct { fields: ps, .. } => fields
                            .iter()
                            .map(|(f, _)| ps.iter().find(|(g, _)| g == f).map(|(_, q)| q))
                            .collect(),
                        t::PatKind::Wild => vec![None; fields.len()],
                        _ => {
                            return unsupported(
                                a.pat.node,
                                "a binding of the whole value beside nested patterns in logic",
                            );
                        }
                    };
                    if a.name.is_some() || cols.len() != fields.len() {
                        return unsupported(a.pat.node, "this pattern in logic");
                    }
                    rows.push(Row {
                        cols: cols
                            .into_iter()
                            .enumerate()
                            .map(|(j, q)| (outer + j, q))
                            .collect(),
                        arm: a,
                    });
                }
                let recursive = fields.iter().filter(|(_, ty)| *ty == whole_decl).count();
                s.binders
                    .extend(std::iter::repeat_n(None, fields.len() + recursive));
                let body = self.match_rows(e.node, rows, &result, outer, s);
                s.binders.truncate(outer);
                let mut minor = body?;
                for _ in 0..recursive {
                    minor = c::TmTree::Lam {
                        domain: Box::new(result.clone()),
                        body: Box::new(minor),
                    };
                }
                for (_, ty) in fields.iter().rev() {
                    minor = c::TmTree::Lam {
                        domain: Box::new(ty.subst(&inst)),
                        body: Box::new(minor),
                    };
                }
                minors.push(minor);
                continue;
            }
            // The binder of each field, outermost first.
            let binders: Vec<Option<t::LocalId>> = match &arm.pat.kind {
                t::PatKind::Variant { fields: ps, .. } => {
                    ps.iter().map(|p| self.field_binder(p)).collect::<R<_>>()?
                }
                t::PatKind::Struct { fields: ps, .. } => fields
                    .iter()
                    .map(|(f, _)| match ps.iter().find(|(g, _)| g == f) {
                        Some((_, p)) => self.field_binder(p),
                        None => Ok(None),
                    })
                    .collect::<R<_>>()?,
                _ => vec![None; fields.len()],
            };
            if binders.len() != fields.len() {
                return unsupported(arm.pat.node, "this pattern in logic");
            }
            let recursive = fields.iter().filter(|(_, ty)| *ty == whole_decl).count();
            let nf = fields.len();
            if fields
                .iter()
                .any(|(_, ty)| *ty != whole_decl && names_const(ty, path))
            {
                return unsupported(e.node, "a recursive field under another type in logic");
            }
            // The body, under the fields, the induction hypotheses and,
            // for a generalized motive, the binders it takes, which stand
            // for those parameters and proofs in the arm.
            let mut all = binders.clone();
            all.extend(std::iter::repeat_n(None, recursive));
            // The type of each hypothesis, and of each generalized binder:
            // the motive at the field, and at the constructor.
            let at = |by: usize, v: c::TmTree| match super::holes::shift(&motive, by as u32) {
                c::TmTree::Lam { body, .. } => super::holes::instantiate(&body, &v),
                _ => unreachable!("a motive is a function"),
            };
            let mut ih_tys = vec![];
            let mut taken = vec![];
            // what the arm proves, under the binders it takes
            let mut general_goal = None;
            if let Some((_, g)) = &general {
                let mut r = 0;
                for (j, (_, ty)) in fields.iter().enumerate() {
                    if *ty == whole_decl {
                        ih_tys.push(at(
                            nf + r,
                            c::TmTree::Bound {
                                i: (nf - 1 - j + r) as u32,
                            },
                        ));
                        r += 1;
                    }
                }
                let value = t_::apps(
                    t_::c(&format!("{path}.{ctor}"), &[]),
                    args.iter()
                        .cloned()
                        .chain((0..nf).map(|j| c::TmTree::Bound {
                            i: (recursive + nf - 1 - j) as u32,
                        })),
                );
                let mut ty = at(nf + recursive, value);
                let locals = &s.this.as_ref().expect("in a logic fn").locals;
                for &j in g {
                    let c::TmTree::Pi { domain, body } = ty else {
                        unreachable!("the motive takes each generalized binder");
                    };
                    taken.push((locals[j], *domain));
                    ty = *body;
                }
                general_goal = Some(ty);
            } else if proves {
                let mut r = 0;
                for (j, (_, ty)) in fields.iter().enumerate() {
                    if *ty == whole_decl {
                        ih_tys.push(at(
                            nf + r,
                            c::TmTree::Bound {
                                i: (nf - 1 - j + r) as u32,
                            },
                        ));
                        r += 1;
                    }
                }
            } else {
                ih_tys = vec![result.clone(); recursive];
            }
            all.extend(taken.iter().map(|(x, _)| Some(*x)));
            let base = s.binders.len();
            s.binders.extend(all.iter().copied());
            let ihs = s.ih.len();
            if let Some(p) = on_param {
                let mut r = 0;
                for (j, (_, ty)) in fields.iter().enumerate() {
                    if *ty != whole_decl {
                        continue;
                    }
                    if let Some(field) = binders[j] {
                        s.ih.push((field, base + nf + r, p, general.is_some()));
                    }
                    r += 1;
                }
            }
            // The constructor at the fields, under `extra` more binders.
            let n = all.len() as u32;
            let ctor_at = |extra: u32| {
                t_::apps(
                    t_::c(&format!("{path}.{ctor}"), &[]),
                    args.iter()
                        .cloned()
                        .chain((0..fields.len() as u32).map(|j| c::TmTree::Bound {
                            i: n - 1 - j + extra,
                        })),
                )
            };
            // what a proving arm proves: the motive at its constructor
            let arm_goal = match general_goal {
                Some(g) => proves.then_some(g),
                None => proves.then(|| at(n as usize, ctor_at(0))),
            };
            let arm_body = |s: &mut Scope| match &arm.pat.kind {
                t::PatKind::Bind {
                    local, sub: None, ..
                } => {
                    // `x => body`: `x` is the constructor at the fields.
                    let value = ctor_at(0);
                    let ty = whole.clone();
                    s.under(Some(*local), |s| {
                        s.goal = arm_goal.as_ref().map(|g| super::holes::shift(g, 1));
                        self.term(&arm.body, s)
                    })
                    .map(|body| c::TmTree::LetE {
                        ty: Box::new(ty),
                        value: Box::new(value),
                        body: Box::new(body),
                    })
                }
                _ => match arm.name {
                    // `h: p =>` on a variable of the logic: in the arm the
                    // variable is the constructor, so `h` is reflexivity
                    // (`ops.match.named`)
                    Some(h) if refined.is_some() => {
                        let value = ctor_at(0);
                        let ty = t_::eq(whole.clone(), value.clone(), value.clone());
                        let refl = t_::apps(t_::c("Eq.refl", &[1]), [whole.clone(), value]);
                        s.under(Some(h), |s| {
                            s.goal = arm_goal.as_ref().map(|g| super::holes::shift(g, 1));
                            self.term(&arm.body, s)
                        })
                        .map(|body| c::TmTree::LetE {
                            ty: Box::new(ty),
                            value: Box::new(refl),
                            body: Box::new(body),
                        })
                    }
                    Some(_) => unsupported(
                        arm.pat.node,
                        "a named arm in logic on something other than a variable",
                    ),
                    None => {
                        s.goal = arm_goal.clone();
                        self.term(&arm.body, s)
                    }
                },
            };
            // `logic.match.refine`: a match on a logical variable checks
            // each arm with the variable replaced by the arm's constructor,
            // so a fact the arm states about it is stated at the
            // constructor.
            if let Some(x) = refined {
                s.refined.push((x, s.binders.len(), ctor_at(0)));
            }
            let body = arm_body(s);
            if refined.is_some() {
                s.refined.pop();
            }
            s.binders.truncate(s.binders.len() - all.len());
            s.ih.truncate(ihs);
            let mut minor = body?;
            for (_, domain) in taken.into_iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Box::new(domain),
                    body: Box::new(minor),
                };
            }
            for ty in ih_tys.into_iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Box::new(ty),
                    body: Box::new(minor),
                };
            }
            for (_, ty) in fields.iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Box::new(ty.subst(&inst)),
                    body: Box::new(minor),
                };
            }
            minors.push(minor);
        }
        let x = self.term(scrutinee, s)?;
        // A generalized motive is applied to the parameters and proofs
        // where the match stands.
        let mut rest = vec![];
        if let Some((_, g)) = &general {
            let locals = s.this.as_ref().expect("in a logic fn").locals.clone();
            for &j in g {
                match s.local_at(locals[j]) {
                    Some(v) => rest.push(v),
                    None => return unsupported(e.node, "a parameter out of scope"),
                }
            }
        }
        // a proof's motive is into `Prop`
        let level = if proves { 0 } else { 1 };
        Ok(t_::apps(
            t_::c(&format!("{path}.rec"), &[level]),
            args.into_iter()
                .chain([motive])
                .chain(minors)
                .chain([x])
                .chain(rest),
        ))
    }

    /// `matches!(e, p if g)` in logic (`logic.matches`): the proposition
    /// that `e`'s model has the shape `p` and `g` holds, `p`'s bindings
    /// naming its parts. `e` is bound once; each constructor pattern is its
    /// type's recursor into `Prop`, whose other cases are `False`.
    fn matches_prop(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        // A stored snapshot already contains the tag. It cannot authorize
        // a payload read or be converted to a runtime value.
        if guard.is_none()
            && let t::Ty::Snap(inner) = self.d.ty(scrutinee.ty)
            && pat.ty == scrutinee.ty
            && let t::PatKind::Variant {
                variant, fields, ..
            } = &pat.kind
            && fields.iter().all(|p| matches!(p.kind, t::PatKind::Wild))
            && let shape @ c::ShapeTree::Enum { .. } =
                self.snapshot_shape(scrutinee.node, *inner, &mut vec![])?
        {
            return Ok(variant_selected(shape, self.term(scrutinee, s)?, variant));
        }
        // A tag-only test on a runtime union place can use its snapshot
        // directly. This is the same proposition that Select requires.
        // Keep nested, guarded and purely logical patterns on the model.
        if guard.is_none()
            && let t::PatKind::Variant {
                variant, fields, ..
            } = &pat.kind
            && fields.iter().all(|p| matches!(p.kind, t::PatKind::Wild))
            && let t::Ty::Adt { path, .. } = self.d.ty(pat.ty)
            && self
                .env
                .adts
                .1
                .iter()
                .any(|a| a.union && a.name == self.path(*path))
            && !self.rooted_in_binder(scrutinee, s)
            && let Ok(shape @ c::ShapeTree::Enum { .. }) =
                self.snapshot_shape(scrutinee.node, pat.ty, &mut vec![])
        {
            let value = match &scrutinee.kind {
                t::ExprKind::Final(x) => {
                    self.final_value(scrutinee, *x, s)?;
                    Ok(c::TmTree::Var {
                        x: k::final_name(&s.names[x.0 as usize]),
                    })
                }
                t::ExprKind::Model(inner) => self.snapshot(inner, s),
                _ => return self.matches_model(e, scrutinee, pat, guard, s),
            };
            if let Ok(value) = value {
                return Ok(variant_selected(shape, value, variant));
            }
        }
        self.matches_model(e, scrutinee, pat, guard, s)
    }

    fn matches_model(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let ty = self.model_type(scrutinee.node, scrutinee.ty)?;
        let value = self.term(scrutinee, s)?;
        let prop = self.logical_type(e.node, e.ty)?;
        let level = s.binders.len();
        let body = s.under(None, |s| {
            self.shape_prop(level, pat, &prop, s, &mut |s: &mut Scope<'_>| match guard {
                Some(g) => self.term(g, s),
                None => Ok(t_::c("True", &[])),
            })
        })?;
        Ok(c::TmTree::LetE {
            ty: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        })
    }

    /// The motive of a `match` on parameter `p` of the fn being defined
    /// that takes the binders `g` (`This::generalized`): at a value `x` of
    /// the matched type, the fn's type from those binders on, with `p` as
    /// `x` (`logic.fn.total.nested`).
    fn general_motive(
        &self,
        node: t::NodeId,
        whole: &c::TmTree,
        p: usize,
        g: &[usize],
        s: &Scope,
    ) -> R<c::TmTree> {
        let this = s.this.as_ref().expect("in a logic fn");
        let p = this.logical + p;
        // Each binder of the fn under `x` and the first `m` of `g`.
        let vals = |m: usize| -> R<Vec<c::TmTree>> {
            let mut out = vec![];
            for (j, x) in this.locals.iter().enumerate() {
                let v = if j == p {
                    c::TmTree::Bound { i: m as u32 }
                } else if let Some(at) = g.iter().position(|&i| i == j) {
                    if at < m {
                        c::TmTree::Bound {
                            i: (m - 1 - at) as u32,
                        }
                    } else {
                        // not yet bound: no type before it mentions it
                        c::TmTree::Bound { i: 0 }
                    }
                } else {
                    match s.local_at(*x) {
                        Some(v) => super::holes::shift(&v, 1 + m as u32),
                        None => return unsupported(node, "a parameter out of scope"),
                    }
                };
                out.push(v);
            }
            Ok(out)
        };
        let mut body = rebase(&this.ret, this.locals.len(), &vals(g.len())?);
        for (m, &j) in g.iter().enumerate().rev() {
            body = pi(rebase(&this.domains[j], j, &vals(m)?), body);
        }
        Ok(c::TmTree::Lam {
            domain: Box::new(whole.clone()),
            body: Box::new(body),
        })
    }

    /// The proposition that the binder at `level` has the shape `p`, and
    /// then `rest`, under `p`'s bindings.
    fn shape_prop(
        &self,
        level: usize,
        p: &t::Pat,
        prop: &c::TmTree,
        s: &mut Scope,
        rest: &mut dyn FnMut(&mut Scope) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        let at = |s: &Scope, level: usize| c::TmTree::Bound {
            i: (s.binders.len() - 1 - level) as u32,
        };
        let and = |a: c::TmTree, b: c::TmTree| t_::apps(t_::c("And", &[]), [a, b]);
        match &p.kind {
            t::PatKind::Wild => rest(s),
            t::PatKind::Deref(inner) => self.shape_prop(level, inner, prop, s, rest),
            t::PatKind::Bind { local, sub, .. } => {
                let ty = self.model_type(p.node, p.ty)?;
                let value = at(s, level);
                let body = s.under(Some(*local), |s| match sub {
                    None => rest(s),
                    Some(sub) => self.shape_prop(level, sub, prop, s, rest),
                })?;
                Ok(c::TmTree::LetE {
                    ty: Box::new(ty),
                    value: Box::new(value),
                    body: Box::new(body),
                })
            }
            t::PatKind::Lit(l) => {
                let ty = match self.model_sort(p.node, p.ty)? {
                    Sort::Other(_) => return unsupported(p.node, "this literal pattern in logic"),
                    sort => sort_type(sort),
                };
                let eq = t_::eq(ty, at(s, level), self.lit_at(p.node, p.ty, l)?);
                Ok(and(eq, rest(s)?))
            }
            t::PatKind::Range { lo, hi, inclusive } => {
                let sort = self.model_sort(p.node, p.ty)?;
                let order = |strict: bool, a: c::TmTree, b: c::TmTree| -> R<c::TmTree> {
                    Ok(match (sort, strict) {
                        (Sort::Nat, true) => t_::nat_lt(a, b),
                        (Sort::Nat, false) => t_::nat_le(a, b),
                        (Sort::Int, true) => t_::nat_op("Int.lt", a, b),
                        (Sort::Int, false) => t_::nat_op("Int.le", a, b),
                        _ => return unsupported(p.node, "a range of this type in logic"),
                    })
                };
                let mut bounds = vec![];
                if let Some(lo) = lo {
                    bounds.push(order(false, self.lit_at(p.node, p.ty, lo)?, at(s, level))?);
                }
                if let Some(hi) = hi {
                    bounds.push(order(
                        !inclusive,
                        at(s, level),
                        self.lit_at(p.node, p.ty, hi)?,
                    )?);
                }
                let mut whole = rest(s)?;
                for b in bounds.into_iter().rev() {
                    whole = and(b, whole);
                }
                Ok(whole)
            }
            t::PatKind::Or(alts) => {
                let mut props = alts
                    .iter()
                    .map(|a| self.shape_prop(level, a, prop, s, rest))
                    .collect::<R<Vec<_>>>()?;
                let mut whole = props.pop().unwrap_or_else(|| t_::c("False", &[]));
                while let Some(q) = props.pop() {
                    whole = t_::apps(t_::c("Or", &[]), [q, whole]);
                }
                Ok(whole)
            }
            t::PatKind::Variant { .. } | t::PatKind::Struct { .. } => {
                let (path, adt, args) = self.adt_at(p.node, p.ty)?;
                let inst: Vec<(String, c::TmTree)> =
                    adt.params.iter().cloned().zip(args.clone()).collect();
                let whole_decl = t_::apps(
                    t_::c(path, &[]),
                    adt.params.iter().map(|q| c::TmTree::Var { x: q.clone() }),
                );
                let whole = t_::apps(t_::c(path, &[]), args.clone());
                let mut minors = vec![];
                for (ctor, fields) in &adt.ctors {
                    // the field patterns, in declaration order, or none
                    // when this constructor is not the pattern's
                    let parts: Option<Vec<Option<&t::Pat>>> = match &p.kind {
                        t::PatKind::Variant {
                            variant,
                            fields: ps,
                        } if variant == ctor => {
                            if ps.len() != fields.len() {
                                return unsupported(p.node, "this pattern in logic");
                            }
                            Some(ps.iter().map(Some).collect())
                        }
                        t::PatKind::Struct { fields: ps, .. } => Some(
                            fields
                                .iter()
                                .map(|(f, _)| ps.iter().find(|(g, _)| g == f).map(|(_, q)| q))
                                .collect(),
                        ),
                        _ => None,
                    };
                    let recursive = fields.iter().filter(|(_, ty)| *ty == whole_decl).count();
                    let base = s.binders.len();
                    s.binders
                        .extend(std::iter::repeat_n(None, fields.len() + recursive));
                    let body = match &parts {
                        None => Ok(t_::c("False", &[])),
                        Some(parts) => self.fields_prop(base, parts, prop, s, rest),
                    };
                    s.binders.truncate(base);
                    let mut minor = body?;
                    for _ in 0..recursive {
                        minor = c::TmTree::Lam {
                            domain: Box::new(prop.clone()),
                            body: Box::new(minor),
                        };
                    }
                    for (_, ty) in fields.iter().rev() {
                        minor = c::TmTree::Lam {
                            domain: Box::new(ty.subst(&inst)),
                            body: Box::new(minor),
                        };
                    }
                    minors.push(minor);
                }
                let motive = c::TmTree::Lam {
                    domain: Box::new(whole),
                    body: Box::new(prop.clone()),
                };
                let x = at(s, level);
                Ok(t_::apps(
                    t_::c(&format!("{path}.rec"), &[1]),
                    args.into_iter().chain([motive]).chain(minors).chain([x]),
                ))
            }
            t::PatKind::Tuple(_) | t::PatKind::Slice { .. } => {
                unsupported(p.node, "this pattern in `matches!` in logic")
            }
        }
    }

    /// The fields from `base` on have the shapes `parts` (`None` is `_`),
    /// then `rest`.
    fn fields_prop(
        &self,
        base: usize,
        parts: &[Option<&t::Pat>],
        prop: &c::TmTree,
        s: &mut Scope,
        rest: &mut dyn FnMut(&mut Scope) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        match parts.split_first() {
            None => rest(s),
            Some((None, more)) => self.fields_prop(base + 1, more, prop, s, rest),
            Some((Some(q), more)) => self.shape_prop(base, q, prop, s, &mut |s: &mut Scope<'_>| {
                self.fields_prop(base + 1, more, prop, s, rest)
            }),
        }
    }

    /// The arms `rows` that remain, each with a pattern per column (a
    /// binder position; `None` is `_`), as a value of type `result`,
    /// whose free binders are those below `base`: the first arm whose
    /// columns are all bindings or `_` gives it, else the first column
    /// that arm tests is matched by its type's recursor, each case with
    /// the arms that cover it and that column's fields as new columns.
    fn match_rows(
        &self,
        node: t::NodeId,
        rows: Vec<Row<'_>>,
        result: &c::TmTree,
        base: usize,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(first) = rows.first() else {
            return unsupported(node, "a `match` in logic that misses a case");
        };
        let depth = s.binders.len();
        let shifted = |extra: usize| super::holes::shift(result, (extra - base) as u32);
        let Some(&(pos, Some(p))) = first
            .cols
            .iter()
            .find(|(_, q)| q.is_some_and(tests_a_shape))
        else {
            // every column a binding or `_`: the arm's body, each binding
            // naming its column
            let saved = s.binders.clone();
            for (pos, q) in &first.cols {
                match q.map(|q| &q.kind) {
                    None | Some(t::PatKind::Wild) => {}
                    Some(t::PatKind::Bind {
                        local, sub: None, ..
                    }) => s.binders[*pos] = Some(*local),
                    Some(_) => return unsupported(node, "this pattern in logic"),
                }
            }
            s.goal = None;
            let body = self.term(&first.arm.body, s);
            s.binders = saved;
            return body;
        };
        let (path, adt, args) = self.adt_at(p.node, p.ty)?;
        let inst: Vec<(String, c::TmTree)> = adt.params.iter().cloned().zip(args.clone()).collect();
        let whole_decl = t_::apps(
            t_::c(path, &[]),
            adt.params.iter().map(|q| c::TmTree::Var { x: q.clone() }),
        );
        let whole = t_::apps(t_::c(path, &[]), args.clone());
        let motive = c::TmTree::Lam {
            domain: Box::new(whole),
            body: Box::new(shifted(depth + 1)),
        };
        let mut minors = vec![];
        for (ctor, fields) in &adt.ctors {
            let nf = fields.len();
            let mut cases = vec![];
            for row in &rows {
                let Some(at) = row.cols.iter().position(|(q, _)| *q == pos) else {
                    return unsupported(node, "this pattern in logic");
                };
                let q = row.cols[at].1;
                let parts: Vec<Option<&t::Pat>> = match q.map(|q| &q.kind) {
                    None | Some(t::PatKind::Wild) | Some(t::PatKind::Bind { sub: None, .. }) => {
                        vec![None; nf]
                    }
                    Some(t::PatKind::Variant {
                        variant,
                        fields: ps,
                    }) if variant == ctor => ps.iter().map(Some).collect(),
                    Some(t::PatKind::Variant { .. }) => continue,
                    Some(t::PatKind::Struct { fields: ps, .. }) => fields
                        .iter()
                        .map(|(f, _)| ps.iter().find(|(g, _)| g == f).map(|(_, q)| q))
                        .collect(),
                    Some(_) => return unsupported(node, "this pattern in logic"),
                };
                if parts.len() != nf {
                    return unsupported(node, "this pattern in logic");
                }
                // a binding of the column keeps naming it
                let mut cols = row.cols.clone();
                if q.is_some_and(tests_a_shape) {
                    cols.remove(at);
                }
                cols.extend(parts.into_iter().enumerate().map(|(j, q)| (depth + j, q)));
                cases.push(Row { cols, arm: row.arm });
            }
            let recursive = fields.iter().filter(|(_, ty)| *ty == whole_decl).count();
            s.binders.extend(std::iter::repeat_n(None, nf + recursive));
            let body = self.match_rows(node, cases, result, base, s);
            s.binders.truncate(depth);
            let mut minor = body?;
            for r in (0..recursive).rev() {
                minor = c::TmTree::Lam {
                    domain: Box::new(shifted(depth + nf + r)),
                    body: Box::new(minor),
                };
            }
            for (_, ty) in fields.iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Box::new(ty.subst(&inst)),
                    body: Box::new(minor),
                };
            }
            minors.push(minor);
        }
        Ok(t_::apps(
            t_::c(&format!("{path}.rec"), &[1]),
            args.into_iter()
                .chain([motive])
                .chain(minors)
                .chain([c::TmTree::Bound {
                    i: (depth - 1 - pos) as u32,
                }]),
        ))
    }

    /// The binder a field's pattern gives: a binding, or none for `_`.
    fn field_binder(&self, p: &t::Pat) -> R<Option<t::LocalId>> {
        match &p.kind {
            t::PatKind::Wild => Ok(None),
            t::PatKind::Bind {
                local, sub: None, ..
            } => Ok(Some(*local)),
            _ => unsupported(p.node, "a nested pattern in logic"),
        }
    }

    /// A field of a logical struct: its recursor, whose one minor premise
    /// returns that field.
    fn project(&self, e: &t::Expr, base: &t::Expr, field: &str, s: &mut Scope) -> R<c::TmTree> {
        let (path, adt, args) = self.adt_at(base.node, base.ty)?;
        let [(_, fields)] = &adt.ctors[..] else {
            return unsupported(e.node, "a field of a logical enum");
        };
        let Some(at) = fields.iter().position(|(f, _)| f == field) else {
            return unsupported(e.node, "this field in logic");
        };
        let b = self.term(base, s)?;
        Ok(project_field(path, &adt.params, fields, &[], &args, at, b))
    }

    /// The function the callee `callee`, a logical member of a trait,
    /// names (`core.check.trait`), as a function of the member's
    /// arguments.
    pub(super) fn member_fn(
        &self,
        node: t::NodeId,
        callee: &t::Callee,
        interface: Option<&str>,
    ) -> R<c::TmTree> {
        let path = self.d.path_of(callee.item);
        let Some(m) = self.env.members.get(path) else {
            return unsupported(node, "a logical member this stage did not lower");
        };
        let Some(iface) = self.env.interfaces.get(&m.r#trait) else {
            return unsupported(node, "a logical member of a trait this stage did not lower");
        };
        Ok(self.member_at(node, m, iface, callee, interface)?.0)
    }

    /// The model of the value `at`, of `ty` (`logic.model`).
    pub(super) fn model_at(&self, node: t::NodeId, ty: t::TyId, at: c::TmTree) -> R<c::TmTree> {
        self.model_of(node, ty, at)
    }

    /// The function a call of the logical member `m` names
    /// (`core.check.trait`): at a known implementation, the logic fn that
    /// implements it; through a bound `a: I`, that member of the bound's
    /// witness, the variable Core gives it, at `a`, the trait's arguments
    /// and the bound's associated types.
    fn member_at(
        &self,
        node: t::NodeId,
        m: &super::Member,
        iface: &super::Interface,
        callee: &t::Callee,
        interface: Option<&str>,
    ) -> R<(c::TmTree, Option<c::TmTree>)> {
        if callee.types.len() != m.trait_arity {
            return unsupported(node, "a logical member with type parameters of its own");
        }
        let Some(at) = iface.members.iter().position(|(n, _)| *n == m.name) else {
            return unsupported(node, "this logical member");
        };
        match callee.impls.first() {
            Some(t::ImplRef::Impl {
                path, args, impls, ..
            }) => {
                let f = self
                    .env
                    .impl_members
                    .get(self.d.path_of(*path))
                    .and_then(|ms| ms.get(&m.name));
                let Some(f) = f else {
                    return unsupported(node, "an implementation without this logical member");
                };
                if args.is_empty() {
                    return Ok((t_::c(f, &[]), self.env.logic_types.get(f).cloned()));
                }
                // a generic implementation's member at the implementation's
                // type arguments and what meets its bounds
                // (`core.check.trait`)
                let callee = t::Callee {
                    record_binds: vec![],
                    item: *path,
                    types: args.clone(),
                    logical: vec![],
                    impls: impls.clone(),
                };
                let at = self.generic_args(node, f, &callee, interface)?;
                Ok((t_::apps(t_::c(f, &[]), at), None))
            }
            Some(t::ImplRef::Bound(by, ty)) => {
                let (args, dict) = self.bound_witness(node, by, *ty, interface)?;
                let laws: Vec<bool> = iface
                    .members
                    .iter()
                    .map(|(n, _)| iface.laws.contains(n))
                    .collect();
                let field = |j| {
                    project_field(
                        &iface.name,
                        &iface.params,
                        &iface.members,
                        &laws,
                        &args,
                        j,
                        dict.clone(),
                    )
                };
                // its type: the interface's at the arguments, the members
                // before it projected from the same witness
                let mut inst: Vec<(String, c::TmTree)> = iface
                    .params
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                for (j, (n, _)) in iface.members[..at].iter().enumerate() {
                    inst.push((field_var(n), field(j)));
                }
                let ty = super::holes::subst_under(&iface.members[at].1, &inst);
                Ok((field(at), Some(ty)))
            }
            _ => unsupported(node, "a logical member met by a built-in implementation"),
        }
    }

    /// The model type of a type argument, as a term (`core.check.trait`):
    /// a logical type's own, a run-time type's model, or a type
    /// parameter's variable.
    pub(super) fn image(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Param(n) => Ok(c::TmTree::Var {
                x: self.model_var(n),
            }),
            _ => self
                .model_type(node, ty)
                .or_else(|_| unsupported(node, "a logical member at a type without a model")),
        }
    }

    /// The type parameters in scope, each with a bound's trait and the
    /// models of that bound's arguments; in a trait's declaration, `Self`
    /// with the trait.
    fn scope_bounds(&self, node: t::NodeId) -> R<Vec<(String, String, Vec<c::TmTree>)>> {
        let params: &[t::TyParam] = match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => &f.type_params,
            t::DeclKind::Impl(i) => &i.type_params,
            t::DeclKind::Perm(p) => &p.type_params,
            t::DeclKind::Trait(tr) => {
                let args = tr
                    .type_params
                    .iter()
                    .map(|q| c::TmTree::Var {
                        x: self.model_var(&q.name),
                    })
                    .collect();
                return Ok(vec![(
                    "Self".to_string(),
                    self.d.path_of(self.d.path).to_string(),
                    args,
                )]);
            }
            _ => &[],
        };
        let mut out = vec![];
        for q in params {
            for b in &q.bounds {
                let tr = self.d.path_of(b.r#trait);
                if tr == super::MODEL {
                    continue;
                }
                let args = b
                    .args
                    .iter()
                    .map(|a| self.image(node, *a))
                    .collect::<R<Vec<_>>>()?;
                out.push((q.name.clone(), tr.to_string(), args));
            }
        }
        Ok(out)
    }

    /// The `where` bound (`gen.trait.where`) of a bound `a: I` in scope
    /// that is `at: tr<args>` at `a` and the bound's arguments: `a`, `I`,
    /// the `where`'s index and the values of `I`'s interface's parameters
    /// there.
    fn where_source(
        &self,
        node: t::NodeId,
        at: t::TyId,
        tr: &str,
        args: &[t::TyId],
    ) -> R<Option<WhereSource>> {
        let scope = self.scope_bounds(node)?;
        if !scope.iter().any(|(_, i, _)| {
            self.env
                .interfaces
                .get(i)
                .is_some_and(|f| f.wheres.iter().any(|w| w.r#trait == tr))
        }) {
            return Ok(None);
        }
        let want_at = self.image(node, at)?;
        let want = args
            .iter()
            .map(|a| self.image(node, *a))
            .collect::<R<Vec<_>>>()?;
        for (a, i, bargs) in scope {
            let Some(iface) = self.env.interfaces.get(&i) else {
                continue;
            };
            let vals: Vec<c::TmTree> = std::iter::once(c::TmTree::Var {
                x: self.model_var(&a),
            })
            .chain(bargs)
            .chain(
                iface
                    .assocs
                    .iter()
                    .map(|n| self.assoc_term(node, &a, &i, n))
                    .collect::<R<Vec<_>>>()?,
            )
            .collect();
            let inst: Vec<(String, c::TmTree)> = iface
                .params
                .iter()
                .cloned()
                .zip(vals.iter().cloned())
                .collect();
            let at = |u: &c::TmTree| super::holes::subst_under(u, &inst);
            for (k, w) in iface.wheres.iter().enumerate() {
                if w.r#trait == tr
                    && at(&w.at) == want_at
                    && w.args.len() == want.len()
                    && w.args.iter().zip(&want).all(|(u, v)| at(u) == *v)
                {
                    return Ok(Some((a, i, k, vals)));
                }
            }
        }
        Ok(None)
    }

    /// Whether a bound `a: tr` in scope is on `ty` or its model.
    fn direct_bound(&self, node: t::NodeId, ty: t::TyId, tr: &str) -> R<bool> {
        let Some(a) = self.bound_param(ty) else {
            return Ok(false);
        };
        Ok(self
            .scope_bounds(node)?
            .iter()
            .any(|(b, i, _)| b == a && i == tr))
    }

    /// The witness meeting the bound `ty: by` in scope, with the values of
    /// its trait's interface's parameters (the receiver's model, the
    /// trait's arguments' and its associated types'): a bound `a: I`'s
    /// variable, or, for a `where` bound of `I` (`gen.trait.where`), that
    /// field of it, which in `I`'s own interface is the field's variable.
    pub(super) fn bound_witness(
        &self,
        node: t::NodeId,
        by: &t::TraitRef,
        ty: t::TyId,
        interface: Option<&str>,
    ) -> R<(Vec<c::TmTree>, c::TmTree)> {
        let tr = self.d.path_of(by.r#trait);
        let Some(iface) = self.env.interfaces.get(tr) else {
            return unsupported(node, "a bound whose trait has no interface");
        };
        if !self.direct_bound(node, ty, tr)?
            && let Some((a, i, k, vals)) = self.where_source(node, ty, tr, &by.args)?
        {
            let owner = &self.env.interfaces[&i];
            let w = &owner.wheres[k];
            let inst: Vec<(String, c::TmTree)> = owner
                .params
                .iter()
                .cloned()
                .zip(vals.iter().cloned())
                .collect();
            let sub = |u: &c::TmTree| super::holes::subst_under(u, &inst);
            let args = std::iter::once(sub(&w.at))
                .chain(w.args.iter().map(sub))
                .chain(w.assocs.iter().map(|n| c::TmTree::Var {
                    x: self.assoc_var(&a, &i, &super::where_assoc(k, n)),
                }))
                .collect();
            let field = super::where_field(k);
            if interface == Some(i.as_str()) && a == "Self" {
                return Ok((
                    args,
                    c::TmTree::Var {
                        x: field_var(&field),
                    },
                ));
            }
            let Some(at) = owner.members.iter().position(|(n, _)| *n == field) else {
                return unsupported(node, "a `where` bound whose trait has no interface");
            };
            let laws: Vec<bool> = owner
                .members
                .iter()
                .map(|(n, _)| owner.laws.contains(n))
                .collect();
            let dict = project_field(
                &owner.name,
                &owner.params,
                &owner.members,
                &laws,
                &vals,
                at,
                c::TmTree::Var {
                    x: k::dict_name(&a, &self.core_name(&i)),
                },
            );
            return Ok((args, dict));
        }
        let Some(a) = self.bound_param(ty) else {
            return unsupported(node, "a bound on something other than a type parameter");
        };
        let mut args = vec![c::TmTree::Var {
            x: self.model_var(a),
        }];
        for u in &by.args {
            args.push(self.image(node, *u)?);
        }
        for n in &iface.assocs {
            // `Self::I::N` in the interface is `a::I::N` here.
            args.push(self.assoc_term(node, a, tr, n)?);
        }
        Ok((
            args,
            c::TmTree::Var {
                x: k::dict_name(a, &self.core_name(tr)),
            },
        ))
    }

    /// `<a as tr<..>>::N` for a type parameter `a`: the image of `U` when a
    /// bound `a: tr<.., N = U>` in scope fixes it (`core.ty.assoc`), else
    /// the variable Core gives the bound `a: tr` for it.
    fn assoc_term(&self, node: t::NodeId, a: &str, tr: &str, n: &str) -> R<c::TmTree> {
        let params: &[t::TyParam] = match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => &f.type_params,
            t::DeclKind::Impl(i) => &i.type_params,
            _ => &[],
        };
        let fixed = params
            .iter()
            .filter(|q| q.name == a)
            .flat_map(|q| &q.bounds)
            .filter(|b| self.d.path_of(b.r#trait) == tr)
            .flat_map(|b| &b.bindings)
            .find(|(m, _)| m == n);
        match fixed {
            Some((_, u)) => self.image(node, *u),
            None => Ok(c::TmTree::Var {
                x: self.assoc_var(a, tr, n),
            }),
        }
    }

    /// `<X as tr<..>>::N` where `X` is not a type parameter: through the
    /// `where` bound of a bound in scope that meets it, that bound's hidden
    /// associated type (`gen.trait.where`), else through a bound on the
    /// parameter whose model `X` is.
    fn bound_assoc(&self, node: t::NodeId, tr: &str, args: &[t::TyId], n: &str) -> R<c::TmTree> {
        let Some((&at, rest)) = args.split_first() else {
            return unsupported(node, "an associated type of a concrete type in logic");
        };
        if !self.direct_bound(node, at, tr)?
            && let Some((a, i, k, _)) = self.where_source(node, at, tr, rest)?
        {
            return Ok(c::TmTree::Var {
                x: self.assoc_var(&a, &i, &super::where_assoc(k, n)),
            });
        }
        match self.bound_param(at) {
            Some(a) => self.assoc_term(node, a, tr, n),
            None => unsupported(node, "an associated type of a concrete type in logic"),
        }
    }

    /// A logical member's type: a function from its parameters' types to
    /// its result's, over `Self`, the trait's parameters and associated
    /// types as variables. A law's types may name the trait's members
    /// declared before it, each as the variable [`field_var`] of its name,
    /// so the interface's fields depend on the ones before them.
    pub(super) fn member_type(&self, f: &t::FnDecl, r#trait: &str) -> R<c::TmTree> {
        let node = self.d.node;
        if !f.gives.is_empty() {
            return unsupported(node, "a logical member with `gives`");
        }
        let names = super::local_names(f);
        Ok(self.logic_fn_parts(f, &names, false, Some(r#trait))?.ty)
    }

    /// An implementation's witness (`core.check.trait`): its trait's
    /// interface built at its receiver, arguments and associated types from
    /// the logic fns that implement each member.
    pub(super) fn witness(
        &self,
        node: t::NodeId,
        iface: &super::Interface,
        i: &t::ImplDecl,
        tr: &t::TraitRef,
    ) -> R<(c::TmTree, Vec<c::TmTree>)> {
        // A generic implementation's witness is open over its parameters'
        // models, associated types and bounds' witnesses, which selecting
        // it at types instantiates (`core.check.trait`).
        let own = self.env.logic_generics.get(self.d.path_of(self.d.path));
        let mut args = vec![self.image(node, i.self_ty)?];
        for a in &tr.args {
            args.push(self.image(node, *a)?);
        }
        // What meets each `where` bound of the trait here
        // (`gen.trait.where`): its witness and associated types.
        let mut meets = vec![];
        for (k, w) in iface.wheres.iter().enumerate() {
            let Some(r) = i.where_impls.get(k) else {
                return unsupported(
                    node,
                    "an implementation not known to meet its trait's bounds",
                );
            };
            meets.push(self.where_meet(node, r, w)?);
        }
        let mut assocs = vec![];
        for n in &iface.assocs {
            if let Some((_, u)) = i.assoc_tys.iter().find(|(m, _)| m == n) {
                assocs.push(self.image(node, *u)?);
                continue;
            }
            let hidden = meets.iter().enumerate().find_map(|(k, (_, ts))| {
                let w = &iface.wheres[k];
                w.assocs
                    .iter()
                    .position(|m| super::where_assoc(k, m) == *n)
                    .map(|j| ts[j].clone())
            });
            match hidden {
                Some(u) => assocs.push(u),
                None => return unsupported(node, "an implementation without an associated type"),
            }
        }
        args.extend(assocs.iter().cloned());
        let mut fields = vec![];
        for (m, _) in &iface.members {
            if let Some(k) = (0..iface.wheres.len()).find(|k| super::where_field(*k) == *m) {
                match &meets[k].0 {
                    Some(w) => fields.push(w.clone()),
                    None => return unsupported(node, "a `where` bound met without a witness"),
                }
                continue;
            }
            let Some((_, f)) = i.members.iter().find(|(n, _)| n == m) else {
                return unsupported(node, "an implementation without a logical member");
            };
            let f = self.d.path_of(*f);
            let vars = match own {
                Some(_) => self.own_generic_vars(f),
                None => vec![],
            };
            fields.push(t_::apps(
                t_::c(f, &[]),
                vars.into_iter().map(|x| c::TmTree::Var { x }),
            ));
        }
        let w = t_::apps(
            t_::c(&format!("{}.mk", iface.name), &[]),
            args.into_iter().chain(fields),
        );
        Ok((w, assocs))
    }

    /// The variables a generic declaration's binders are, in its own
    /// scope as Core gives them (`generic_binders`, `Kernel.scopeContext`):
    /// each type parameter's model, then for each bound whose trait has
    /// logical members the associated types it does not fix and its
    /// witness.
    fn own_generic_vars(&self, path: &str) -> Vec<String> {
        let mut out = vec![];
        let Some(generics) = self.env.logic_generics.get(path) else {
            return out;
        };
        for (a, _) in generics {
            out.push(k::model_name(a));
        }
        for (a, bounds) in generics {
            for (tr, fixed) in bounds {
                let Some(iface) = self.env.interfaces.get(tr) else {
                    continue;
                };
                for n in iface.assocs.iter().filter(|n| !fixed.contains(n)) {
                    out.push(k::model_name(&k::assoc_name(a, tr, n)));
                }
                out.push(k::dict_name(a, &self.core_name(tr)));
            }
        }
        out
    }

    /// The witness of the generic implementation `path` selected at the
    /// type arguments `args`, its bounds met by `impls`, and its
    /// associated types there (`core.check.trait`): its open witness
    /// with its parameters' variables replaced as a call of a generic
    /// logic fn passes them.
    pub(super) fn witness_selected(
        &self,
        node: t::NodeId,
        path: &str,
        args: &[t::TyId],
        impls: &[t::ImplRef],
        interface: Option<&str>,
    ) -> R<(c::TmTree, Vec<c::TmTree>)> {
        let Some((w, assocs)) = self.env.witnesses.get(path) else {
            return unsupported(node, "an implementation whose logical members do not lower");
        };
        if args.is_empty() {
            return Ok((w.clone(), assocs.clone()));
        }
        let callee = t::Callee {
            record_binds: vec![],
            item: self.d.path,
            types: args.to_vec(),
            logical: vec![],
            impls: impls.to_vec(),
        };
        let vals = self.generic_args(node, path, &callee, interface)?;
        let vars = self.own_generic_vars(path);
        if vars.len() != vals.len() {
            return unsupported(node, "a generic implementation at these arguments");
        }
        let inst: Vec<(String, c::TmTree)> = vars.into_iter().zip(vals).collect();
        let sub = |u: &c::TmTree| super::holes::subst_under(u, &inst);
        Ok((sub(w), assocs.iter().map(sub).collect()))
    }

    /// What meets a trait's `where` bound `w` at an implementation
    /// (`gen.trait.where`): a known implementation's witness, or a bound's,
    /// with the bound trait's associated types there.
    fn where_meet(
        &self,
        node: t::NodeId,
        r: &t::ImplRef,
        w: &super::Where,
    ) -> R<(Option<c::TmTree>, Vec<c::TmTree>)> {
        match r {
            t::ImplRef::Impl {
                path, args, impls, ..
            } => {
                let path = self.d.path_of(*path);
                match self.env.witnesses.get(path) {
                    Some(_) => {
                        let (wit, assocs) = self.witness_selected(node, path, args, impls, None)?;
                        Ok((Some(wit), assocs))
                    }
                    None if !w.field && w.assocs.is_empty() => Ok((None, vec![])),
                    None => {
                        unsupported(node, "an implementation whose logical members do not lower")
                    }
                }
            }
            t::ImplRef::Bound(by, ty) if w.field => {
                let (mut args, dict) = self.bound_witness(node, by, *ty, None)?;
                Ok((Some(dict), args.split_off(1 + by.args.len())))
            }
            _ => unsupported(
                node,
                "a `where` bound met by a generic or built-in implementation",
            ),
        }
    }

    /// An inductive type of the kernel with the parameters `params`, each in
    /// `Type`, and the constructors `ctors` (`core.decl.inductive`).
    pub(super) fn inductive_from(
        &self,
        name: &str,
        params: &[String],
        ctors: Vec<super::LogicalCtor>,
    ) -> R<proverb_core::proof_kernel::Inductive> {
        use proverb_core::proof_kernel::{Ctor, Inductive, Term};
        let node = self.d.node;
        let sort1 = || Term::Sort { level: 1 };
        let over_params = |mut t: Term| {
            for _ in params {
                t = Term::Pi {
                    domain: Box::new(sort1()),
                    body: Box::new(t),
                };
            }
            t
        };
        let whole = t_::apps(
            t_::c(name, &[]),
            params.iter().map(|p| c::TmTree::Var { x: p.clone() }),
        );
        let ctors = ctors
            .into_iter()
            .map(|(c, fields)| {
                // A field's type may name earlier fields ([`field_var`]).
                let ty = fields
                    .iter()
                    .rev()
                    .fold(whole.clone(), |body, (n, f)| c::TmTree::Pi {
                        domain: Box::new(f.clone()),
                        body: Box::new(
                            super::search::abstract_var(&body, &field_var(n), 0).unwrap_or(body),
                        ),
                    });
                let ty = t_::lower_under(params, &ty).or_else(|_| {
                    unsupported(node, "a logical type the kernel does not represent")
                })?;
                Ok(Ctor {
                    name: format!("{name}.{c}"),
                    r#type: over_params(ty),
                })
            })
            .collect::<R<Vec<_>>>()?;
        Ok(Inductive {
            name: name.to_string(),
            params: params.len() as u32,
            r#type: over_params(sort1()),
            ctors,
        })
    }
}

/// A `where` bound met in scope (`gen.trait.where`): the type parameter
/// `a`, the trait `I` of its bound, the `where`'s index in `I` and the
/// values of `I`'s interface's parameters at `a`.
type WhereSource = (String, String, usize, Vec<c::TmTree>);

/// The variable by which a field's type names an earlier field `f` of
/// its constructor (a law naming a member before it).
pub(super) fn field_var(f: &str) -> String {
    format!("$field::{f}")
}

/// The field `at` of `b`, a value of the logical structure `path` at
/// `args`, by its recursor, whose one minor premise returns that field.
/// A field whose type names earlier fields has them projected from the
/// same value. `proofs` marks the fields whose values are proofs, which
/// the recursor eliminates into `Prop` (none when it is empty).
fn project_field(
    path: &str,
    params: &[String],
    fields: &[(String, c::TmTree)],
    proofs: &[bool],
    args: &[c::TmTree],
    at: usize,
    b: c::TmTree,
) -> c::TmTree {
    use super::holes::{shift, subst_under};
    let inst: Vec<(String, c::TmTree)> = params.iter().cloned().zip(args.iter().cloned()).collect();
    let mut minor = c::TmTree::Bound {
        i: (fields.len() - 1 - at) as u32,
    };
    for (name, ty) in fields.iter().rev() {
        let body = super::search::abstract_var(&minor, &field_var(name), 0).unwrap_or(minor);
        minor = c::TmTree::Lam {
            domain: Box::new(subst_under(ty, &inst)),
            body: Box::new(body),
        };
    }
    let whole = t_::apps(t_::c(path, &[]), args.iter().cloned());
    // The field's type at the motive's value: the earlier fields it names
    // projected from that value.
    let under: Vec<c::TmTree> = args.iter().map(|a| shift(a, 1)).collect();
    let mut at_d: Vec<(String, c::TmTree)> =
        params.iter().cloned().zip(under.iter().cloned()).collect();
    let ty = &fields[at].1;
    for (i, (name, _)) in fields[..at].iter().enumerate() {
        let x = field_var(name);
        if ty.any_var(&|y| y == x) {
            let p = project_field(
                path,
                params,
                fields,
                proofs,
                &under,
                i,
                c::TmTree::Bound { i: 0 },
            );
            at_d.push((x, p));
        }
    }
    let motive = c::TmTree::Lam {
        domain: Box::new(whole),
        body: Box::new(subst_under(ty, &at_d)),
    };
    let level = if proofs.get(at).copied().unwrap_or(false) {
        0
    } else {
        1
    };
    t_::apps(
        t_::c(&format!("{path}.rec"), &[level]),
        args.iter().cloned().chain([motive, minor, b]),
    )
}

impl Types<'_> {
    /// The Core type of a logical local, a `needs` or `gives` entry or a
    /// generic parameter, and whether it is a permission: a proposition's
    /// proof has the proposition as its type; a root permission is the
    /// root Core declares (`perm.root`).
    /// `ty` is a permission type the core knows: a declared or root one
    /// (`entry_type` reads any other as a logical value).
    pub(super) fn perm_ty(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { path, .. }
            if self.env.perms.contains(self.d.path_of(*path))
                || root_perm(self.d.path_of(*path)).is_some())
    }

    /// A type whose kind is not yet known: a type parameter, or an
    /// associated type of one, which a call or an implementation may make a
    /// permission type or any other (`core.entry.held`).
    pub(super) fn held_ty(&self, ty: t::TyId) -> bool {
        match self.d.ty(ty) {
            t::Ty::Param(_) => true,
            t::Ty::Assoc { r#trait, .. } => {
                self.d.path_of(*r#trait) != super::MODEL && self.concrete_model(ty).is_none()
            }
            _ => false,
        }
    }

    pub(super) fn entry_type(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        s: &mut Scope,
    ) -> R<(Entry, bool)> {
        match self.d.ty(ty) {
            t::Ty::Proof(p) => Ok((Entry::Ty(self.term(self.d.term(*p), s)?), false)),
            // `Deed<C>(asset, stake)`: Core's deed, indexed by the
            // charter's model and its `Charter` witness, then the asset
            // and the stake (`perm.deed`)
            t::Ty::Adt {
                path,
                args,
                indices,
            } if self
                .env
                .bound
                .get(self.d.path_of(*path))
                .map(String::as_str)
                == Some("Deed") =>
            {
                let [carrier] = args[..] else {
                    return unsupported(node, "a deed without its charter");
                };
                let mut tms = vec![
                    self.model_type(node, carrier)?,
                    self.charter_witness(node, carrier)?,
                ];
                for i in indices {
                    tms.push(self.term(self.d.term(*i), s)?);
                }
                Ok((
                    Entry::Perm {
                        name: "Deed".into(),
                        indices: tms,
                    },
                    true,
                ))
            }
            t::Ty::Adt {
                path,
                args,
                indices,
            } if self.env.perms.contains(self.d.path_of(*path))
                || root_perm(self.d.path_of(*path)).is_some() =>
            {
                match root_perm(self.d.path_of(*path)) {
                    Some(r) if args.is_empty() && indices.is_empty() => Ok((Entry::Root(r), true)),
                    Some(_) => unsupported(node, "a permission in a contract"),
                    None if args.is_empty()
                        || self.record_ty(ty)
                        || self.env.sealed_indices.contains_key(self.d.path_of(*path)) =>
                    {
                        let mut terms = Vec::new();
                        let mut written = indices.iter();
                        let record = self.d.path_of(*path);
                        if let Some((carriers, count)) = self
                            .env
                            .record_indices
                            .get(record)
                            .or_else(|| self.env.sealed_indices.get(record))
                        {
                            let count = *count;
                            let short = record.strip_prefix("std::mem::").is_some_and(|name| {
                                proverb_types::items::short_cell_indices(name, count, indices.len())
                            });
                            if carriers.len() != args.len() || (count != indices.len() && !short) {
                                return unsupported(
                                    node,
                                    "a permission record without its declared indices",
                                );
                            }
                            for (&arg, &carrier) in args.iter().zip(carriers) {
                                if carrier {
                                    terms.push(self.model_type(node, arg)?);
                                    terms.push(self.charter_witness(node, arg)?);
                                } else {
                                    terms.push(self.permission_identity(node, arg)?);
                                    terms.push(self.snapshot_type(node, arg)?);
                                }
                            }
                            // `p.addr` in the short form supplies both observations
                            // of exactly one pointer snapshot. The address cannot
                            // be inverted to guess a cell, even at positive stride.
                            if short {
                                let addr = self.d.term(*written.next().unwrap());
                                let t::ExprKind::Field { base, field } = &addr.kind else {
                                    return self.missing_cell(addr.node);
                                };
                                let t::Ty::Ptr(target) = self.d.ty(base.ty) else {
                                    return self.missing_cell(addr.node);
                                };
                                if field != "addr" {
                                    return self.missing_cell(addr.node);
                                }
                                let ty = self.snapshot_type(addr.node, *target)?;
                                let ptr = self.snapshot(base, s)?;
                                terms.push(t_::apps(
                                    t_::c("Ptr.cell", &[]),
                                    [ty.clone(), ptr.clone()],
                                ));
                                terms.push(t_::apps(t_::c("Ptr.addr", &[]), [ty, ptr]));
                            }
                        }
                        for i in written {
                            terms.push(self.term(self.d.term(*i), s)?);
                        }
                        Ok((
                            Entry::Perm {
                                name: self.path(*path),
                                indices: terms,
                            },
                            true,
                        ))
                    }
                    None => unsupported(node, "a permission with type arguments in a contract"),
                }
            }
            // the unit permission holds nothing: an entry of the unit type,
            // which a caller passes as its value (`perm.tuple`)
            t::Ty::Tuple(parts) if parts.is_empty() => Ok((Entry::Ty(t_::unit_ty()), false)),
            // an entry over a type not yet known: opaque, passed as a
            // permission is (`core.entry.held`)
            _ if self.held_ty(ty) => Ok((Entry::Held(self.logical_type(node, ty)?), true)),
            _ => Ok((Entry::Ty(self.logical_type(node, ty)?), false)),
        }
    }

    fn missing_cell<U>(&self, node: t::NodeId) -> R<U> {
        Err(super::Unsupported {
            node,
            construct: "a memory permission without a cell identity",
            diagnostic: Some(super::SourceError {
                file: self.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: "an address alone does not identify the cell",
                help: "Use `p.addr` from the pointer to the cell, or pass both the logical cell identity and address.".into(),
            }),
            internal: false,
        })
    }

    /// The witness of `Charter` for a deed's charter: a type parameter's
    /// bound in scope. A concrete charter's witness is its
    /// implementation's, which only a call names.
    fn charter_witness(&self, node: t::NodeId, carrier: t::TyId) -> R<c::TmTree> {
        let Some(charter) = self
            .env
            .bound
            .iter()
            .find(|(_, core)| core.as_str() == "Charter")
            .map(|(path, _)| path)
        else {
            return unsupported(node, "a deed with no `Charter` trait bound to Core's");
        };
        match self.d.ty(carrier) {
            t::Ty::Param(a) if self.direct_bound(node, carrier, charter)? => Ok(c::TmTree::Var {
                x: k::dict_name(a, "Charter"),
            }),
            t::Ty::Param(_) => unsupported(node, "a deed whose charter is not a type parameter"),
            // a known carrier: its implementation's witness
            _ => {
                let at = self.image(node, carrier)?;
                match self.witness_at(charter, &at) {
                    Some(w) => Ok(w),
                    None => unsupported(node, "a deed whose charter has no known implementation"),
                }
            }
        }
    }

    /// The witness of the implementation of the trait at `tr` whose
    /// receiver's model is `at`: its witness is the trait's interface built
    /// at that receiver first.
    fn witness_at(&self, tr: &str, at: &c::TmTree) -> Option<c::TmTree> {
        let iface = self.env.interfaces.get(tr)?;
        let mk = format!("{}.mk", iface.name);
        fn receiver<'w>(w: &'w c::TmTree, mk: &str) -> Option<&'w c::TmTree> {
            let mut args = vec![];
            let mut f = w;
            while let c::TmTree::App { f: g, a } = f {
                args.push(&**a);
                f = g;
            }
            match f {
                c::TmTree::Const { name, .. } if name == mk => args.last().copied(),
                _ => None,
            }
        }
        let mut found = self
            .env
            .witnesses
            .values()
            .filter(|(w, _)| receiver(w, &mk) == Some(at));
        let w = found.next()?;
        // one implementation per receiver (`gen.coherence`)
        found.next().is_none().then(|| w.0.clone())
    }

    /// The root permission type `ty` is, if it is one (`perm.root`).
    pub(super) fn root_of(&self, ty: t::TyId) -> Option<c::RootPerm> {
        match self.d.ty(ty) {
            t::Ty::Adt {
                path,
                args,
                indices,
            } if args.is_empty() && indices.is_empty() => root_perm(self.d.path_of(*path)),
            _ => None,
        }
    }

    /// The Core term of a typed term or proposition.
    pub(super) fn term(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        use t::ExprKind as K;
        let goal = s.goal.take();
        match &e.kind {
            K::Lit(l) => self.lit(e, l),
            K::ConstLen(n) => Ok(len_tm(n)),
            K::Local(x) => {
                if let Some(v) = s.local_at(*x) {
                    return Ok(v);
                }
                if s.logical.contains(x) {
                    return Ok(c::TmTree::Var {
                        x: s.names[x.0 as usize].clone(),
                    });
                }
                // a run-time local of a logical type (a `Nat` a call
                // returned) holds its own snapshot and model
                if self.logical_value(e.ty) {
                    return self.snapshot(e, s);
                }
                unsupported(e.node, "a run-time value in logic outside `Model`")
            }
            K::Model(inner) => self.model(inner, s),
            K::PartialFull(p) => {
                let snapshot = self.snapshot(p, s)?;
                match self.d.ty(p.ty) {
                    t::Ty::Assoc {
                        r#trait,
                        name,
                        args,
                        ..
                    } if self.d.path_of(*r#trait) == k::PARTIBLE
                        && name == "Partial"
                        && let [a] = args.as_slice()
                        && let t::Ty::Param(a) = self.d.ty(*a) =>
                    {
                        let companion = k::assoc_name(a, k::PARTIBLE, name);
                        Ok(t_::app(
                            c::TmTree::Var {
                                x: format!("{companion}::full"),
                            },
                            snapshot,
                        ))
                    }
                    t::Ty::Adt { path, .. } if self.d.path_of(*path) == k::SLOT => {
                        let shape = self.snapshot_shape(p.node, p.ty, &mut vec![])?;
                        Ok(variant_selected(shape, snapshot, "Full"))
                    }
                    _ => unsupported(e.node, "fullness without a Partible companion"),
                }
            }
            K::Snap(inner) => self.snap(e, inner, s),
            K::LogicOp { op, args } => self.logic_op(e, *op, args, s),
            K::Quant {
                quantifier: t::Quantifier::Forall,
                binders,
                body,
            } => self.forall(binders, body, s),
            K::Quant { .. } => unsupported(e.node, "an existential proposition"),
            K::Call {
                callee,
                args,
                needs,
            } => {
                // `unreachable(p)` proves what is due where it stands
                s.goal = goal;
                self.logic_call(e, callee, args, needs, s)
            }
            K::If {
                cond,
                then,
                els,
                name: None,
            } => {
                s.goal = goal;
                self.logic_if(e, cond, then, els.as_deref(), s)
            }
            K::If { .. } => unsupported(e.node, "a named `if` in logical code"),
            K::Block(b) => match &b.tail {
                Some(tail) => self.logic_stmts(&b.stmts, tail, goal.as_ref(), s),
                None => self.logic_block(b, s),
            },
            // a closure that proves the `forall` or implication due here
            // (`logic.prop.forall`)
            K::Lambda { params, body } if matches!(self.d.ty(e.ty), t::Ty::Proof(_)) => {
                let goal = match (goal, self.d.ty(e.ty)) {
                    (Some(goal), _) => goal,
                    (None, t::Ty::Proof(prop)) if !matches!(self.d.term(*prop).kind, K::Hole) => {
                        self.term(self.d.term(*prop), s)?
                    }
                    _ => {
                        return unsupported(
                            e.node,
                            "a proof by closure whose proposition is not known here",
                        );
                    }
                };
                self.proof_lambda(e.node, params, body, goal, s)
            }
            K::Lambda { params, body } => self.lambda(params, body, s),
            K::Apply { fun, args } => {
                let mut f = self.term(fun, s)?;
                for a in args {
                    f = t_::app(f, self.term(a, s)?);
                }
                Ok(f)
            }
            K::Unfold { call } => self.unfold(call, s),
            // an opaque proposition at its arguments (`logic.prop.opaque`)
            K::PropApp { prop, args } => {
                let mut f = t_::c(self.d.path_of(*prop), &[]);
                for a in args {
                    f = t_::app(f, self.term(a, s)?);
                }
                Ok(f)
            }
            K::Final(x) => self.final_value(e, *x, s),
            K::Struct { fields, base: None } => {
                let (_, adt, _) = self.adt_at(e.node, e.ty)?;
                let [(ctor, decl)] = &adt.ctors[..] else {
                    return unsupported(e.node, "this logical form");
                };
                let mut values = vec![];
                for (f, _) in decl {
                    let Some((_, v)) = fields.iter().find(|(g, _)| g == f) else {
                        return unsupported(e.node, "a logical struct missing a field");
                    };
                    values.push(self.term(v, s)?);
                }
                self.construct(e, ctor, values)
            }
            // a tuple in logic is a value of its model, the positional
            // record `()` of its components (`Kernel::model_of_ty`)
            K::Tuple(es) if !es.is_empty() => {
                let c::TmTree::ShapeTy { s: shape } = self.logical_type(e.node, e.ty)? else {
                    return unsupported(e.node, "this logical form");
                };
                // a component that reads a run-time place is that place's
                // model, as the tuple's type is its components' models
                let values = es
                    .iter()
                    .map(|v| match &v.kind {
                        K::Use { .. }
                            if !self.logical_value(v.ty)
                                && !matches!(self.d.ty(v.ty), t::Ty::Param(_))
                                && !self.rooted_in_binder(v, s) =>
                        {
                            self.model(v, s)
                        }
                        _ => self.term(v, s),
                    })
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TmTree::Record { s: shape, values })
            }
            K::Variant { variant, fields } => {
                let values = fields
                    .iter()
                    .map(|v| self.term(v, s))
                    .collect::<R<Vec<_>>>()?;
                // A constructor expected at Snap<E> describes the
                // stored variant and exact payload. Its fields are
                // snapshots already, even for a non-Copy payload.
                if let t::Ty::Snap(inner) = self.d.ty(e.ty) {
                    let shape = self.snapshot_shape(e.node, *inner, &mut vec![])?;
                    if let c::ShapeTree::Enum { variants, .. } = &shape
                        && variants.iter().any(|(name, payload)| name == variant && matches!(
                            payload, c::ShapeTree::Record { fields, .. } if fields.len() == values.len()
                        ))
                    {
                        return Ok(c::TmTree::Variant { s: shape, v: variant.clone(), values });
                    }
                    return unsupported(e.node, "a variant that does not match its snapshot type");
                }
                self.construct(e, variant, values)
            }
            K::Match { scrutinee, arms } => self.logic_match(e, scrutinee, arms, goal, s),
            K::Matches {
                scrutinee,
                pat,
                guard,
            } => self.matches_prop(e, scrutinee, pat, guard.as_deref(), s),
            K::Field { base, field }
                if field == "addr" && matches!(self.d.ty(base.ty), t::Ty::Ptr(_)) =>
            {
                self.snapshot(e, s)
            }
            // a field of a snapshot is that field's snapshot: the shape's
            // field (`types.logical.snapshot`)
            K::Field { base, field } if self.record_ty(base.ty) => {
                self.record_field(e, base, field, s)
            }
            K::Field { base, field }
                if matches!(self.d.ty(base.ty), t::Ty::Snap(_)) || self.perm_ty(base.ty) =>
            {
                Ok(c::TmTree::Field {
                    t: Box::new(self.term(base, s)?),
                    f: field.clone(),
                })
            }
            // a component of a tuple in logic: that field of its model,
            // the positional record of its components' models
            // (`Kernel::model_of_ty`)
            K::Field { base, field } if matches!(self.d.ty(base.ty), t::Ty::Tuple(ts) if !ts.is_empty()) => {
                Ok(c::TmTree::Field {
                    t: Box::new(self.term(base, s)?),
                    f: field.clone(),
                })
            }
            K::Field { base, field }
                if matches!(self.sort(base.node, base.ty), Ok(Sort::Other(_))) =>
            {
                self.project(e, base, field, s)
            }
            // A runtime product stores the field's evidence in its
            // snapshot. This read requires the owner to be whole.
            K::Field { .. } if matches!(self.d.ty(e.ty), t::Ty::Proof(_)) => self.snapshot(e, s),
            // A value of a type parameter is read as its model; a logic
            // fn's own parameter is its binder.
            K::Use { place, .. } if matches!(self.d.ty(e.ty), t::Ty::Param(_)) => {
                if logical_place(place, s) {
                    self.term(place, s)
                } else {
                    let at = self.snapshot(place, s)?;
                    self.model_of(e.node, e.ty, at)
                }
            }
            // A read of a model is that model: logic moves nothing.
            K::Use { place, .. } if matches!(place.kind, K::Model(_)) => self.term(place, s),
            // A read of a logical local is the local; of a component of
            // one, that component.
            K::Use { place, .. } if logical_place(place, s) => self.term(place, s),
            // A read of a run-time place of a logical type (a `Nat`
            // parameter) is its content, which is its own snapshot and
            // model (`types.logical.snapshot`): logic moves nothing.
            K::Use { place, .. } if self.logical_value(e.ty) => self.snapshot(place, s),
            // A proof left to the search: `prove!(p)`, or `_` where a proof
            // of the expression's proposition is due (`elab.hole`).
            K::Prove(p) => {
                let goal = self.term(p, s)?;
                self.hole(e.node, goal, "", s)
            }
            // In a run-time body, `_` whose proposition the typer left
            // open is a hole at the type wanted where it stands, which the
            // checker's fill pass knows (`elab.hole`).
            K::Hole
                if s.holes.is_none()
                    && s.binders.is_empty()
                    && matches!(self.d.ty(e.ty), t::Ty::Proof(p)
                        if matches!(self.d.term(*p).kind, K::Hole)) =>
            {
                let Some(id) = s.next_id else {
                    return unsupported(e.node, "a proof left to find here");
                };
                s.next_id = Some(id + 1);
                Ok(c::TmTree::Hole { id })
            }
            K::Hole => {
                let (Entry::Ty(goal), false) = self.entry_type(e.node, e.ty, s)? else {
                    return unsupported(e.node, "a permission left to find in logic");
                };
                self.hole(e.node, goal, "", s)
            }
            K::ApplyProof { proof, args } => Ok(self.apply_proof(e, proof, args, s)?.0),
            // `p.len()`: the number of elements of an array or a slice, a
            // `Nat`, as Core states a slice's `len` (`core.check.len`)
            K::Len { base } => {
                // the typer reads the place as its model; its length is the
                // run-time value's
                let place = match &base.kind {
                    K::Model(inner) => &**inner,
                    _ => &**base,
                };
                match self.d.ty(place.ty) {
                    t::Ty::Array { len, .. } => Ok(len_tm(len)),
                    t::Ty::Slice(elem) => {
                        let elem = *elem;
                        let at = self.snapshot(place, s)?;
                        let e_ty = self.snapshot_type(e.node, elem)?;
                        Ok(t_::list_len(
                            e_ty.clone(),
                            t_::slice_list(self.env.pointer_width, e_ty, at),
                        ))
                    }
                    _ => unsupported(e.node, "the length of text in logic"),
                }
            }
            // A field of a logical local or binder read in logic is that
            // field: logic moves nothing.
            K::Use { place, .. } if self.rooted_in_binder(place, s) => self.term(place, s),
            _ => unsupported(e.node, "this logical form"),
        }
    }

    /// `h(a..)`: the proof `h` of a universal statement applied to terms
    /// (`logic.forall`), with its proposition, `h`'s at the arguments. A
    /// `Nat` argument where the statement quantifies over `Int` is that
    /// `Int`.
    fn apply_proof(
        &self,
        e: &t::Expr,
        proof: &t::Expr,
        args: &[t::Expr],
        s: &mut Scope,
    ) -> R<(c::TmTree, c::TmTree)> {
        let mut value = self.term(proof, s)?;
        let mut ty = self.proof_type(proof, &value, s)?;
        for a in args {
            let c::TmTree::Pi { domain, body } = ty else {
                return unsupported(e.node, "a proof applied to more arguments than it takes");
            };
            // `_` for a premise: a hole for the premise at the arguments
            // before it, which the statement's own domain states
            // (`logic.prop.forall`, `logic.hole`)
            let mut t = match &a.kind {
                t::ExprKind::Hole => self.hole(a.node, (*domain).clone(), "", s)?,
                _ => self.term(a, s)?,
            };
            if *domain == t_::c("Int", &[]) && self.sort(a.node, a.ty)? == Sort::Nat {
                t = t_::int_of_nat(t);
            }
            ty = super::holes::instantiate(&body, &t);
            value = t_::app(value, t);
        }
        Ok((value, ty))
    }

    /// The proposition of the proof `e`, whose term is `value`: its type's
    /// when the typer states it, else read from the lemma or proof it
    /// applies.
    fn proof_type(&self, e: &t::Expr, value: &c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        let t::Ty::Proof(p) = self.d.ty(e.ty) else {
            return unsupported(e.node, "a proof of this type");
        };
        let at_impl = matches!(&e.kind, t::ExprKind::Call { callee, .. }
            if self.member_at_impl(self.d.path_of(callee.item), value));
        if !at_impl && !matches!(self.d.term(*p).kind, t::ExprKind::Hole) {
            return self.term(self.d.term(*p), s);
        }
        match &e.kind {
            t::ExprKind::Call { callee, .. } => self
                .call_result(self.d.path_of(callee.item), value)
                .map_or_else(
                    || unsupported(e.node, "a lemma whose result is not known yet"),
                    Ok,
                ),
            t::ExprKind::ApplyProof { proof, args } => Ok(self.apply_proof(e, proof, args, s)?.1),
            _ => match self.entry_type(e.node, e.ty, s)? {
                (Entry::Ty(r#type), false) => Ok(r#type),
                _ => unsupported(e.node, "a permission in logic"),
            },
        }
    }

    /// The type of `value`, a call of the logic fn `path`: the fn's type
    /// instantiated at the call's arguments, generic ones and proofs
    /// included. A call of a trait's member at a known implementation
    /// names the implementation's fn, whose type (its own restated
    /// contract) is the one instantiated.
    pub(super) fn member_at_impl(&self, path: &str, value: &c::TmTree) -> bool {
        let mut head = value;
        while let c::TmTree::App { f, .. } = head {
            head = f;
        }
        self.env.members.contains_key(path)
            && matches!(head, c::TmTree::Const { name, .. }
                if name != path && self.env.logic_types.contains_key(name))
    }

    /// At a lemma call the type checker can leave the proposition open.
    /// Read it from the actual application, including a known trait
    /// implementation's restated contract (RFC 0041). Both permission
    /// steps and runtime bodies must bind this same proof.
    pub(super) fn lemma_statement(
        &self,
        e: &t::Expr,
        prop: t::TermId,
        value: &c::TmTree,
    ) -> R<Option<c::TmTree>> {
        if let t::ExprKind::Call { callee, .. } = &e.kind {
            let path = self.d.path_of(callee.item);
            if matches!(self.d.term(prop).kind, t::ExprKind::Hole)
                || self.member_at_impl(path, value)
            {
                return match self.call_result(path, value) {
                    Some(statement) => Ok(Some(statement)),
                    None => unsupported(e.node, "a call of this lemma"),
                };
            }
        }
        Ok(None)
    }

    pub(super) fn call_result(&self, path: &str, value: &c::TmTree) -> Option<c::TmTree> {
        let mut spine = vec![];
        let mut head = value;
        while let c::TmTree::App { f, a } = head {
            spine.push((**a).clone());
            head = f;
        }
        let path = match head {
            c::TmTree::Const { name, .. } if self.env.logic_types.contains_key(name) => name,
            _ => path,
        };
        let mut ty = self.env.logic_types.get(path)?.clone();
        for a in spine.iter().rev() {
            let c::TmTree::Pi { body, .. } = ty else {
                return None;
            };
            ty = super::holes::instantiate(&body, a);
        }
        Some(ty)
    }

    /// A proof of `goal` for the search to find where it stands, in a
    /// logic fn's body (`elab.hole`); `callee` names the fn whose `needs`
    /// it is, if any.
    fn hole(&self, node: t::NodeId, goal: c::TmTree, callee: &str, s: &mut Scope) -> R<c::TmTree> {
        let Some(holes) = &mut s.holes else {
            // In a run-time body, a proof is a hole the checker's fill
            // pass gives the search, with the term it stands in; one under
            // a binder of the logic is solved with the binders around it
            // as locals (`elab.hole`).
            let Some(id) = s.next_id else {
                return unsupported(node, "a proof left to find here");
            };
            s.next_id = Some(id + 1);
            return Ok(super::holes::written(goal, id));
        };
        let id = holes.len() as u32;
        holes.push(super::holes::Hole {
            id,
            node,
            callee: callee.to_string(),
        });
        Ok(super::holes::written(goal, id))
    }

    fn lit(&self, e: &t::Expr, l: &t::Lit) -> R<c::TmTree> {
        self.lit_at(e.node, e.ty, l)
    }

    fn lit_at(&self, node: t::NodeId, ty: t::TyId, l: &t::Lit) -> R<c::TmTree> {
        // a numeral of a bounded integer type: the value with the proof
        // that it is in range, by evaluating the numeral comparison
        // (`types.logical.snapshot.int`); the type checker checked the range
        if let (t::Lit::Int(digits), t::Ty::Snap(u)) = (l, self.d.ty(ty))
            && let t::Ty::Int(i) = self.d.ty(*u)
        {
            let (width, signed) = self.int(*i);
            let Ok(value) = digits.parse::<c::Integer>() else {
                return unsupported(node, "an integer literal beyond 128 bits");
            };
            return Ok(t_::int_const(value, width, signed));
        }
        let e = &t::Expr {
            node,
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Lit(l.clone()),
        };
        Ok(match (l, self.model_sort(e.node, e.ty)?) {
            (t::Lit::Int(n), Sort::Nat) if !n.starts_with('-') => c::TmTree::Nat { n: n.clone() },
            // A negative numeral is `Int.negSucc (|n| - 1)`.
            (t::Lit::Int(n), Sort::Int) => match n.strip_prefix('-') {
                None => t_::int_of_nat(c::TmTree::Nat { n: n.clone() }),
                Some(m) => match m.parse::<u128>() {
                    Ok(m) if m > 0 => t_::app(t_::c("Int.negSucc", &[]), t_::nat(m - 1)),
                    _ => return unsupported(e.node, "this literal in logic"),
                },
            },
            (t::Lit::Bool(b), Sort::Bool) => {
                t_::c(if *b { "Bool.true" } else { "Bool.false" }, &[])
            }
            (t::Lit::Bool(b), Sort::Prop) => t_::c(if *b { "True" } else { "False" }, &[]),
            _ => return unsupported(e.node, "this literal in logic"),
        })
    }

    /// The model of a run-time place.
    fn model(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        // a binder of the logic (a `matches!` pattern's) is a model already
        let mut place = e;
        while let t::ExprKind::Use { place: p, .. } = &place.kind {
            place = p;
        }
        if let t::ExprKind::Local(x) = &place.kind
            && let Some(v) = s.local_at(*x)
        {
            return Ok(v);
        }
        // Record state is already a logical value. In particular a
        // charter stake in the public snapshot is the stake itself.
        if let t::ExprKind::Field { base, .. } = &place.kind
            && self.record_ty(base.ty)
            && let t::Ty::Adt { path, .. } = self.d.ty(place.ty)
            && self.env.logical_adts.contains_key(self.d.path_of(*path))
        {
            return self.snapshot(place, s);
        }
        // a field of a model is the model's field: a logic fn's parameter
        // of a run-time struct type is that struct's model
        if let t::ExprKind::Field { base, field } = &place.kind
            && self.rooted_in_binder(base, s)
        {
            // a tuple's model is the positional record of its components'
            // models (`Kernel::model_of_ty`)
            if matches!(self.d.ty(base.ty), t::Ty::Tuple(ts) if !ts.is_empty()) {
                return Ok(c::TmTree::Field {
                    t: Box::new(self.model(base, s)?),
                    f: field.clone(),
                });
            }
            let (path, adt, args) = self.adt_at(base.node, base.ty)?;
            let [(_, fields)] = &adt.ctors[..] else {
                return unsupported(e.node, "a field of a logical enum");
            };
            let Some(at) = fields.iter().position(|(f, _)| f == field) else {
                return unsupported(e.node, "this field in logic");
            };
            let b = self.model(base, s)?;
            return Ok(project_field(path, &adt.params, fields, &[], &args, at, b));
        }
        let at = self.snapshot(e, s)?;
        self.model_of(e.node, e.ty, at)
    }

    pub(super) fn permission_identity(&self, node: t::NodeId, arg: t::TyId) -> R<c::TmTree> {
        let st = &mut c::new_store();
        let payload = self.ty(st, node, arg)?;
        let Some(id) = k::permission_identity(st, &payload) else {
            return unsupported(node, "a permission with an unrepresented payload type");
        };
        Ok(c::tree::tree(st, id))
    }

    /// The snapshot type of a run-time type (`types.logical.snapshot`), as
    /// Core images it (`Kernel::image`): a bounded integer, `Bool`, the
    /// unit, a type parameter's snapshot type, which Core names by the
    /// parameter itself.
    pub(super) fn snapshot_type(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                Ok(t_::int_ty(width, signed))
            }
            t::Ty::Float { width } if matches!(width, 32 | 64) => Ok(t_::float_ty(*width)),
            t::Ty::Bool => Ok(t_::bool_ty()),
            // a `char`'s is its scalar value (`core.syntax.types`)
            t::Ty::Char => Ok(t_::c("Nat", &[])),
            t::Ty::Tuple(ts) if ts.is_empty() => Ok(t_::unit_ty()),
            // A step already uses A for its logical model. A record
            // over A also needs the snapshot type, even for a payload
            // whose model is absent or forgets information.
            t::Ty::Param(a)
                if matches!(&self.d.kind, t::DeclKind::Fn(f) if f.attrs.erased)
                    || matches!(&self.d.kind, t::DeclKind::Impl(i) if self.record_ty(i.self_ty))
                    || matches!(&self.d.kind, t::DeclKind::LogicFn(f) if
                    self.env.logic_snapshots.get(self.d.path_of(self.d.path)).map(|s| &s.extra)
                    .is_some_and(|indices| indices.iter().any(|&i| f.type_params[i].name == *a))) =>
            {
                Ok(c::TmTree::Var {
                    x: format!("{a}::snapshot"),
                })
            }
            t::Ty::Param(a) => Ok(c::TmTree::Var { x: a.clone() }),
            t::Ty::Ptr(target) => Ok(t_::app(
                t_::c("Ptr", &[]),
                self.snapshot_type(node, *target)?,
            )),
            // RFC 0031: the list of the elements' snapshots, with the proof
            // of an array's length or that a slice's fits `usize`
            // (`Kernel.shapeOfTy`)
            t::Ty::Array { elem, len } => {
                Ok(t_::array_ty(self.snapshot_type(node, *elem)?, len_tm(len)))
            }
            t::Ty::Slice(elem) => Ok(t_::slice_ty(
                self.env.pointer_width,
                self.snapshot_type(node, *elem)?,
            )),
            // a struct, enum or tuple: the shape of its parts' snapshots
            // (`Kernel.shapeOfTy`)
            t::Ty::Adt { .. } | t::Ty::Tuple(_) => {
                Ok(shape_type(self.snapshot_shape(node, ty, &mut vec![])?))
            }
            _ => unsupported(node, "the snapshot type of this type"),
        }
    }

    /// The shape of the snapshot of a run-time type, as `Kernel.shapeOfTy`
    /// makes it: a struct's fields in declaration order, an enum's
    /// variants each with its payload's positional record, a tuple's
    /// components, each part's own shape; any other type a scalar of its
    /// snapshot type. `active`: the declarations being shaped, as a
    /// recursive one has no shape here.
    fn snapshot_shape(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        active: &mut Vec<String>,
    ) -> R<c::ShapeTree> {
        match self.d.ty(ty) {
            t::Ty::Tuple(ts) if !ts.is_empty() => {
                let parts = ts
                    .iter()
                    .map(|u| self.snapshot_shape(node, *u, active))
                    .collect::<R<Vec<_>>>()?;
                Ok(t_::positional("()", parts))
            }
            // A length occurs only as a substitution argument here.
            // Carry its Nat term to the fields that refer to it.
            t::Ty::ConstLen(n) => Ok(c::ShapeTree::Scalar {
                r#type: Box::new(len_tm(n)),
            }),
            t::Ty::Adt {
                path,
                args,
                indices,
            } => {
                let _ = indices;
                let shapes = args
                    .iter()
                    .map(|a| self.snapshot_shape(node, *a, active))
                    .collect::<R<Vec<_>>>()?;
                // each argument's model type, or its snapshot type where it
                // has none, for a field of a parameter's model type
                let models: Vec<Option<c::TmTree>> = args
                    .iter()
                    .map(|a| {
                        self.model_type(node, *a)
                            .or_else(|_| self.snapshot_type(node, *a))
                            .ok()
                    })
                    .collect();
                self.named_shape_at(node, &self.path(*path), &shapes, &models, active)
            }
            _ => Ok(c::ShapeTree::Scalar {
                r#type: Box::new(self.snapshot_type(node, ty)?),
            }),
        }
    }

    /// The shape of the run-time struct or enum `name` at the shapes of its
    /// type arguments.
    fn named_shape(
        &self,
        node: t::NodeId,
        name: &str,
        args: &[c::ShapeTree],
        active: &mut Vec<String>,
    ) -> R<c::ShapeTree> {
        self.named_shape_at(node, name, args, &[], active)
    }

    /// [`Self::named_shape`] with the type arguments' model types, which a
    /// logical field of a type parameter's model type (`ModelOf<a>`) has
    /// (`Kernel.shapeOfTy`). A field's type that mentions an index is not
    /// shaped here.
    fn named_shape_at(
        &self,
        node: t::NodeId,
        name: &str,
        args: &[c::ShapeTree],
        models: &[Option<c::TmTree>],
        active: &mut Vec<String>,
    ) -> R<c::ShapeTree> {
        if active.iter().any(|a| a == name) {
            return unsupported(node, "the snapshot type of a recursive type");
        }
        let (structs, enums) = &self.env.adts;
        active.push(name.to_string());
        let out = if let Some(d) = enums.iter().find(|d| d.name == name) {
            let sub: Vec<(&str, &c::ShapeTree)> = d
                .type_params
                .iter()
                .map(|q| q.name.as_str())
                .zip(args)
                .collect();
            let mut variants = vec![];
            for (v, us) in &d.variants {
                let parts = us
                    .iter()
                    .map(|u| self.core_shape(node, u, &sub, active))
                    .collect::<R<Vec<_>>>()?;
                variants.push((v.clone(), t_::positional(&format!("{name}::{v}"), parts)));
            }
            Ok(c::ShapeTree::Enum {
                name: name.to_string(),
                variants,
            })
        } else if let Some(d) = structs.iter().find(|d| d.name == name) {
            let sub: Vec<(&str, &c::ShapeTree)> = d
                .type_params
                .iter()
                .map(|q| q.name.as_str())
                .zip(args)
                .collect();
            // a logical field's type, each type parameter replaced by the
            // argument's snapshot type and its model variable by the
            // argument's model type
            let mut terms: Vec<(String, c::TmTree)> = sub
                .iter()
                .map(|(q, a)| (q.to_string(), shape_type((*a).clone())))
                .collect();
            terms.extend(
                d.type_params
                    .iter()
                    .zip(models)
                    .filter_map(|(q, m)| Some((k::model_name(&q.name), m.clone()?))),
            );
            let logical = self.env.logical_fields.get(name);
            let mut data = Vec::new();
            let fields = d
                .fields
                .iter()
                .map(|(f, u)| {
                    let written = logical.and_then(|fs| fs.iter().find(|(g, _)| g == f));
                    if let Some((_, ty)) = written {
                        let open = |x: &str| {
                            d.indices.iter().any(|i| i == x)
                                || d.type_params.iter().enumerate().any(|(j, q)| {
                                    k::model_name(&q.name) == x
                                        && models.get(j).is_none_or(Option::is_none)
                                })
                        };
                        if ty.any_var(&open) {
                            return unsupported(node, "the snapshot type of an indexed type");
                        }
                        let ty = ty.subst(&terms);
                        if matches!(
                            u,
                            c::Ty::Logical {
                                ty: c::LogicalTy::Perm { .. }
                            }
                        ) {
                            let c::TmTree::ShapeTy { s } = ty else {
                                return unsupported(
                                    node,
                                    "a permission field without a snapshot shape",
                                );
                            };
                            if s.any_var(&|x| d.fields.iter().any(|(f, _)| x == f)) {
                                if s.any_var(&|x| {
                                    d.fields.iter().any(|(f, _)| x == f)
                                        && !data.iter().any(|(f, _)| x == f)
                                }) {
                                    return unsupported(
                                        node,
                                        "a permission depending on an unavailable field",
                                    );
                                }
                                return Ok((f.clone(), c::tree::family_shape(&data, s)));
                            }
                            data.push((f.clone(), s.clone()));
                            return Ok((f.clone(), s));
                        }
                        if let Some(s) = c::tree::proof_shape(&data, &ty) {
                            return Ok((f.clone(), s));
                        }
                        let s = c::ShapeTree::Scalar {
                            r#type: Box::new(ty),
                        };
                        data.push((f.clone(), s.clone()));
                        return Ok((f.clone(), s));
                    }
                    if !d.indices.is_empty()
                        && matches!(u, c::Ty::Named { indices, .. } if !indices.is_empty())
                    {
                        return unsupported(node, "the snapshot type of an indexed type");
                    }
                    let shape = self.core_shape(node, u, &sub, active)?;
                    if logical.is_some() {
                        data.push((f.clone(), shape.clone()));
                    }
                    Ok((f.clone(), shape))
                })
                .collect::<R<Vec<_>>>()?;
            Ok(c::ShapeTree::Record {
                name: name.to_string(),
                fields,
            })
        } else {
            unsupported(node, "the snapshot type of this type")
        };
        active.pop();
        out
    }

    /// The same bounded tag proposition as a source-level matches!
    /// on the current field. Its proof is checked before unpacking the
    /// enclosing record, while the dependent facts are still available.
    pub(super) fn empty_elements(
        &self,
        node: t::NodeId,
        mut ty: &c::Ty,
        mut value: c::TmTree,
    ) -> R<c::TmTree> {
        let mut dimensions = vec![];
        while let c::Ty::Array { elem, len } = ty {
            let n = match len {
                c::Len::Lit { n } => t_::nat((*n).into()),
                c::Len::Param { name } => t_::var(name),
            };
            let shape = self.core_shape(node, elem, &[], &mut vec![])?;
            dimensions.push((shape_type(shape), n));
            ty = elem;
        }
        let leaf = self.core_shape(node, ty, &[], &mut vec![])?;
        for ((elem, n), i) in dimensions.iter().zip((0..dimensions.len() as u32).rev()) {
            value = super::arrays::element(
                elem.clone(),
                value,
                t_::bound(2 * i + 1),
                n.clone(),
                t_::bound(2 * i),
            );
        }
        let mut goal = variant_selected(leaf, value, "Empty");
        for (_, n) in dimensions.into_iter().rev() {
            goal = t_::pi(t_::c("Nat", &[]), t_::pi(t_::nat_lt(t_::bound(0), n), goal));
        }
        Ok(goal)
    }

    /// The shape of a field's Core type, its declaration's type parameters
    /// standing for the shapes in `sub`.
    fn core_shape(
        &self,
        node: t::NodeId,
        u: &c::Ty,
        sub: &[(&str, &c::ShapeTree)],
        active: &mut Vec<String>,
    ) -> R<c::ShapeTree> {
        let scalar = |t: c::TmTree| {
            Ok(c::ShapeTree::Scalar {
                r#type: Box::new(t),
            })
        };
        let length = |len: &c::Len| match len {
            c::Len::Lit { n } => t_::nat((*n).into()),
            c::Len::Param { name } => sub
                .iter()
                .find(|(p, _)| p == name)
                .map(|(_, a)| shape_type((*a).clone()))
                .unwrap_or_else(|| c::TmTree::Var { x: name.clone() }),
        };
        match u {
            c::Ty::ConstLen { len } => scalar(length(len)),
            c::Ty::Array { elem, len } => {
                let elem = self.core_shape(node, elem, sub, active)?;
                scalar(t_::array_ty(shape_type(elem), length(len)))
            }
            c::Ty::Bool => scalar(t_::bool_ty()),
            c::Ty::Char => scalar(t_::c("Nat", &[])),
            c::Ty::Float { width } if matches!(width, 32 | 64) => scalar(t_::float_ty(*width)),
            c::Ty::Tuple { elems } if elems.is_empty() => scalar(t_::unit_ty()),
            c::Ty::Int { width, signed, .. } => scalar(t_::int_ty(*width, *signed)),
            c::Ty::Logical {
                ty: c::LogicalTy::Perm { .. },
            } => scalar(t_::unit_ty()),
            c::Ty::Param { name } => match sub.iter().find(|(p, _)| p == name) {
                Some((_, s)) => Ok((*s).clone()),
                None => scalar(c::TmTree::Var { x: name.clone() }),
            },
            c::Ty::Ptr { target } => {
                let inner = self.core_shape(node, target, sub, active)?;
                scalar(t_::app(t_::c("Ptr", &[]), shape_type(inner)))
            }
            c::Ty::Tuple { elems } => {
                let parts = elems
                    .iter()
                    .map(|e| self.core_shape(node, e, sub, active))
                    .collect::<R<Vec<_>>>()?;
                Ok(t_::positional("()", parts))
            }
            c::Ty::Named {
                name,
                args,
                indices,
            } if indices.is_empty() => {
                let args = args
                    .iter()
                    .map(|a| self.core_shape(node, a, sub, active))
                    .collect::<R<Vec<_>>>()?;
                self.named_shape(node, name, &args, active)
            }
            _ => unsupported(node, "the snapshot type of this type"),
        }
    }

    /// `snap!(x)` (`types.logical.snapshot`): the snapshot of a run-time
    /// place the contract names. A binder of the logic (a logic fn's
    /// parameter) holds a model: that is its snapshot where the typer has
    /// found the type its own snapshot (a logical type, a `Logical`
    /// parameter), which logic reads as that model, or where the two types
    /// are one.
    fn snap(&self, e: &t::Expr, inner: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        if self.rooted_in_binder(inner, s) {
            if let t::Ty::Snap(u) = self.d.ty(e.ty)
                && self.snapshot_type(e.node, *u)? != self.model_type(e.node, *u)?
            {
                return unsupported(e.node, "the snapshot of a logic fn's parameter");
            }
            return self.model(inner, s);
        }
        self.snapshot(inner, s)
    }

    /// A value of `ty` is a logical value, its own snapshot and model, also
    /// where run-time code holds it (`types.logical.snapshot`).
    fn logical_value(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop)
    }

    /// The place `e` is a field path from a binder of the logic, whose
    /// value is a model already.
    fn rooted_in_binder(&self, e: &t::Expr, s: &Scope) -> bool {
        match &e.kind {
            t::ExprKind::Use { place, .. } => self.rooted_in_binder(place, s),
            t::ExprKind::Field { base, .. } => self.rooted_in_binder(base, s),
            t::ExprKind::Local(x) => s.binders.contains(&Some(*x)),
            _ => false,
        }
    }

    /// The model of `at`, the snapshot of a value of `ty` (`logic.model`).
    pub(super) fn model_of(&self, node: t::NodeId, ty: t::TyId, at: c::TmTree) -> R<c::TmTree> {
        Ok(match self.d.ty(ty) {
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                t_::int_model_of(width, signed, at)
            }
            // a `char` is seen as its snapshot, its scalar value
            // (`types.logical.model.structural`)
            t::Ty::Bool | t::Ty::Char | t::Ty::Float { .. } | t::Ty::Ptr(_) => at,
            // The prelude List already contains logical elements. In
            // particular, a permission's list of slot snapshots must
            // keep its elements, without applying a runtime model.
            t::Ty::Adt { path, .. }
                if self
                    .env
                    .bound
                    .get(self.d.path_of(*path))
                    .is_some_and(|n| n == "List") =>
            {
                at
            }
            // a logic fn's own type parameter is a logical type, its own
            // model; a run-time one's model is its model function at the
            // snapshot, which instantiating `a` at `u32` makes the
            // snapshot's `Nat` (`logic.model`, `core.check.trait`)
            t::Ty::Param(a) if self.logic_generic(a) => at,
            t::Ty::Param(a) => t_::app(
                c::TmTree::Var {
                    x: k::model_fn_name(a),
                },
                at,
            ),
            // `()` is its own model, as `bool` is (`Kernel::model_of_ty`)
            t::Ty::Tuple(ts) if ts.is_empty() => at,
            // a tuple's model is its components' (`Kernel::model_of_ty`)
            t::Ty::Tuple(_) => c::TmTree::Model {
                t: Box::new(at),
                r: Box::new(self.model_type(node, ty)?),
            },
            // a struct's own model: its definition at the type arguments'
            // snapshot types, model types and model functions, then the
            // snapshot (`Kernel.modelFn`)
            t::Ty::Adt { path, args, .. }
                if self.env.own_models.contains_key(self.d.path_of(*path)) =>
            {
                let own = &self.env.own_models[self.d.path_of(*path)];
                let mut xs = vec![];
                for a in args {
                    xs.extend(self.type_arg_terms(node, *a)?);
                }
                xs.push(at);
                t_::apps(t_::c(&own.r#fn, &[]), xs)
            }
            t::Ty::Adt { path, .. } if self.env.models.contains_key(self.d.path_of(*path)) => {
                c::TmTree::Model {
                    t: Box::new(at),
                    r: Box::new(self.model_type(node, ty)?),
                }
            }
            // `<a as I>::N`: like a type parameter, the model function Core
            // gives the bound `a: I` for it (`Kernel.modelFn`)
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } if self.d.path_of(*r#trait) != super::MODEL => {
                match args.first().map(|a| self.d.ty(*a)) {
                    Some(t::Ty::Param(a)) if self.logic_generic(a) => at,
                    Some(t::Ty::Param(a)) => t_::app(
                        c::TmTree::Var {
                            x: k::model_fn_name(&k::assoc_name(a, self.d.path_of(*r#trait), name)),
                        },
                        at,
                    ),
                    _ => return unsupported(node, "the model of a value of this type"),
                }
            }
            // the list of the elements' models, each mapped where an
            // element is not its own model (`Kernel.modelFn`)
            t::Ty::Array { elem, .. } | t::Ty::Slice(elem) => {
                let e = self.snapshot_type(node, *elem)?;
                let list = match self.d.ty(ty) {
                    t::Ty::Array { len, .. } => t_::array_list(e.clone(), len_tm(len), at),
                    _ => t_::slice_list(self.env.pointer_width, e.clone(), at),
                };
                let m = self.model_type(node, *elem)?;
                if m == e {
                    list
                } else {
                    let f = c::TmTree::Lam {
                        domain: Box::new(e.clone()),
                        body: Box::new(self.model_of(node, *elem, c::TmTree::Bound { i: 0 })?),
                    };
                    t_::list_map(e, m, f, list)
                }
            }
            _ => return unsupported(node, "the model of a value of this type"),
        })
    }

    /// `unfold!(f(args))` (`logic.unfold.application`, RFC 0046): the
    /// callee's body at the arguments, one layer (`opening::one_layer`).
    /// It is the call's value by the kernel's conversion, which unfolds
    /// `f` once, so a proof at the opened form is accepted at the call's
    /// and back (`logic.unfold.open`); the type checker has already
    /// checked that this declaration may open `f`.
    pub(super) fn unfold(&self, call: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        let t::ExprKind::Call { callee, args, .. } = &call.kind else {
            return unsupported(call.node, "`unfold!` of something other than a call");
        };
        let path = self.d.path_of(callee.item);
        // A logical member at a known implementation unfolds the logic fn
        // that implements it.
        let path = match (self.env.members.get(path), callee.impls.first()) {
            (Some(m), Some(t::ImplRef::Impl { path: i, .. })) => self
                .env
                .impl_members
                .get(self.d.path_of(*i))
                .and_then(|ms| ms.get(&m.name))
                .map_or(path, |f| f.as_str()),
            _ => path,
        };
        let Some(super::LogicDef {
            value,
            holes,
            fuel,
            elided,
            ..
        }) = self.env.logic_fns.get(path)
        else {
            return unsupported(
                call.node,
                "`unfold!` of a logic fn whose definition does not lower",
            );
        };
        // A fn with a measure opens to its functional at the call's
        // arguments, its recursion the fn itself (`logic.fn.total`).
        if let Some(shape) = fuel {
            let lhs = self.term(call, s)?;
            let mut spine = vec![];
            let mut head = &lhs;
            while let c::TmTree::App { f, a } = head {
                spine.push((**a).clone());
                head = f;
            }
            spine.reverse();
            let rec = super::fuel::rec_value(shape, path, &spine);
            spine.push(rec);
            return Ok(t_::apps(t_::c(&super::fuel::body_name(path), &[]), spine));
        }
        if *elided {
            return unsupported(call.node, "`unfold!` of a logic fn without a body");
        }
        if !holes.is_empty() {
            return unsupported(
                call.node,
                "`unfold!` of a logic fn whose body has proofs to find",
            );
        }
        let _ = args;
        let lhs = self.term(call, s)?;
        // The call's own spine, its generic arguments included.
        let mut spine = vec![];
        let mut head = &lhs;
        while let c::TmTree::App { f, a } = head {
            spine.push((**a).clone());
            head = f;
        }
        spine.reverse();
        Ok(super::opening::one_layer(self.env, head, value, spine))
    }

    /// `final!(x)` in a signature (`fn.final`): the model of what the
    /// `&mut` parameter `x` holds when the borrow ends, `final x`.
    fn final_value(&self, e: &t::Expr, x: t::LocalId, s: &mut Scope) -> R<c::TmTree> {
        let (ty, at) = self.final_snapshot(e, x, s)?;
        if self.perm_ty(ty) {
            return Ok(at);
        }
        self.model_of(e.node, ty, at)
    }

    fn final_snapshot(&self, e: &t::Expr, x: t::LocalId, s: &Scope) -> R<(t::TyId, c::TmTree)> {
        let borrowed = match &self.d.kind {
            t::DeclKind::Fn(f) if f.ret_mode == t::Mode::Mut && f.result == Some(x) => Some(f.ret),
            t::DeclKind::Fn(f) if s.logical.contains(&x) => f
                .params
                .iter()
                .find(|q| q.local == x && q.mode == t::Mode::Mut && self.record_ty(q.ty))
                .map(|q| q.ty),
            t::DeclKind::Fn(f) => f
                .params
                .iter()
                .find(|p| p.local == x && p.mode == t::Mode::Mut)
                .map(|p| p.ty),
            _ => None,
        };
        let Some(ty) = borrowed.filter(|ty| s.modeled.contains(&x) || self.record_ty(*ty)) else {
            return unsupported(
                e.node,
                "`final!` outside the signature that borrows the place",
            );
        };
        let at = c::TmTree::Var {
            x: k::final_name(&s.names[x.0 as usize]),
        };
        Ok((ty, at))
    }

    /// The snapshot of a run-time place a signature names.
    pub(super) fn snapshot(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        use t::ExprKind as K;
        match &e.kind {
            K::Use { place, .. } => self.snapshot(place, s),
            K::Final(x) => Ok(self.final_snapshot(e, *x, s)?.1),
            K::ConstLen(n) => Ok(t_::length_value(
                &Self::length(n),
                self.int(t::IntTy::Usize).0,
            )),
            K::Local(x) if s.parts.iter().any(|(p, _)| p == x) => Ok(s
                .parts
                .iter()
                .find(|(p, _)| p == x)
                .map(|(_, t)| t.clone())
                .expect("a part")),
            // A pointer binder already holds the opaque pointer snapshot.
            K::Local(x)
                if matches!(self.d.ty(e.ty), t::Ty::Ptr(_))
                    && let Some(v) = s.local_at(*x) =>
            {
                Ok(v)
            }
            // a logical local, as a permission step's logical generic of a
            // type parameter (`old: C`), is its own snapshot
            K::Local(x) if s.modeled.contains(x) || s.logical.contains(x) => Ok(c::TmTree::Var {
                x: s.names[x.0 as usize].clone(),
            }),
            K::Local(x) => match s.next_id {
                Some(id) => {
                    s.next_id = Some(id + 1);
                    Ok(c::TmTree::Now {
                        id,
                        x: s.names[x.0 as usize].clone(),
                    })
                }
                None => unsupported(e.node, "a run-time value in this position"),
            },
            // A pointer exposes a logical address only. Projecting
            // it neither loads memory nor grants the cell's permission.
            K::Field { base, field }
                if field == "addr"
                    && let t::Ty::Ptr(target) = self.d.ty(base.ty) =>
            {
                Ok(t_::apps(
                    t_::c("Ptr.addr", &[]),
                    [
                        self.snapshot_type(e.node, *target)?,
                        self.snapshot(base, s)?,
                    ],
                ))
            }
            K::Field { base, field } if self.record_ty(base.ty) => {
                self.record_field(e, base, field, s)
            }
            K::Field { base, field } => Ok(c::TmTree::Field {
                t: Box::new(self.snapshot(base, s)?),
                f: field.clone(),
            }),
            K::Index {
                base,
                index,
                via: None,
            } if let t::Ty::Array { elem, len } = self.d.ty(base.ty) => {
                let element = self.snapshot_type(e.node, *elem)?;
                let array = self.snapshot(base, s)?;
                if let t::LenKey::Lit(n) = len
                    && let K::Lit(t::Lit::Int(raw)) = &index.kind
                    && let Ok(i) = raw.parse::<u128>()
                {
                    return match super::arrays::literal_element(element, array, i, u128::from(*n)) {
                        Some(t) => Ok(t),
                        None => unsupported(e.node, "an out-of-bounds index in a snapshot"),
                    };
                }
                let i = self.term(index, s)?;
                let n = len_tm(len);
                let h = self.hole(index.node, t_::nat_lt(i.clone(), n.clone()), "", s)?;
                Ok(super::arrays::element(element, array, i, n, h))
            }
            K::Index {
                base,
                index,
                via: None,
            } if let t::Ty::Slice(elem) = self.d.ty(base.ty) => {
                let element = self.snapshot_type(e.node, *elem)?;
                let slice = self.snapshot(base, s)?;
                let xs = t_::slice_list(self.env.pointer_width, element.clone(), slice);
                let i = self.term(index, s)?;
                let n = t_::list_len(element.clone(), xs.clone());
                let h = self.hole(index.node, t_::nat_lt(i.clone(), n), "", s)?;
                Ok(t_::apps(t_::c("List.get", &[]), [element, xs, i, h]))
            }
            // a borrowed place's content is its referent's
            K::Deref { base, via: None } => self.snapshot(base, s),
            _ => unsupported(e.node, "the model of this expression"),
        }
    }

    /// `|x: A, ..| e` in logic: one abstraction per parameter.
    fn lambda(
        &self,
        params: &[(t::LocalId, t::TyId)],
        body: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(((x, ty), rest)) = params.split_first() else {
            return self.term(body, s);
        };
        // a parameter's type is reported at the parameter
        let at = self
            .binder_local(body.node, *x)
            .map_or(body.node, |l| l.node);
        let domain = self.logical_type(at, *ty)?;
        let body = s.under(Some(*x), |s| self.lambda(rest, body, s))?;
        Ok(c::TmTree::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        })
    }

    /// `|x, h| e` proving `goal`: one `Pi` of the goal per parameter, its
    /// domain the parameter's type, and `e` proves what is left.
    fn proof_lambda(
        &self,
        node: t::NodeId,
        params: &[(t::LocalId, t::TyId)],
        body: &t::Expr,
        goal: c::TmTree,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(((x, _), rest)) = params.split_first() else {
            s.goal = Some(goal);
            return self.term(body, s);
        };
        let c::TmTree::Pi { domain, body: cod } = super::search::beta_head(goal) else {
            return unsupported(
                node,
                "a closure with more parameters than its proposition binds",
            );
        };
        let inner = s.under(Some(*x), |s| self.proof_lambda(node, rest, body, *cod, s))?;
        Ok(c::TmTree::Lam {
            domain,
            body: Box::new(inner),
        })
    }

    fn forall(&self, binders: &[t::LocalId], body: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        let Some((x, rest)) = binders.split_first() else {
            return self.term(body, s);
        };
        let l = &self.binder_local(body.node, *x)?;
        let domain = match self.d.ty(l.ty) {
            t::Ty::Proof(prop) => self.term(self.d.term(*prop), s)?,
            _ => self.logical_type(l.node, l.ty)?,
        };
        let body = s.under(Some(*x), |s| self.forall(rest, body, s))?;
        Ok(pi(domain, body))
    }

    /// The arguments of a call of a logic fn or logical member of type
    /// `ty` (when known), after `generic`: the logical arguments written,
    /// each one left out found from the types of the arguments after it by
    /// matching (`logic.fn`), then the arguments.
    fn logical_args(
        &self,
        e: &t::Expr,
        ty: Option<c::TmTree>,
        generic: &[c::TmTree],
        callee: &t::Callee,
        args: &[t::Expr],
        s: &mut Scope,
    ) -> R<(Vec<c::TmTree>, Option<c::TmTree>)> {
        let mut lowered = generic.to_vec();
        // The callee's type at the arguments so far: each binder's domain
        // is in the caller's terms.
        let mut ty = ty;
        let next = |ty: Option<c::TmTree>, v: &c::TmTree| match ty {
            Some(c::TmTree::Pi { body, .. }) => Some(super::holes::instantiate(&body, v)),
            _ => None,
        };
        for g in lowered.clone() {
            ty = next(ty, &g);
        }
        // A logical argument written is taken; one left out is found from
        // the types of the arguments after it, by matching (`logic.fn`).
        let mut solved: Vec<(String, Option<c::TmTree>)> = generic
            .iter()
            .filter_map(|g| match g {
                c::TmTree::Var { x } if x.starts_with(OPEN_TYPE) => Some((x.clone(), None)),
                _ => None,
            })
            .collect();
        for (i, l) in callee.logical.iter().enumerate() {
            let v = match &l.kind {
                t::ExprKind::Hole => {
                    let x = format!("?logical{i}");
                    solved.push((x.clone(), None));
                    c::TmTree::Var { x }
                }
                _ => self.term(l, s)?,
            };
            ty = next(ty, &v);
            lowered.push(v);
        }
        for a in args {
            // A proof left to find is due at the callee's parameter.
            let mut t = match (&a.kind, &ty) {
                (t::ExprKind::Hole, Some(c::TmTree::Pi { domain, .. })) => {
                    // at a parameter typed by a function argument, the
                    // application reduced: `p(a)` at `|x| e` is `e` at `a`
                    self.hole(a.node, super::search::beta_head((**domain).clone()), "", s)?
                }
                // a proof whose proposition is the one due here, as a
                // block: it proves the callee's parameter
                (_, Some(c::TmTree::Pi { domain, .. }))
                    if matches!(self.d.ty(a.ty), t::Ty::Proof(p)
                        if matches!(self.d.term(*p).kind, t::ExprKind::Hole)) =>
                {
                    s.goal = Some(super::search::beta_head((**domain).clone()));
                    self.term(a, s)?
                }
                // a run-time value at a parameter of run-time type: its
                // model, which the callee's binder holds (`logic.capture`)
                _ if matches!(&a.kind, t::ExprKind::Use { place, .. }
                    if !self.rooted_in_binder(place, s)) =>
                {
                    self.model(a, s)?
                }
                _ => self.term(a, s)?,
            };
            if let Some(c::TmTree::Pi { domain, .. }) = &ty {
                // A `Nat` where the callee takes an `Int` is that `Int`.
                if **domain == t_::c("Int", &[]) && self.sort(a.node, a.ty)? == Sort::Nat {
                    t = t_::int_of_nat(t);
                }
                if !solved.is_empty() {
                    let given = self.arg_type(a, &t, s)?;
                    first_order_match(domain, &given, &mut solved);
                }
            }
            ty = next(ty, &t);
            lowered.push(t);
        }
        let mut found = vec![];
        let mut open = false;
        for (x, v) in solved {
            let v = match v {
                Some(v) => v,
                // In a run-time body, one left open is a hole that the
                // type wanted where the call stands determines: the call
                // is written at its type, for the search to match
                // (`elab.hole`).
                None if x.starts_with(OPEN_TYPE) => {
                    return unsupported(e.node, "a type argument its arguments do not determine");
                }
                None if s.holes.is_none()
                    && let Some(id) = s.next_id
                    && ty.is_some() =>
                {
                    s.next_id = Some(id + 1);
                    open = true;
                    c::TmTree::Hole { id }
                }
                None => {
                    return unsupported(
                        e.node,
                        "a logical argument its arguments do not determine",
                    );
                }
            };
            found.push((x, v));
        }
        let at = |t: c::TmTree| if found.is_empty() { t } else { t.subst(&found) };
        let result = ty.filter(|_| open).map(&at);
        Ok((lowered.into_iter().map(at).collect(), result))
    }

    /// A call of `f` at `args`; one with logical arguments left open is
    /// written at its type `result` (see [`Self::logical_args`]).
    fn call_at(f: c::TmTree, args: Vec<c::TmTree>, result: Option<c::TmTree>) -> c::TmTree {
        let call = t_::apps(f, args);
        match result {
            Some(ty) => c::TmTree::LetE {
                ty: Box::new(ty),
                value: Box::new(call),
                body: Box::new(c::TmTree::Bound { i: 0 }),
            },
            None => call,
        }
    }

    /// A call of a logic fn: the application of its definition, named by
    /// its path (`logic.fn`).
    fn logic_call(
        &self,
        e: &t::Expr,
        callee: &t::Callee,
        args: &[t::Expr],
        needs: &[t::Entry],
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let path = self.d.path_of(callee.item);
        let goal = s.goal.take();
        // `unreachable(p)` in logic is the empty match on `p` at the type
        // expected where it stands (`logic.unreachable.logic`).
        if self.env.unreachable_fns.contains(path) {
            let [p] = args else {
                return unsupported(e.node, "an `unreachable` call without one proof");
            };
            // a proof left to find is one of `False`
            let proof = match p.kind {
                t::ExprKind::Hole => self.hole(p.node, t_::c("False", &[]), "", s)?,
                _ => self.term(p, s)?,
            };
            let (ty, level) = match self.d.ty(e.ty) {
                // a proof of what is due here, as an arm's
                t::Ty::Proof(p) if matches!(self.d.term(*p).kind, t::ExprKind::Hole) => {
                    match goal {
                        Some(g) => (g, 0),
                        None => {
                            return unsupported(
                                e.node,
                                "an `unreachable` whose proposition is not known here",
                            );
                        }
                    }
                }
                t::Ty::Proof(_) => match self.entry_type(e.node, e.ty, s)? {
                    (Entry::Ty(r#type), false) => (r#type, 0),
                    _ => return unsupported(e.node, "an `unreachable` at this type"),
                },
                _ => (self.logical_type(e.node, e.ty)?, 1),
            };
            return Ok(t_::apps(t_::c("False.elim", &[level]), [ty, proof]));
        }
        if let Some(m) = self.env.members.get(path)
            && s.interface.as_deref() == Some(m.r#trait.as_str())
            && let Some(t::ImplRef::Bound(_, ty)) = callee.impls.first()
            && self.bound_param(*ty) == Some("Self")
        {
            if !needs.is_empty() {
                return unsupported(e.node, "a logical member with `needs`");
            }
            let f = c::TmTree::Var {
                x: field_var(&m.name),
            };
            // its type: the interface's, over the trait's own variables
            let ty = self
                .env
                .interfaces
                .get(&m.r#trait)
                .and_then(|i| i.members.iter().find(|(n, _)| *n == m.name))
                .map(|(_, t)| t.clone());
            let (args, result) = self.logical_args(e, ty, &[], callee, args, s)?;
            return Ok(Self::call_at(f, args, result));
        }
        if let Some(m) = self.env.members.get(path)
            && let Some(iface) = self.env.interfaces.get(&m.r#trait)
        {
            if !needs.is_empty() {
                return unsupported(e.node, "a logical member with `needs`");
            }
            let (f, ty) = self.member_at(e.node, m, iface, callee, s.interface.as_deref())?;
            let (args, result) = self.logical_args(e, ty, &[], callee, args, s)?;
            return Ok(Self::call_at(f, args, result));
        }
        let path = self.d.path_of(callee.item);
        if let Some(this) = &s.this
            && this.path == path
        {
            if !callee.logical.is_empty() {
                return unsupported(
                    e.node,
                    "a recursive call of a logic fn with logical parameters",
                );
            }
            if !self.at_own_generics(path, callee) {
                return unsupported(
                    e.node,
                    "a recursive call of a generic logic fn at other type arguments",
                );
            }
            return self.recursive_call(e, args, needs, s);
        }
        let generic = self.generic_args(e.node, path, callee, s.interface.as_deref())?;
        // A language item std declares without a body is the prelude
        // definition it names (`logic_lang_item`): its calls name that
        // definition, so the search meets one constant for it.
        let f = match self.env.logic_fns.get(path) {
            Some(super::LogicDef {
                value,
                elided: true,
                ..
            }) => value.clone(),
            _ => t_::c(path, &[]),
        };
        let ty = self.env.logic_types.get(path).cloned();
        let (args, result) = self.logical_args(e, ty, &generic, callee, args, s)?;
        if needs.is_empty() {
            return Ok(Self::call_at(f, args, result));
        }
        if result.is_some() {
            return unsupported(e.node, "a logical argument its arguments do not determine");
        }
        let proofs = self.needs_at(e, path, &args, needs, s)?;
        Ok(t_::apps(f, args.into_iter().chain(proofs)))
    }

    /// `e` lowers to the normal form `Int.subNatNat p n` of an `Int` sum
    /// or difference of `Nat` operands (see `logic_op`).
    fn nat_form(&self, e: &t::Expr) -> bool {
        let t::ExprKind::LogicOp { op, args } = &e.kind else {
            return false;
        };
        let sort = |a: &t::Expr| self.sort(a.node, a.ty).ok();
        match (op, &args[..]) {
            (t::LogicOp::Sub, [l, r]) if sort(l) == Some(Sort::Nat) => sort(r) == Some(Sort::Nat),
            (t::LogicOp::Sub, [l, r]) => {
                sort(l) == Some(Sort::Int) && self.nat_operand(r) && self.nat_form(l)
            }
            (t::LogicOp::Add, [l, r]) => {
                (sort(l) == Some(Sort::Int) && self.nat_operand(r) && self.nat_form(l))
                    || (self.nat_operand(l) && sort(r) == Some(Sort::Int) && self.nat_form(r))
            }
            _ => false,
        }
    }

    /// `e` is a `Nat`, or an integer literal that is not negative.
    fn nat_operand(&self, e: &t::Expr) -> bool {
        self.sort(e.node, e.ty).ok() == Some(Sort::Nat)
            || matches!(&e.kind, t::ExprKind::Lit(t::Lit::Int(n)) if !n.starts_with('-'))
    }

    /// A [`nat_operand`](Self::nat_operand) as a `Nat`.
    fn as_nat(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        match &e.kind {
            t::ExprKind::Lit(t::Lit::Int(n)) => Ok(c::TmTree::Nat { n: n.clone() }),
            _ => self.term(e, s),
        }
    }

    /// The type of a call's argument `a`, lowered to `t`, in the caller's
    /// terms: a proof's proposition (a lemma's, from its signature), or a
    /// value's logical type.
    fn arg_type(&self, a: &t::Expr, t: &c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        match self.d.ty(a.ty) {
            t::Ty::Proof(_) => self.proof_type(a, t, s),
            _ => self.logical_type(a.node, a.ty),
        }
    }

    /// The proofs a call passes for its callee's `needs` (`fn.contract`):
    /// each written one, or a hole for the search, at the callee's
    /// proposition at the call's arguments and the proofs before it.
    fn needs_at(
        &self,
        e: &t::Expr,
        path: &str,
        args: &[c::TmTree],
        needs: &[t::Entry],
        s: &mut Scope,
    ) -> R<Vec<c::TmTree>> {
        let Some(ty) = self.env.logic_types.get(path) else {
            return unsupported(
                e.node,
                "a call of a logic fn whose definition does not lower",
            );
        };
        let mut ty = ty.clone();
        for a in args {
            let c::TmTree::Pi { body, .. } = ty else {
                return unsupported(e.node, "a call of a logic fn with this many arguments");
            };
            ty = super::holes::instantiate(&body, a);
        }
        let mut proofs = vec![];
        for n in needs {
            let c::TmTree::Pi { domain, body } = ty else {
                return unsupported(e.node, "a call of a logic fn with this many proofs");
            };
            let proof = match n {
                t::Entry::Given(p) => self.term(p, s)?,
                t::Entry::Hole => {
                    let callee = path.rsplit("::").next().unwrap_or(path);
                    self.hole(e.node, *domain, callee, s)?
                }
                t::Entry::Perm { .. } => {
                    return unsupported(e.node, "a permission passed to a logic fn");
                }
            };
            ty = super::holes::instantiate(&body, &proof);
            proofs.push(proof);
        }
        Ok(proofs)
    }

    /// What a call of the generic logic fn `path` passes before its
    /// arguments (`logic.fn`, `core.check.trait`): each type argument's
    /// snapshot type, then for each bound whose trait has logical members
    /// its associated types' and its witness, a known implementation's or
    /// the caller's own bound's variables.
    /// A call of the generic logic fn `path` at its own type parameters,
    /// each bound met by that same bound: inside its body the recursor keeps
    /// the parameters and their witnesses fixed, so the call is the
    /// induction hypothesis as for a non-generic fn.
    fn at_own_generics(&self, path: &str, callee: &t::Callee) -> bool {
        let generics = self
            .env
            .logic_generics
            .get(path)
            .map_or(&[][..], |g| &g[..]);
        let types = generics.len() == callee.types.len()
            && generics
                .iter()
                .zip(&callee.types)
                .all(|((name, _), u)| matches!(self.d.ty(*u), t::Ty::Param(n) if n == name));
        let mut impls = callee.impls.iter();
        let bounds = generics.iter().zip(&callee.types).all(|((_, bounds), u)| {
            bounds.iter().all(|(tr, _)| {
                matches!(impls.next(), Some(t::ImplRef::Bound(r, at))
                    if at == u && self.d.path_of(r.r#trait) == tr)
            })
        });
        types && bounds && impls.next().is_none()
    }

    pub(super) fn generic_args(
        &self,
        node: t::NodeId,
        path: &str,
        callee: &t::Callee,
        interface: Option<&str>,
    ) -> R<Vec<c::TmTree>> {
        let Some(generics) = self.env.logic_generics.get(path) else {
            return match callee.types.is_empty() && callee.impls.is_empty() {
                true => Ok(vec![]),
                false => unsupported(node, "a call of a generic logic fn"),
            };
        };
        if generics.len() != callee.types.len() {
            return unsupported(node, "a call of a generic logic fn");
        }
        // a type argument only proofs fix is found with the logical
        // arguments (`logical_args`)
        let snapshots = self.env.logic_snapshots.get(path);
        let mut out = callee
            .types
            .iter()
            .enumerate()
            .map(|(i, u)| match self.d.ty(*u) {
                t::Ty::Infer => Ok(c::TmTree::Var {
                    x: format!("{OPEN_TYPE}{i}"),
                }),
                _ if snapshots.is_some_and(|s| s.direct.contains(&i)) => {
                    self.snapshot_type(node, *u)
                }
                _ => self.image(node, *u),
            })
            .collect::<R<Vec<_>>>()?;
        let mut impls = callee.impls.iter();
        for (_, bounds) in generics {
            for (tr, fixed) in bounds {
                let Some(r) = impls.next() else {
                    return unsupported(node, "a call of a generic logic fn");
                };
                let Some(iface) = self.env.interfaces.get(tr) else {
                    continue;
                };
                // An associated type the callee's bound fixes is no binder
                // of the callee (`generic_binders`): the call passes none.
                let free = |assocs: Vec<c::TmTree>| {
                    iface
                        .assocs
                        .iter()
                        .zip(assocs)
                        .filter(|(n, _)| !fixed.contains(n))
                        .map(|(_, u)| u)
                        .collect::<Vec<_>>()
                };
                match r {
                    t::ImplRef::Impl {
                        path, args, impls, ..
                    } => {
                        let (w, assocs) = self.witness_selected(
                            node,
                            self.d.path_of(*path),
                            args,
                            impls,
                            interface,
                        )?;
                        out.extend(free(assocs));
                        out.push(w);
                    }
                    t::ImplRef::Bound(by, ty) if self.d.path_of(by.r#trait) == tr.as_str() => {
                        let (mut args, dict) = self.bound_witness(node, by, *ty, interface)?;
                        out.extend(free(args.split_off(1 + by.args.len())));
                        out.push(dict);
                    }
                    t::ImplRef::Bound(..) => {
                        return unsupported(node, "a bound met through a supertrait in logic");
                    }
                    t::ImplRef::Builtin { .. } => {
                        return unsupported(
                            node,
                            "a logical member met by a built-in implementation",
                        );
                    }
                }
            }
        }
        if let Some(indices) = snapshots.map(|s| &s.extra) {
            for &i in indices {
                out.push(self.snapshot_type(node, callee.types[i])?);
            }
        }
        Ok(out)
    }

    /// The binders a generic logic fn's definition takes before its
    /// parameters: each type parameter in `Type`, then for each bound
    /// whose trait has logical members its associated types in `Type` and
    /// its witness, at the trait's interface.
    fn generic_binders(
        &self,
        node: t::NodeId,
        params: &[t::TyParam],
    ) -> R<Vec<(String, c::TmTree)>> {
        // a struct's own model function: each parameter's snapshot type,
        // model type and model function (`types.logical.model.replace`)
        if self.env.own_model_fns.contains(self.d.path_of(self.d.path)) {
            if params.iter().any(|q| !q.bounds.is_empty()) {
                return unsupported(node, "a `Model` implementation with bounds");
            }
            let var = |x: String| c::TmTree::Var { x };
            let mut out = vec![];
            for q in params {
                let m = k::model_name(&q.name);
                out.push((q.name.clone(), c::TmTree::Sort { u: 1 }));
                out.push((m.clone(), c::TmTree::Sort { u: 1 }));
                out.push((k::model_fn_name(&q.name), pi(var(q.name.clone()), var(m))));
            }
            return Ok(out);
        }
        let mut out: Vec<(String, c::TmTree)> = params
            .iter()
            .map(|q| (q.name.clone(), c::TmTree::Sort { u: 1 }))
            .collect();
        for q in params {
            for b in &q.bounds {
                let tr = self.d.path_of(b.r#trait);
                let Some(iface) = self.env.interfaces.get(tr) else {
                    continue;
                };
                let mut args = vec![c::TmTree::Var { x: q.name.clone() }];
                for a in &b.args {
                    args.push(self.image(node, *a)?);
                }
                for n in &iface.assocs {
                    // `q: tr<.., N = U>`: the interface's `N` is `U`'s
                    // image, and the fn takes no binder for it.
                    if let Some((_, u)) = b.bindings.iter().find(|(m, _)| m == n) {
                        args.push(self.image(node, *u)?);
                        continue;
                    }
                    let x = k::assoc_name(&q.name, tr, n);
                    args.push(c::TmTree::Var { x: x.clone() });
                    out.push((x, c::TmTree::Sort { u: 1 }));
                }
                out.push((
                    k::dict_name(&q.name, &self.core_name(tr)),
                    t_::apps(t_::c(&iface.name, &[]), args),
                ));
            }
        }
        if let Some(indices) = self
            .env
            .logic_snapshots
            .get(self.d.path_of(self.d.path))
            .map(|s| &s.extra)
        {
            for &i in indices {
                out.push((
                    format!("{}::snapshot", params[i].name),
                    c::TmTree::Sort { u: 1 },
                ));
            }
        }
        Ok(out)
    }

    /// A call of the logic fn being defined (`logic.fn.total.nested`): at a
    /// field bound by a `match` on parameter `p`, of the parameter's own
    /// type, it is the induction hypothesis the recursor gives for that
    /// field. A hypothesis that takes the other parameters and the `needs`
    /// proofs (a generalized motive) is applied to the call's arguments and
    /// proofs, each proof due at its `needs` with the call's arguments;
    /// otherwise every other argument is the same parameter.
    fn recursive_call(
        &self,
        e: &t::Expr,
        args: &[t::Expr],
        needs: &[t::Entry],
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(this) = &s.this else {
            return unsupported(e.node, "a recursive call outside its logic fn");
        };
        let params = this.params.clone();
        if args.len() != params.len() {
            return unsupported(e.node, "a recursive call with this many arguments");
        }
        if let Some(measure) = this.fuel.clone() {
            return self.fuel_call(e, args, needs, measure, s);
        }
        let found = s.ih.iter().rev().find(|(field, _, p, general)| {
            named_local(&args[*p]) == Some(*field)
                && (*general
                    || args
                        .iter()
                        .enumerate()
                        .all(|(j, a)| j == *p || named_local(a) == Some(params[j])))
        });
        let Some(&(_, at, p, general)) = found else {
            return unsupported(e.node, "a recursive call that is not structural");
        };
        let ih = c::TmTree::Bound {
            i: (s.binders.len() - 1 - at) as u32,
        };
        if !general {
            return Ok(ih);
        }
        let (locals, domains, logical) = {
            let this = s.this.as_ref().expect("in a logic fn");
            (this.locals.clone(), this.domains.clone(), this.logical)
        };
        // Each of the fn's binders at the call: the arguments, then the
        // proofs, each due at its `needs` over those before it.
        let mut vals: Vec<c::TmTree> = vec![];
        for x in &locals[..logical] {
            match s.local_at(*x) {
                Some(v) => vals.push(v),
                None => return unsupported(e.node, "a logical parameter out of scope"),
            }
        }
        for a in args {
            let mut t = self.term(a, s)?;
            let j = vals.len();
            if domains[j] == t_::c("Int", &[]) && self.sort(a.node, a.ty)? == Sort::Nat {
                t = t_::int_of_nat(t);
            }
            vals.push(t);
        }
        let callee = this_name(&s.this);
        for n in needs {
            let j = vals.len();
            if j >= locals.len() {
                return unsupported(e.node, "a recursive call with this many proofs");
            }
            let goal = rebase(&domains[j], j, &vals);
            let proof = match n {
                t::Entry::Given(p) => self.term(p, s)?,
                t::Entry::Hole => self.hole(e.node, goal, &callee, s)?,
                t::Entry::Perm { .. } => {
                    return unsupported(e.node, "a permission passed to a logic fn");
                }
            };
            vals.push(proof);
        }
        if vals.len() != locals.len() {
            return unsupported(e.node, "a recursive call with this many proofs");
        }
        // The hypothesis takes the generalized binders in order.
        let p_local = params[p];
        let taken = (logical..locals.len())
            .filter(|&j| locals[j] != p_local)
            .map(|j| vals[j].clone());
        Ok(t_::apps(ih, taken))
    }

    /// A recursive call of a fn with a measure: the recursion applied to
    /// the fn's binders at the call and a proof, left to the search, that
    /// the measure there is below the fn's own (`logic.fn.total`).
    fn fuel_call(
        &self,
        e: &t::Expr,
        args: &[t::Expr],
        needs: &[t::Entry],
        measure: c::TmTree,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let (locals, domains, logical) = {
            let this = s.this.as_ref().expect("in a logic fn");
            (this.locals.clone(), this.domains.clone(), this.logical)
        };
        let n = locals.len();
        // The recursion is the binder after the fn's own.
        let rec = c::TmTree::Bound {
            i: (s.binders.len() - 1 - n) as u32,
        };
        let mut own = vec![];
        for x in &locals {
            match s.local_at(*x) {
                Some(v) => own.push(v),
                None => return unsupported(e.node, "a recursive call where a parameter is hidden"),
            }
        }
        let mut vals: Vec<c::TmTree> = own[..logical].to_vec();
        for a in args {
            let mut t = self.term(a, s)?;
            let j = vals.len();
            if domains[j] == t_::c("Int", &[]) && self.sort(a.node, a.ty)? == Sort::Nat {
                t = t_::int_of_nat(t);
            }
            vals.push(t);
        }
        let callee = this_name(&s.this);
        for need in needs {
            let j = vals.len();
            if j >= n {
                return unsupported(e.node, "a recursive call with this many proofs");
            }
            let goal = rebase(&domains[j], j, &vals);
            let proof = match need {
                t::Entry::Given(p) => self.term(p, s)?,
                t::Entry::Hole => self.hole(e.node, goal, &callee, s)?,
                t::Entry::Perm { .. } => {
                    return unsupported(e.node, "a permission passed to a logic fn");
                }
            };
            vals.push(proof);
        }
        if vals.len() != n {
            return unsupported(e.node, "a recursive call with this many proofs");
        }
        let smaller = t_::nat_lt(rebase(&measure, n, &vals), rebase(&measure, n, &own));
        let proof = self.hole(e.node, smaller, &callee, s)?;
        Ok(t_::apps(rec, vals.into_iter().chain([proof])))
    }

    /// Eliminate the decider into the expected proposition for a proof,
    /// or into the logical result type for a value (`logic.match.refine`).
    fn logic_if(
        &self,
        e: &t::Expr,
        cond: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(els) = els else {
            return unsupported(e.node, "an `if` without `else` in logic");
        };
        // Each branch learns what the decider returned. The motive
        // is c = b -> T. A proposition used as data has type Prop in
        // Sort 1, whereas a proof of that proposition lives in Sort 0.
        let expected = s.goal.take();
        let (ty, level) = if matches!(self.d.ty(e.ty), t::Ty::Proof(_)) {
            let proposition = match expected {
                Some(goal) => goal,
                None => {
                    let (Entry::Ty(goal), false) = self.entry_type(e.node, e.ty, s)? else {
                        return unsupported(e.node, "a permission as a logical branch result");
                    };
                    goal
                }
            };
            (proposition, 0)
        } else {
            (self.logical_type(e.node, e.ty)?, 1)
        };
        let decided = |s: &mut Scope| match self.sort(cond.node, cond.ty)? {
            Sort::Bool => self.term(cond, s),
            _ => self.decide(cond, s),
        };
        let c = decided(s)?;
        let under_c = s.under(None, decided)?;
        let motive = c::TmTree::Lam {
            domain: Box::new(t_::c("Bool", &[])),
            body: Box::new(pi(
                t_::eq(t_::c("Bool", &[]), under_c, c::TmTree::Bound { i: 0 }),
                super::holes::shift(&ty, 2),
            )),
        };
        let fact = |value: bool| c::TmTree::IsBool {
            t: Box::new(c.clone()),
            value,
        };
        let arm_goal = (level == 0).then(|| super::holes::shift(&ty, 1));
        let a = s.under(None, |s| match &then.tail {
            Some(tail) => self.logic_stmts(&then.stmts, tail, arm_goal.as_ref(), s),
            None => self.logic_block(then, s),
        })?;
        let b = s.under(None, |s| {
            s.goal = arm_goal;
            self.term(els, s)
        })?;
        let arm = |fact: c::TmTree, body: c::TmTree| c::TmTree::Lam {
            domain: Box::new(fact),
            body: Box::new(body),
        };
        let refl = t_::apps(t_::c("Eq.refl", &[1]), [t_::c("Bool", &[]), c.clone()]);
        Ok(t_::apps(
            t_::c("Bool.rec", &[level]),
            [motive, arm(fact(false), b), arm(fact(true), a), c, refl],
        ))
    }

    /// The decider of a condition `if` tests (`logic.if`): comparisons are
    /// propositions, so a condition is lowered to the `Bool` that decides
    /// it, from the prelude's deciders (`Nat.beq`, `Nat.ble`, `Int.beq`,
    /// `Int.ble`, `Int.blt`, `Bool.and`, `Bool.or`, `Bool.not`). A
    /// proposition with no decider, such as a quantifier, is refused.
    fn decide(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        use t::LogicOp as O;
        let node = e.node;
        if self.sort(node, e.ty)? == Sort::Bool {
            return self.term(e, s);
        }
        let t::ExprKind::LogicOp { op, args } = &e.kind else {
            return unsupported(node, "a condition in logic with no decider");
        };
        let op = *op;
        let not = |b: c::TmTree| t_::app(t_::c("Bool.not", &[]), b);
        if matches!(op, O::And | O::Or | O::Implies | O::Iff | O::Not) {
            let bs = args
                .iter()
                .map(|a| self.decide(a, s))
                .collect::<R<Vec<_>>>()?;
            return Ok(match (op, &bs[..]) {
                (O::Not, [a]) => not(a.clone()),
                (O::And, [a, b]) => t_::nat_op("Bool.and", a.clone(), b.clone()),
                (O::Or, [a, b]) => t_::nat_op("Bool.or", a.clone(), b.clone()),
                (O::Implies, [a, b]) => t_::nat_op("Bool.or", not(a.clone()), b.clone()),
                (O::Iff, [a, b]) => bool_eq(a.clone(), b.clone()),
                _ => return unsupported(node, "an operator with this many operands"),
            });
        }
        let [x, y] = &args[..] else {
            return unsupported(node, "an operator with this many operands");
        };
        let (sx, sy) = (self.sort(x.node, x.ty)?, self.sort(y.node, y.ty)?);
        let common = if sx == Sort::Int || sy == Sort::Int {
            Sort::Int
        } else {
            sx
        };
        let at = |s: &mut Scope, a: &t::Expr, from: Sort| -> R<c::TmTree> {
            let t = self.term(a, s)?;
            match (from, common) {
                (a, b) if a == b => Ok(t),
                (Sort::Nat, Sort::Int) => Ok(t_::int_of_nat(t)),
                _ => unsupported(a.node, "an operand of this type"),
            }
        };
        let (a, b) = (at(s, x, sx)?, at(s, y, sy)?);
        let (a, b) = if matches!(op, O::Gt | O::Ge) {
            (b, a)
        } else {
            (a, b)
        };
        Ok(match (op, common) {
            (O::Eq | O::StrictEq, Sort::Nat) => t_::nat_op("Nat.beq", a, b),
            (O::Eq | O::StrictEq, Sort::Int) => t_::nat_op("Int.beq", a, b),
            (O::Eq | O::StrictEq, Sort::Bool) => bool_eq(a, b),
            (O::Ne | O::StrictNe, Sort::Nat) => not(t_::nat_op("Nat.beq", a, b)),
            (O::Ne | O::StrictNe, Sort::Int) => not(t_::nat_op("Int.beq", a, b)),
            (O::Ne | O::StrictNe, Sort::Bool) => not(bool_eq(a, b)),
            (O::Le | O::Ge, Sort::Nat) => t_::nat_op("Nat.ble", a, b),
            (O::Lt | O::Gt, Sort::Nat) => {
                t_::nat_op("Nat.ble", t_::app(t_::c("Nat.succ", &[]), a), b)
            }
            (O::Le | O::Ge, Sort::Int) => t_::nat_op("Int.ble", a, b),
            (O::Lt | O::Gt, Sort::Int) => t_::nat_op("Int.blt", a, b),
            _ => return unsupported(node, "a condition in logic with no decider"),
        })
    }

    /// A block in logic: its value, with no statements.
    fn logic_block(&self, b: &t::Block, s: &mut Scope) -> R<c::TmTree> {
        let Some(tail) = &b.tail else {
            return unsupported(b.node, "a block with no value in logic");
        };
        self.logic_stmts(&b.stmts, tail, None, s)
    }

    /// `let x = e; rest` in logic: `let x : A := e in rest`, at `e`'s
    /// logical type, a proof's proposition (`logic.let`). A tail `_`
    /// where the proof of `expect` is due is a hole for it.
    fn logic_stmts(
        &self,
        stmts: &[t::Stmt],
        tail: &t::Expr,
        expect: Option<&c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some((first, rest)) = stmts.split_first() else {
            return match (&tail.kind, expect) {
                (t::ExprKind::Hole, Some(goal)) => self.hole(tail.node, goal.clone(), "", s),
                _ => {
                    s.goal = expect.cloned();
                    self.term(tail, s)
                }
            };
        };
        if let t::Stmt::Rewrite { from, to, proof } = first {
            return self.rewrite(from, to, proof.as_deref(), rest, tail, expect, s);
        }
        let t::Stmt::Let {
            pat:
                t::Pat {
                    kind:
                        t::PatKind::Bind {
                            local, sub: None, ..
                        },
                    ty: written,
                    ..
                },
            init: Some(e),
            els: None,
            ..
        } = first
        else {
            return unsupported(tail.node, "this statement in logic");
        };
        let value = self.term(e, s)?;
        let ty = match self.d.ty(e.ty) {
            // `let h: @P = e`: the proposition written
            t::Ty::Proof(_)
                if matches!(self.d.ty(*written), t::Ty::Proof(p)
                    if !matches!(self.d.term(*p).kind, t::ExprKind::Hole)) =>
            {
                let t::Ty::Proof(p) = self.d.ty(*written) else {
                    unreachable!("matched above")
                };
                self.term(self.d.term(*p), s)?
            }
            t::Ty::Proof(_) => self.proof_type(e, &value, s)?,
            _ => match self.entry_type(e.node, e.ty, s)? {
                (Entry::Ty(r#type), false) => r#type,
                _ => return unsupported(e.node, "a permission in logic"),
            },
        };
        let expect = expect.map(|g| super::holes::shift(g, 1));
        let body = s.under(Some(*local), |s| {
            self.logic_stmts(rest, tail, expect.as_ref(), s)
        })?;
        Ok(c::TmTree::LetE {
            ty: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        })
    }

    /// `rewrite t => u using h; rest` where `G` is due (`logic.rewrite`):
    /// `rest` proves `G` with `t` replaced by `u`, and that proof is moved
    /// back to `G` along `h : t = u` (`Eq.rec`). Core knows no rewrite.
    #[allow(clippy::too_many_arguments)]
    fn rewrite(
        &self,
        from: &t::Expr,
        to: &t::Expr,
        proof: Option<&t::Expr>,
        rest: &[t::Stmt],
        tail: &t::Expr,
        expect: Option<&c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(goal) = expect else {
            return unsupported(
                from.node,
                "a rewrite where what is to be proved is not known",
            );
        };
        let goal = &super::search::beta_head(goal.clone());
        // propositions are rewritten along an equation of them; `<==>`
        // would need propositional extensionality, which Core lacks
        if self.sort(from.node, from.ty)? == Sort::Prop
            && let Some(p) = proof
            && let t::Ty::Proof(prop) = self.d.ty(p.ty)
            && matches!(
                self.d.term(*prop).kind,
                t::ExprKind::LogicOp {
                    op: t::LogicOp::Iff,
                    ..
                }
            )
        {
            return unsupported(from.node, "a rewrite of a proposition along `<==>`");
        }
        let ty = self.logical_type(from.node, from.ty)?;
        let t = self.term(from, s)?;
        let u = self.term(to, s)?;
        let h = match proof {
            Some(p) => self.term(p, s)?,
            None => self.hole(from.node, t_::eq(ty.clone(), t.clone(), u.clone()), "", s)?,
        };
        // the two sides the same where the rewrite stands (a variable the
        // arm of a `match` has made its constructor): nothing to move
        if t == u {
            return self.logic_stmts(rest, tail, Some(goal), s);
        }
        let n = s.binders.len() as u32;
        let [goal_c, t_c, u_c, ty_c, h_c] = [goal, &t, &u, &ty, &h].map(|x| close_binders(x, n));
        let unsupported_form = || unsupported(from.node, "a rewrite in a proposition of this form");
        // `P` with `t` replaced by `u`, closed
        let replaced = |p: &c::TmTree| {
            super::search::abstract_term(p, &t_c, 0)
                .map(|open| super::holes::instantiate(&open, &u_c))
        };
        // Each proof in scope whose proposition mentions `t` is moved along
        // `h` and bound again, so that facts are compared rewritten too:
        // `let x : P[u/t] := Eq.rec .. x h` (`logic.rewrite.compare`).
        let mut rebound = vec![];
        let mut seen = vec![];
        for b in s.binders.iter().rev().flatten() {
            if seen.contains(b) {
                continue;
            }
            seen.push(*b);
            let l = self.binder_local(from.node, *b)?;
            let t::Ty::Proof(prop) = self.d.ty(l.ty) else {
                continue;
            };
            rebound.push((*b, *prop));
        }
        let mut lets = vec![];
        for (x, prop) in rebound {
            let p = match s.rewritten.iter().rev().find(|(l, ..)| *l == x) {
                // already rewritten: its proposition at the depth it was bound
                Some((_, depth, p)) => super::holes::shift(p, n - *depth as u32),
                None => self.term(self.d.term(prop), s)?,
            };
            let p = close_binders(&p, n);
            if !super::search::occurs(&t_c, &p) {
                continue;
            }
            let (Some(body), Some(at_u)) =
                (super::search::abstract_term(&p, &t_c, 1), replaced(&p))
            else {
                return unsupported_form();
            };
            let Some(proof) = s.local_at(x) else {
                continue;
            };
            let moved =
                super::search::forward(&ty_c, &t_c, &u_c, &h_c, body, close_binders(&proof, n));
            let (Some(ty), Some(value)) = (open_binders(&at_u, n, 0), open_binders(&moved, n, 0))
            else {
                return unsupported_form();
            };
            lets.push((x, ty, value));
        }
        // the goal at `u`, which the rest proves
        let Some(at_u) = replaced(&goal_c).and_then(|g| open_binders(&g, n, 0)) else {
            return unsupported_form();
        };
        let p = self.rebound(&lets, 0, &at_u, rest, tail, s)?;
        let Some(body) = super::search::abstract_term(&goal_c, &t_c, 1) else {
            return unsupported_form();
        };
        let moved = super::search::transport(&ty_c, &t_c, &u_c, &h_c, body, close_binders(&p, n));
        match open_binders(&moved, n, 0) {
            Some(m) => Ok(m),
            None => unsupported_form(),
        }
    }

    /// `rest` under the proofs a rewrite binds again, from the `i`th: each
    /// a `let` over the ones before it, the goal shifted past them.
    fn rebound(
        &self,
        lets: &[(t::LocalId, c::TmTree, c::TmTree)],
        i: usize,
        goal: &c::TmTree,
        rest: &[t::Stmt],
        tail: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some((x, ty, value)) = lets.get(i) else {
            return self.logic_stmts(rest, tail, Some(goal), s);
        };
        let shifted = |t: &c::TmTree| super::holes::shift(t, i as u32);
        let goal = super::holes::shift(goal, 1);
        s.rewritten.push((*x, s.binders.len(), shifted(ty)));
        let body = s.under(Some(*x), |s| {
            self.rebound(lets, i + 1, &goal, rest, tail, s)
        });
        s.rewritten.pop();
        let body = body?;
        Ok(c::TmTree::LetE {
            ty: Box::new(shifted(ty)),
            value: Box::new(shifted(value)),
            body: Box::new(body),
        })
    }

    /// A `logic fn` as a definition of the kernel (`logic.fn`): its type
    /// the function type of its parameters' logical types, its value the
    /// abstraction of its body. A body elided (`..`) is the prelude's
    /// definition of the language item it declares (`attr(Lang)`); a
    /// recursive body needs the recursors of RFC 0031, not built yet.
    pub(super) fn logic_fn(&self, f: &t::FnDecl, names: &[String]) -> R<super::LogicDef> {
        self.logic_fn_parts(f, names, true, None)
    }

    /// A logic fn's type alone, which its callers' proofs are read at.
    pub(super) fn logic_fn_type(&self, f: &t::FnDecl, names: &[String]) -> R<c::TmTree> {
        Ok(self.logic_fn_parts(f, names, false, None)?.ty)
    }

    /// A logic fn's type and value; for `member` (a trait's logical
    /// member, see [`Self::member_type`]) its type alone, over the
    /// trait's variables rather than binders.
    fn logic_fn_parts(
        &self,
        f: &t::FnDecl,
        names: &[String],
        with_body: bool,
        member: Option<&str>,
    ) -> R<super::LogicDef> {
        let node = self.d.node;
        if f.generic.iter().any(|(_, default)| default.is_some()) {
            return unsupported(node, "a logical parameter with a default in a logic fn");
        }
        let binders = match member {
            Some(_) => vec![],
            None => self.generic_binders(node, &f.type_params)?,
        };
        let new_scope = || {
            let mut s = Scope::new(&[], &[], names);
            s.interface = member.map(str::to_string);
            s
        };
        if !f.gives.is_empty() {
            return unsupported(node, "a logic fn with `gives`");
        }
        // The logical parameters first, then the parameters, each a binder
        // over those before it (`logic.fn`).
        let mut domains = vec![];
        let mut locals: Vec<t::LocalId> = vec![];
        // a struct's own model function reads the snapshot alone: its
        // implementation's indices, which the snapshot does not depend on,
        // are not its parameters (`types.logical.model.replace`)
        let own = self.env.own_model_fns.contains(self.d.path_of(self.d.path));
        for x in f
            .generic
            .iter()
            .filter(|_| !own)
            .map(|(x, _)| *x)
            .chain(f.params.iter().map(|q| q.local))
        {
            let l = self.binder_local(node, x)?;
            let mut scope = new_scope();
            // a proof parameter's type is its proposition
            let d = self.under_all(&locals, &mut scope, |s| match self.d.ty(l.ty) {
                t::Ty::Proof(_) => match self.entry_type(node, l.ty, s)? {
                    (Entry::Ty(r#type), false) => Ok(r#type),
                    _ => unsupported(node, "a logic fn taking a permission"),
                },
                // a run-time type's binder holds its model (`logic.capture`)
                _ => self.model_type(node, l.ty),
            })?;
            domains.push(d);
            locals.push(x);
        }
        // Each `needs` a proof binder after the parameters, its
        // proposition over them and the proofs before it (`fn.contract`).
        for n in &f.needs {
            let mut scope = new_scope();
            let (a, perm) =
                self.under_all(&locals, &mut scope, |s| self.entry_type(node, n.ty, s))?;
            let Entry::Ty(r#type) = a else {
                return unsupported(node, "a logic fn that needs a permission");
            };
            if perm {
                return unsupported(node, "a logic fn that needs a permission");
            }
            domains.push(r#type);
            locals.push(n.local);
        }
        // The result's type, over the parameters and proofs: a proof's
        // proposition (a lemma), or a logical type.
        let ret = match self.d.ty(f.ret) {
            t::Ty::Proof(_) => {
                let mut scope = new_scope();
                match self.under_all(&locals, &mut scope, |s| self.entry_type(node, f.ret, s))? {
                    (Entry::Ty(r#type), false) => r#type,
                    _ => return unsupported(node, "a logic fn returning a permission"),
                }
            }
            _ => self.logical_type(node, f.ret)?,
        };
        let ty = domains
            .iter()
            .rev()
            .fold(ret.clone(), |r, d| pi(d.clone(), r));
        let mut holes = vec![];
        let mut fuel = None;
        let value = match (&f.body, &f.attrs.lang) {
            _ if !with_body => t_::c("True", &[]),
            (None, Some(item)) => match logic_lang_item(item) {
                Some(name) => t_::c(name, &[]),
                None => return unsupported(node, "this language item in logic"),
            },
            (None, None) => return unsupported(node, "a logic fn without a body"),
            (Some(b), _) => {
                let mut scope = Scope::new(&[], &[], names);
                let params: Vec<_> = f.params.iter().map(|q| q.local).collect();
                // A measure: the body is the functional, under one more
                // binder, the recursion (`logic.fn.total`).
                let measure = match &f.decreases {
                    Some(m) if member.is_none() => {
                        if !binders.is_empty() {
                            return unsupported(node, "a generic logic fn with `#[decreases]`");
                        }
                        if self.sort(m.node, m.ty)? != Sort::Nat {
                            return unsupported(m.node, "a measure that is not a `Nat`");
                        }
                        let mut s = new_scope();
                        Some(self.under_all(&locals, &mut s, |s| self.term(m, s))?)
                    }
                    _ => None,
                };
                scope.this = Some(This {
                    path: self.d.path_of(self.d.path).to_string(),
                    params,
                    ret: ret.clone(),
                    locals: locals.clone(),
                    domains: domains.clone(),
                    logical: f.generic.len(),
                    fuel: measure.clone(),
                });
                scope.holes = Some(vec![]);
                // A lemma's proof is due at its proposition.
                let expect = matches!(self.d.ty(f.ret), t::Ty::Proof(_)).then_some(&ret);
                let lower_body = |s: &mut Scope| match &b.tail {
                    Some(tail) => self.logic_stmts(&b.stmts, tail, expect, s),
                    None => self.logic_block(b, s),
                };
                let mut body = self.under_all(&locals, &mut scope, |s| match measure {
                    Some(_) => s.under(None, lower_body),
                    None => lower_body(s),
                })?;
                // A `Nat` body of a fn returning `Int` is that `Int`.
                let body_ty = b.tail.as_ref().map(|t| t.ty).unwrap_or(b.ty);
                if self.sort(node, f.ret).ok() == Some(Sort::Int)
                    && self.sort(node, body_ty).ok() == Some(Sort::Nat)
                {
                    body = t_::int_of_nat(body);
                }
                holes = scope.holes.take().unwrap_or_default();
                if let Some(measure) = measure {
                    let shape = super::fuel::Fuel {
                        domains: domains.clone(),
                        ret: ret.clone(),
                        measure,
                        level: if expect.is_some() { 0 } else { 1 },
                    };
                    body = c::TmTree::Lam {
                        domain: Box::new(super::fuel::rec_domain(&shape)),
                        body: Box::new(body),
                    };
                    fuel = Some(shape);
                }
                domains.iter().rev().fold(body, |b, d| c::TmTree::Lam {
                    domain: Box::new(d.clone()),
                    body: Box::new(b),
                })
            }
        };
        // Over the generic binders, each named variable abstracted.
        let mut ty = ty;
        let mut value = value;
        for (x, domain) in binders.iter().rev() {
            let (Some(t), Some(v)) = (
                super::search::abstract_var(&ty, x, 0),
                super::search::abstract_var(&value, x, 0),
            ) else {
                return unsupported(node, "a generic logic fn with this body");
            };
            ty = pi(domain.clone(), t);
            value = c::TmTree::Lam {
                domain: Box::new(domain.clone()),
                body: Box::new(v),
            };
        }
        Ok(super::LogicDef {
            ty,
            value,
            holes,
            fuel,
            elided: with_body && f.body.is_none(),
        })
    }

    fn under_all<T>(
        &self,
        xs: &[t::LocalId],
        s: &mut Scope,
        f: impl FnOnce(&mut Scope) -> R<T>,
    ) -> R<T> {
        match xs.split_first() {
            None => f(s),
            Some((x, rest)) => s.under(Some(*x), |s| self.under_all(rest, s, f)),
        }
    }

    fn binder_local(&self, node: t::NodeId, x: t::LocalId) -> R<t::LocalDecl> {
        // A quantified proof field introduces its own locals after the
        // indices and sibling fields of the declaring struct.
        let locals = match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => &f.locals,
            t::DeclKind::Struct(s) => &s.locals,
            _ => return unsupported(node, "a quantifier outside a function or struct"),
        };
        match locals.get(x.0 as usize) {
            Some(l) => Ok(l.clone()),
            None => unsupported(node, "a binder this declaration does not declare"),
        }
    }

    /// The type of a captured permission snapshot. Local reads do not
    /// carry index terms, so instantiate the declaration at the binding.
    /// A comparison transfers no authority (types.logical.snapshot.perm).
    fn record_snapshot_type(&self, a: &t::Expr, s: &mut Scope) -> R<(&c::PermRecord, c::TmTree)> {
        let t::ExprKind::Snap(place) = &a.kind else {
            return unsupported(a.node, "a bare permission as a logical operand");
        };
        self.record_place_type(place, s)
    }

    /// Only the saved description can be projected. Ownership of the
    /// child remains with the parent until its checked open step.
    fn record_field(
        &self,
        e: &t::Expr,
        base: &t::Expr,
        field: &str,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let f = if self.record_ty(e.ty) {
            super::steps::saved_name(field)
        } else if matches!(self.d.ty(e.ty), t::Ty::Proof(_))
            && let t::Ty::Adt { path, .. } = self.d.ty(base.ty)
            && let Some(r) = self.env.records.get(self.d.path_of(*path))
            && let evidence = super::steps::evidence_name(field)
            && r.fields.iter().any(|(f, _)| *f == evidence)
        {
            evidence
        } else {
            field.to_string()
        };
        Ok(c::TmTree::Field {
            t: Box::new(self.snapshot(base, s)?),
            f,
        })
    }

    fn record_place_type(&self, place: &t::Expr, s: &mut Scope) -> R<(&c::PermRecord, c::TmTree)> {
        if let t::ExprKind::Field { base, field } = &place.kind {
            let (_, shape) = self.record_place_type(base, s)?;
            let saved = super::steps::saved_name(field);
            if let c::TmTree::ShapeTy {
                s: c::ShapeTree::Record { fields, .. },
            } = shape
                && let Some((_, c::ShapeTree::Scalar { r#type })) =
                    fields.into_iter().find(|(x, _)| x == &saved)
                && let c::TmTree::ShapeTy {
                    s: c::ShapeTree::Record { name, .. },
                } = &*r#type
                && let Some(inner) = self.env.records.get(name)
            {
                return Ok((inner, *r#type));
            }
            return unsupported(place.node, "a field without a permission snapshot");
        }
        let (t::ExprKind::Local(x), t::DeclKind::Fn(f)) = (&place.kind, &self.d.kind) else {
            return unsupported(place.node, "a nonlocal permission snapshot");
        };
        let ty = f.locals[x.0 as usize].ty;
        let (Entry::Perm { name, indices }, true) = self.entry_type(place.node, ty, s)? else {
            return unsupported(place.node, "a non-record permission snapshot");
        };
        let (Some(r), Some(shape)) = (
            self.env.records.get(&name),
            self.env.record_snapshots.get(&name),
        ) else {
            return unsupported(place.node, "a permission without a record declaration");
        };
        let args = r
            .indices
            .iter()
            .map(|(x, _)| x.clone())
            .zip(indices)
            .collect::<Vec<_>>();
        Ok((r, super::holes::subst_under(shape, &args)))
    }

    fn logic_op(
        &self,
        e: &t::Expr,
        op: t::LogicOp,
        args: &[t::Expr],
        s: &mut Scope,
    ) -> R<c::TmTree> {
        use t::LogicOp as O;
        let node = e.node;
        if matches!(op, O::Eq | O::StrictEq | O::Ne | O::StrictNe)
            && let [a, b] = args
            && self.record_ty(a.ty)
            && self.record_ty(b.ty)
        {
            // Core checks both terms at the first operand's shape.
            let (record, ty) = self.record_snapshot_type(a, s)?;
            let p = record_equality(record, ty, self.term(a, s)?, self.term(b, s)?);
            return Ok(if matches!(op, O::Ne | O::StrictNe) {
                t_::not_prop(p)
            } else {
                p
            });
        }
        let sorts = args
            .iter()
            .map(|a| self.sort(a.node, a.ty))
            .collect::<R<Vec<_>>>()?;
        // The sort the operands meet at: `Int` when one of them is.
        let common = if sorts.contains(&Sort::Int) {
            Sort::Int
        } else {
            *sorts.first().unwrap_or(&Sort::Prop)
        };
        let at = |s: &mut Scope, i: usize, to: Sort| -> R<c::TmTree> {
            let t = self.term(&args[i], s)?;
            match (sorts[i], to) {
                (a, b) if a == b => Ok(t),
                // two values of declared types, the same as the typer
                // checked; the kernel checks the term
                (Sort::Other(_), Sort::Other(_)) => Ok(t),
                (Sort::Nat, Sort::Int) => Ok(t_::int_of_nat(t)),
                _ => unsupported(args[i].node, "an operand of this type"),
            }
        };
        let two = |s: &mut Scope, to: Sort| -> R<(c::TmTree, c::TmTree)> {
            if args.len() != 2 {
                return unsupported(node, "an operator with this many operands");
            }
            Ok((at(s, 0, to)?, at(s, 1, to)?))
        };
        let result = self.sort(node, e.ty)?;
        // `Int` sums and differences of `Nat` operands keep the normal form
        // `Int.subNatNat p n`, `p` the `Nat` added and `n` the `Nat`
        // subtracted: `a - b - c` is `Int.subNatNat a (b + c)`, equal as an
        // `Int` to `(a - b) - c`, so that its sign is the order `n <= p` on
        // `Nat` (`logic.int`).
        let nat_parts = |t: c::TmTree| -> (c::TmTree, c::TmTree) {
            match t {
                c::TmTree::App { f, a: n } => match *f {
                    c::TmTree::App { a: p, .. } => (*p, *n),
                    _ => unreachable!("a normal form is `Int.subNatNat p n`"),
                },
                _ => unreachable!("a normal form is `Int.subNatNat p n`"),
            }
        };
        if result == Sort::Int && matches!(op, O::Add | O::Sub) && args.len() == 2 {
            let (left, right) = (sorts[0], sorts[1]);
            if left == Sort::Int && self.nat_operand(&args[1]) && self.nat_form(&args[0]) {
                let (p, n) = nat_parts(at(s, 0, Sort::Int)?);
                let b = self.as_nat(&args[1], s)?;
                return Ok(match op {
                    O::Add => t_::nat_op("Int.subNatNat", t_::nat_op("Nat.add", p, b), n),
                    _ => t_::nat_op("Int.subNatNat", p, t_::nat_op("Nat.add", n, b)),
                });
            }
            if op == O::Add
                && self.nat_operand(&args[0])
                && right == Sort::Int
                && self.nat_form(&args[1])
            {
                let a = self.as_nat(&args[0], s)?;
                let (p, n) = nat_parts(at(s, 1, Sort::Int)?);
                return Ok(t_::nat_op("Int.subNatNat", t_::nat_op("Nat.add", a, p), n));
            }
        }
        Ok(match op {
            O::Add | O::Mul => {
                let (a, b) = two(s, result)?;
                let name = match (op, result) {
                    (O::Add, Sort::Nat) => "Nat.add",
                    (O::Mul, Sort::Nat) => "Nat.mul",
                    (O::Add, Sort::Int) => "Int.add",
                    (O::Mul, Sort::Int) => "Int.mul",
                    _ => return unsupported(node, "arithmetic of this type"),
                };
                t_::nat_op(name, a, b)
            }
            O::Sub => {
                if result != Sort::Int {
                    return unsupported(node, "arithmetic of this type");
                }
                if sorts == [Sort::Nat, Sort::Nat] {
                    let (a, b) = two(s, Sort::Nat)?;
                    t_::nat_op("Int.subNatNat", a, b)
                } else {
                    let (a, b) = two(s, Sort::Int)?;
                    t_::nat_op("Int.sub", a, b)
                }
            }
            O::Neg => {
                if result != Sort::Int || args.len() != 1 {
                    return unsupported(node, "arithmetic of this type");
                }
                t_::app(t_::c("Int.neg", &[]), at(s, 0, Sort::Int)?)
            }
            // `Nat` division is the prelude's, total (`n / 0` is `0`); `Int`
            // division rounds toward zero and the remainder has the
            // dividend's sign (`ops.int.div`).
            O::Div | O::Rem => {
                let (a, b) = two(s, result)?;
                let name = match (op, result) {
                    (O::Div, Sort::Nat) => "Nat.div",
                    (O::Rem, Sort::Nat) => "Nat.mod",
                    (O::Div, Sort::Int) => "Int.tdiv",
                    (O::Rem, Sort::Int) => "Int.tmod",
                    _ => return unsupported(node, "arithmetic of this type"),
                };
                t_::nat_op(name, a, b)
            }
            O::Lt | O::Le | O::Gt | O::Ge => {
                let (a, b) = two(s, common)?;
                let (a, b) = if matches!(op, O::Gt | O::Ge) {
                    (b, a)
                } else {
                    (a, b)
                };
                let strict = matches!(op, O::Lt | O::Gt);
                match (common, strict) {
                    (Sort::Nat, true) => t_::nat_lt(a, b),
                    (Sort::Nat, false) => t_::nat_le(a, b),
                    (Sort::Int, true) => t_::nat_op("Int.lt", a, b),
                    (Sort::Int, false) => t_::nat_op("Int.le", a, b),
                    _ => return unsupported(node, "an order on this type"),
                }
            }
            O::Eq | O::StrictEq | O::Ne | O::StrictNe => {
                let (a, b) = two(s, common)?;
                let ty = match common {
                    Sort::Other(ty) => self.logical_type(node, ty)?,
                    s => sort_type(s),
                };
                let p = t_::eq(ty, a, b);
                if matches!(op, O::Ne | O::StrictNe) {
                    t_::not_prop(p)
                } else {
                    p
                }
            }
            // On `bool` values, the prelude's `Bool` operations.
            O::And | O::Or if result == Sort::Bool => {
                let (a, b) = two(s, Sort::Bool)?;
                t_::nat_op(if op == O::And { "Bool.and" } else { "Bool.or" }, a, b)
            }
            O::And | O::Or => {
                // The left side, or its negation for `||`, is a fact for
                // the proofs the right side leaves (`logic.and.fact`):
                // `a && b` is `And a (a -> b)` and `a || b` is
                // `Or a (!a -> b)` when `b` has holes, else plain.
                let holes = s.holes.as_ref().map(Vec::len);
                let (a, b) = two(s, Sort::Prop)?;
                let name = if op == O::And { "And" } else { "Or" };
                if s.holes.as_ref().map(Vec::len) == holes {
                    t_::apps(t_::c(name, &[]), [a, b])
                } else {
                    if let (Some(hs), Some(n)) = (&mut s.holes, holes) {
                        hs.truncate(n);
                    }
                    let b = s.under(None, |s| at(s, 1, Sort::Prop))?;
                    let fact = match op {
                        O::And => a.clone(),
                        _ => pi(a.clone(), t_::c("False", &[])),
                    };
                    t_::apps(t_::c(name, &[]), [a, pi(fact, b)])
                }
            }
            O::Not if result == Sort::Bool => {
                if args.len() != 1 {
                    return unsupported(node, "an operator with this many operands");
                }
                t_::app(t_::c("Bool.not", &[]), at(s, 0, Sort::Bool)?)
            }
            O::Not => {
                if args.len() != 1 {
                    return unsupported(node, "an operator with this many operands");
                }
                t_::not_prop(at(s, 0, Sort::Prop)?)
            }
            O::Implies => {
                if args.len() != 2 {
                    return unsupported(node, "an operator with this many operands");
                }
                let p = at(s, 0, Sort::Prop)?;
                let q = s.under(None, |s| at(s, 1, Sort::Prop))?;
                pi(p, q)
            }
            O::Iff => {
                if args.len() != 2 {
                    return unsupported(node, "an operator with this many operands");
                }
                let p = at(s, 0, Sort::Prop)?;
                let q = at(s, 1, Sort::Prop)?;
                let q_under = s.under(None, |s| at(s, 1, Sort::Prop))?;
                let p_under = s.under(None, |s| at(s, 0, Sort::Prop))?;
                t_::and_prop(pi(p, q_under), pi(q, p_under))
            }
            // On `Nat` the kernel's own; on `Int` the prelude's, on the
            // infinite two's complement bits (`ops.trait.logic`).
            O::BitAnd | O::BitOr | O::BitXor => {
                let (a, b) = two(s, result)?;
                let name = match (op, result) {
                    (O::BitAnd, Sort::Nat) => "Nat.land",
                    (O::BitOr, Sort::Nat) => "Nat.lor",
                    (O::BitXor, Sort::Nat) => "Nat.xor",
                    (O::BitAnd, Sort::Int) => "Int.land",
                    (O::BitOr, Sort::Int) => "Int.lor",
                    (O::BitXor, Sort::Int) => "Int.xor",
                    _ => return unsupported(node, "a bit operation of this type"),
                };
                t_::nat_op(name, a, b)
            }
            // The count is a `Nat`: `a << n` is `a * 2^n`, `a >> n` the
            // floor of `a / 2^n` (`Int.fdivNat` on `Int`).
            O::Shl | O::Shr => {
                if args.len() != 2 || sorts[1] != Sort::Nat {
                    return unsupported(node, "a shift with this count");
                }
                let (a, n) = (at(s, 0, result)?, at(s, 1, Sort::Nat)?);
                // `2^n` by the prelude's `pow2`, as the core states a
                // shift's result with it.
                let p = t_::pow2_of(n);
                match (op, result) {
                    (O::Shl, Sort::Nat) => t_::nat_op("Nat.mul", a, p),
                    (O::Shr, Sort::Nat) => t_::nat_op("Nat.div", a, p),
                    (O::Shl, Sort::Int) => {
                        t_::nat_op("Int.mul", a, t_::app(t_::c("Int.ofNat", &[]), p))
                    }
                    (O::Shr, Sort::Int) => t_::nat_op("Int.fdivNat", a, p),
                    _ => return unsupported(node, "a shift of this type"),
                }
            }
            O::Complement => {
                if result != Sort::Int || args.len() != 1 {
                    return unsupported(node, "a complement of this type");
                }
                t_::app(t_::c("Int.lnot", &[]), at(s, 0, Sort::Int)?)
            }
        })
    }
}

/// The prelude definition a logical language item is (`attr(Lang)`): the
/// logic fns std declares with an elided body.
fn logic_lang_item(item: &str) -> Option<&'static str> {
    Some(match item {
        "pow2" => "pow2",
        "shl" => "shl",
        "shr" => "shr",
        "int.to_nat" => "Int.toNat",
        _ => return None,
    })
}

/// The root permission a standard library path names (`perm.root`).
fn root_perm(path: &str) -> Option<c::RootPerm> {
    match path {
        "std::perm::Abort" => Some(c::RootPerm::Abort),
        "std::perm::Heap" => Some(c::RootPerm::Heap),
        "std::perm::Globals" => Some(c::RootPerm::Globals),
        _ => None,
    }
}

fn sort_type(s: Sort) -> c::TmTree {
    match s {
        Sort::Nat => t_::c("Nat", &[]),
        Sort::Int => t_::c("Int", &[]),
        Sort::Bool => t_::c("Bool", &[]),
        Sort::Prop => c::TmTree::Sort { u: 0 },
        Sort::Other(_) => unreachable!("a logical struct or enum is named by its path"),
    }
}

impl super::LogicalAdt {
    pub(super) fn of(name: &str, params: &[t::TyParam]) -> super::LogicalAdt {
        super::LogicalAdt {
            name: name.to_string(),
            params: params.iter().map(|p| p.name.clone()).collect(),
            ctors: vec![],
        }
    }
}

impl super::Env {
    /// The models of runtime structs and enums (`logic.model`): each
    /// declaration's constructors over its fields' models, and an
    /// inductive type for each. A declaration keeps none when a field's
    /// model does not lower, when its model is recursive (through any
    /// other models), or when the kernel type does not lower.
    pub(super) fn declare_models(&mut self, decls: &[t::TypedDecl]) {
        // The struct or enum declaring each path: a function may share
        // its name (`mod.names.struct`).
        let mut ctors = BTreeMap::new();
        let mut owners = vec![];
        // the models these declarations add; the others' are settled
        let new: BTreeSet<String> = decls
            .iter()
            .map(|d| d.path_of(d.path).to_string())
            .filter(|p| self.models.contains_key(p))
            .collect();
        for d in decls {
            let tys = Types { env: self, d };
            if let Some(Ok(cs)) = tys.model_ctors() {
                let path = d.path_of(d.path).to_string();
                ctors.insert(path.clone(), cs);
                owners.push((path, d));
            }
        }
        self.models
            .retain(|p, _| !new.contains(p) || ctors.contains_key(p));
        for (p, cs) in &ctors {
            if let Some(a) = self.models.get_mut(p) {
                a.ctors = cs.clone();
            }
        }
        // The models each one's fields name, then those that reach
        // themselves dropped, with any that name a dropped one.
        let names: BTreeMap<String, String> = self
            .models
            .iter()
            .map(|(p, a)| (a.name.clone(), p.clone()))
            .collect();
        let uses: BTreeMap<String, BTreeSet<String>> = self
            .models
            .iter()
            .map(|(p, a)| {
                let used = names
                    .iter()
                    .filter(|(n, _)| {
                        a.ctors
                            .iter()
                            .any(|(_, fs)| fs.iter().any(|(_, ty)| names_const(ty, n)))
                    })
                    .map(|(_, q)| q.clone())
                    .collect();
                (p.clone(), used)
            })
            .collect();
        let reaches = |from: &str, to: &str| {
            let mut seen = BTreeSet::new();
            let mut todo = vec![from.to_string()];
            while let Some(x) = todo.pop() {
                for y in uses.get(&x).into_iter().flatten() {
                    if y == to {
                        return true;
                    }
                    if seen.insert(y.clone()) {
                        todo.push(y.clone());
                    }
                }
            }
            false
        };
        let recursive: BTreeSet<String> = self
            .models
            .keys()
            .filter(|p| reaches(p, p))
            .cloned()
            .collect();
        let bad: BTreeSet<String> = self
            .models
            .keys()
            .filter(|p| recursive.contains(*p) || recursive.iter().any(|r| reaches(p, r)))
            .cloned()
            .collect();
        self.models
            .retain(|p, _| !new.contains(p) || !bad.contains(p));
        let mut inductives = vec![];
        for (path, d) in owners {
            let Some(a) = self.models.get(&path) else {
                continue;
            };
            let tys = Types { env: self, d };
            if let Ok(i) = tys.inductive_from(&a.name, &a.params, a.ctors.clone()) {
                inductives.push((path, i));
            }
        }
        self.models
            .retain(|p, _| !new.contains(p) || inductives.iter().any(|(q, _)| q == p));
        self.model_inductives
            .extend(inductives.into_iter().map(|(_, i)| i));
    }
}

impl Types<'_> {
    /// The constructors of the declaration if it is a logical struct or
    /// enum: `mk` for a struct, else each variant, with its fields' types.
    pub(super) fn logical_ctors(&self) -> Option<R<Vec<super::LogicalCtor>>> {
        let ctors: Vec<(&str, &[t::FieldDecl])> = match &self.d.kind {
            t::DeclKind::Struct(s) if s.logical => vec![("mk", &s.fields[..])],
            t::DeclKind::Enum(e) if e.logical => e
                .variants
                .iter()
                .map(|(v, fs)| (v.as_str(), &fs[..]))
                .collect(),
            _ => return None,
        };
        let node = self.d.node;
        Some(
            ctors
                .into_iter()
                .map(|(c, fs)| {
                    let fields = fs
                        .iter()
                        .map(|f| Ok((f.name.clone(), self.logical_type(node, f.ty)?)))
                        .collect::<R<Vec<_>>>()?;
                    Ok((c.to_string(), fields))
                })
                .collect(),
        )
    }

    /// The constructors of the model of the declaration if it is a
    /// runtime struct or enum (`logic.model`): `mk` for a struct, else each
    /// variant, with its fields' models' types.
    pub(super) fn model_ctors(&self) -> Option<R<Vec<super::LogicalCtor>>> {
        let ctors: Vec<(&str, &[t::FieldDecl])> = match &self.d.kind {
            t::DeclKind::Struct(s) if !s.logical => vec![("mk", &s.fields[..])],
            t::DeclKind::Enum(e) if !e.logical => e
                .variants
                .iter()
                .map(|(v, fs)| (v.as_str(), &fs[..]))
                .collect(),
            _ => return None,
        };
        let node = self.d.node;
        Some(
            ctors
                .into_iter()
                .map(|(c, fs)| {
                    let fields = fs
                        .iter()
                        .map(|f| Ok((f.name.clone(), self.model_type(node, f.ty)?)))
                        .collect::<R<Vec<_>>>()?;
                    Ok((c.to_string(), fields))
                })
                .collect(),
        )
    }

    /// The type of the model of a value of `ty` (`logic.model`): an
    /// integer's is `Nat` or `Int`, a `bool`'s `Bool`, a runtime struct's
    /// or enum's its model at the arguments' models, a type parameter's
    /// the parameter, a permission's `()`, and a logical type's itself.
    pub(super) fn model_type(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Float { .. } => self.snapshot_type(node, ty),
            t::Ty::Int(i) => Ok(t_::c(if self.int(*i).1 { "Int" } else { "Nat" }, &[])),
            t::Ty::Bool => Ok(t_::c("Bool", &[])),
            t::Ty::Char => Ok(t_::c("Nat", &[])),
            // as Core models it (`Kernel::model_of_ty`)
            t::Ty::Tuple(ts) if ts.is_empty() => Ok(t_::unit_ty()),
            // the list of the elements' models (`Kernel::model_of_ty`)
            t::Ty::Array { elem, .. } | t::Ty::Slice(elem) => {
                Ok(t_::list_ty(self.model_type(node, *elem)?))
            }
            // a permission carries no value (`Kernel::model_of_ty`)
            _ if self.perm_ty(ty) => Ok(t_::unit_ty()),
            _ => self.logical_type(node, ty),
        }
    }

    /// The own model type of the struct `path` at `args`: its model type
    /// with each type parameter's snapshot and model variables replaced
    /// by the argument's (`Kernel.modelOfTy`).
    fn own_model_type(&self, node: t::NodeId, path: &str, args: &[t::TyId]) -> R<c::TmTree> {
        let own = &self.env.own_models[path];
        let Some(d) = self.env.adts.0.iter().find(|d| d.name == path) else {
            return unsupported(node, "a struct's own model before its declaration");
        };
        let mut sigma = vec![];
        for (q, a) in d.type_params.iter().zip(args) {
            let [snapshot, model, _] = self.type_arg_terms(node, *a)?;
            sigma.push((q.name.clone(), snapshot));
            sigma.push((k::model_name(&q.name), model));
        }
        Ok(own.ty.subst(&sigma))
    }

    /// A type argument's snapshot type, model type and model function, as
    /// Core instantiates a type parameter's three variables
    /// (`Kernel.typeVarTerms`). A logic fn's own type parameter stands
    /// for its model: it is all three, its function the identity.
    fn type_arg_terms(&self, node: t::NodeId, a: t::TyId) -> R<[c::TmTree; 3]> {
        let var = |x: String| c::TmTree::Var { x };
        if let t::Ty::Param(n) = self.d.ty(a) {
            if self.logic_generic(n) {
                let id = c::TmTree::Lam {
                    domain: Box::new(var(n.clone())),
                    body: Box::new(c::TmTree::Bound { i: 0 }),
                };
                return Ok([var(n.clone()), var(n.clone()), id]);
            }
            return Ok([
                var(n.clone()),
                var(k::model_name(n)),
                var(k::model_fn_name(n)),
            ]);
        }
        let snapshot = self.snapshot_type(node, a)?;
        let model = self
            .model_type(node, a)
            .unwrap_or_else(|_| snapshot.clone());
        let f = c::TmTree::Lam {
            domain: Box::new(snapshot.clone()),
            body: Box::new(self.model_of(node, a, c::TmTree::Bound { i: 0 })?),
        };
        Ok([snapshot, model, f])
    }

    /// A logical struct or enum as an inductive type of the kernel
    /// (`core.decl.inductive`): one parameter in `Type` per type parameter,
    /// one constructor `T.c` per variant (`T.mk` for a struct) taking the
    /// parameters, then one argument per field, in order.
    pub(super) fn inductive(&self, name: &str) -> R<proverb_core::proof_kernel::Inductive> {
        let ctors = self.logical_ctors().expect("a logical struct or enum")?;
        let params = &self.env.logical_adts[name].params;
        self.inductive_from(name, params, ctors)
    }
}

/// An array's length as a term (`Kernel.lenTm`).
pub(super) fn len_tm(len: &t::LenKey) -> c::TmTree {
    match len {
        t::LenKey::Lit(n) => t_::nat(u128::from(*n)),
        t::LenKey::Param(x) => c::TmTree::Var { x: x.clone() },
    }
}

/// An arm of a `match` in logic with a pattern per column, a binder
/// position (`match_rows`).
#[derive(Clone)]
struct Row<'a> {
    cols: Vec<(usize, Option<&'a t::Pat>)>,
    arm: &'a t::Arm,
}

/// A pattern that tests its value's shape, beyond binding it or `_`.
fn tests_a_shape(p: &t::Pat) -> bool {
    !matches!(
        p.kind,
        t::PatKind::Wild | t::PatKind::Bind { sub: None, .. }
    )
}

/// A logical local, or a tuple component of one (`a.0` of a logic fn's
/// parameter `a: (Nat, Nat)`).
fn logical_place(e: &t::Expr, s: &Scope) -> bool {
    match &e.kind {
        t::ExprKind::Local(x) => s.binders.contains(&Some(*x)) || s.logical.contains(x),
        t::ExprKind::Field { base, .. } => logical_place(base, s),
        _ => false,
    }
}
