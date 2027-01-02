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

use super::fuel::{Fuel, Shape};
use super::props::{Recursion, Smaller};
use super::telescope::Telescope;
use super::used_params::{Known, Used};
use super::{R, Types, bug, cycles, sizes, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::{self as k, ExactAs};
use proverb_core::chapter13::layout;
use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::snaps::{Eliminator, eliminates};
use proverb_core::chapter13::tree as t_;
use proverb_core::shared::SharedTm;
use proverb_typed as t;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

/// The logical sorts a term of the logic has (chapter 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Sort {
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
    pub(super) opaque: &'s [(t::NodeId, t::OpaqueUse)],
    /// The run-time locals whose model a term may take: the parameters and
    /// the result of a signature; none in a body yet.
    pub modeled: &'s [t::LocalId],
    pub names: &'s [String],
    /// The named parts of a tuple result (`-> (r: T, o: bool)`), each the
    /// component of the result's snapshot.
    pub parts: Vec<(t::LocalId, c::TmTree)>,
    /// In a body, the parameters nothing has written yet: the checker's
    /// content of each is still its own variable, so a field of one is
    /// that variable's field (`core.check.place`).
    pub entry: Vec<t::LocalId>,
    binders: Vec<Option<t::LocalId>>,
    /// The binders among `binders` that stand for a tuple's components:
    /// snapshots, whose model a term takes as of a run-time local's
    /// (`types.tuple.dependent`), where a logic binder is a model already.
    components: Vec<t::LocalId>,
    /// In an explicit primitive proof the positive pointer width is
    /// abstracted over its predecessor. None selects the target width.
    pub(super) width_predecessor: Option<c::TmTree>,
    /// `logic.match.refine`: in an arm of a `match` on a logical variable,
    /// the variable, the depth of `binders` there and the arm's
    /// constructor at that depth.
    refined: Vec<(t::LocalId, usize, c::TmTree)>,
    /// In an arm that a measured fn's bound was carried into: the bound.
    bound: Option<Bound>,
    /// In a logic fn's body: the fn, for structural recursion
    /// (`logic.fn.total.nested`).
    this: Option<This>,
    recursive: bool,
    /// The induction hypotheses in scope, the innermost last.
    ih: Vec<Hypothesis>,
    /// In a body, the next id for a current value (`now i x`): the model
    /// of a local is its content where the term stands, which the
    /// checker's fill pass writes in.
    pub next_id: Option<u32>,
    /// In a logic fn's body, the holes its calls leave to the search
    /// (`elab.hole`); elsewhere `None`, and a call must be given its proof.
    pub holes: Option<Vec<super::holes::Hole>>,
    /// How many proofs the terms lowered so far leave to the search.
    asked: u32,
    proof_sites: Vec<super::ProofSite>,
    /// The holes that a strategy fills, and where it is written.
    pub(super) strategies: Vec<(u32, t::NodeId)>,
    /// What each name of the strategy being lowered gives, by its number
    /// (`super::strategy::name`).
    given: Vec<c::TmTree>,
    /// In a trait's logical member's signature, the trait: a call of one
    /// of its members at `Self` is that member's field of the interface
    /// (`core.check.trait`), named by [`field_var`].
    interface: Option<String>,
    /// What the term about to be lowered proves, where a proof is due and
    /// its proposition is the one expected there (a `match`, a block):
    /// taken by the next term lowered, so it reaches only that one.
    pub(super) goal: Option<c::TmTree>,
    /// Set where the proposition about to be lowered is to be decided
    /// (`logic.decide`): it and the parts that a decider reads get the marks
    /// of [`super::deciding`]. Like [`Self::goal`] it is taken by the next
    /// term lowered, which sets it again for each such part.
    deciding: bool,
    /// Set where [`Self::goal`] is a value's type, not a proposition: a
    /// logic fn's body that cannot finish (`match p {}` on `@False`) is
    /// due at the fn's result type.
    goal_is_type: bool,
    pub(super) openings: Vec<super::opening::Opening>,
    /// The proofs already bound in a record declaration. In particular
    /// an earlier bound can justify a projection in a later proposition.
    pub(super) field_proofs: Vec<(String, c::TmTree)>,
    /// In a statement only, implicit needs of logical calls outside
    /// binders. These must be checked even if unfolding removes the call.
    pub(super) prerequisites: Option<Vec<(u32, t::NodeId, c::TmTree)>>,
    /// In a body, the proposition each named proof was bound with, at
    /// the body's own depth: what the name proves is captured where it is
    /// written (`logic.capture`), so a later use does not read its values
    /// again where they may have moved.
    pub(super) stated: &'s [(t::TermId, c::TmTree)],
    /// The parameters of proofs by closure that no written type types:
    /// each local, the depth of `binders` its binder stands at, and its
    /// type, the domain of the proposition's binder, over the binders
    /// before it (`logic.prop.forall`).
    inferred: Vec<(t::LocalId, usize, c::TmTree)>,
    /// In a lemma that recurses on a proof (`logic.fn.total.prop`), the
    /// recursion and the smaller names in scope, the innermost last.
    recursion: Option<Recursion>,
    smaller: Vec<Smaller>,
    /// The first recursive call met that is on nothing smaller.
    not_smaller: Option<t::NodeId>,
}

/// The proofs a scope has left to the search at one point
/// ([`Scope::proofs`]).
struct Proofs {
    asked: u32,
    holes: usize,
    next_id: Option<u32>,
    prerequisites: usize,
    strategies: usize,
}

/// The short name of the logic fn being defined, for a hole's message.
fn this_name(this: &Option<This>) -> String {
    let path = this.as_ref().map_or("", |t| t.path.as_str());
    path.rsplit("::").next().unwrap_or(path).to_string()
}

/// The induction hypothesis for one field in an arm of a `match` on a
/// parameter of the logic fn being lowered.
struct Hypothesis {
    field: t::LocalId,
    /// Its position in `binders`.
    at: usize,
    /// The parameter, by its place in [`This::params`].
    param: usize,
    /// Which of the fn's binders it takes, if any (see
    /// [`This::generalized`]).
    general: Option<Vec<usize>>,
    /// The parameters that a call must pass on as they are: the `match`es
    /// around this one took a constructor of each. None where the `match` is
    /// only part of the fn's value, which the hypothesis then is not.
    kept: Option<Vec<usize>>,
}

/// The `match`es on a parameter whose value is the fn's value, after only
/// proofs bound by `let`, each with the parameters the `match`es around it
/// are on. The recursor of such a `match` recurses on the whole fn. Any
/// other recurses on the `match` alone: in `1 + match xs { .. }` its
/// hypothesis for `rest` lacks the `1 +` that `f(rest)` has.
fn whole_matches(
    d: &t::TypedDecl,
    body: &t::Block,
    params: &[t::LocalId],
) -> Vec<(t::NodeId, Vec<usize>)> {
    fn block(d: &t::TypedDecl, b: &t::Block, params: &[t::LocalId], on: &[usize], out: &mut Whole) {
        let only_proofs = b.stmts.iter().all(|st| match st {
            t::Stmt::Let {
                init: Some(init),
                els: None,
                ..
            } => matches!(d.ty(init.ty), t::Ty::Proof(_)),
            _ => false,
        });
        if only_proofs && let Some(tail) = &b.tail {
            expr(d, tail, params, on, out);
        }
    }
    fn expr(d: &t::TypedDecl, e: &t::Expr, params: &[t::LocalId], on: &[usize], out: &mut Whole) {
        match &e.kind {
            t::ExprKind::Block(b) => block(d, b, params, on, out),
            t::ExprKind::Match { scrutinee, arms } => {
                let Some(p) =
                    named_local(scrutinee).and_then(|x| params.iter().position(|q| *q == x))
                else {
                    return;
                };
                out.push((e.node, on.to_vec()));
                let on: Vec<usize> = on.iter().copied().chain([p]).collect();
                for a in arms {
                    expr(d, &a.body, params, &on, out);
                }
            }
            _ => {}
        }
    }
    type Whole = Vec<(t::NodeId, Vec<usize>)>;
    let mut out = vec![];
    block(d, body, params, &[], &mut out);
    out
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
    /// The variables of its generic binders, which a recursion takes before
    /// `locals`.
    generics: Vec<String>,
    /// The logic fns that call each other, itself among them, by path: the
    /// binders after `locals` are a recursion for each, in this order
    /// (`logic.fn.total.group`). Empty where it is in no cycle.
    cycle: Vec<String>,
    /// Its [`whole_matches`]. None for a lemma: a hypothesis there is a
    /// proof, which Core checks against what it is used for.
    whole: Option<Vec<(t::NodeId, Vec<usize>)>>,
}

/// The pattern, if any, of each field of the constructor with this name and
/// these fields. `None` when the pattern is for another constructor.
type PatternParts<'a, 'p> = dyn Fn(&str, &[String]) -> Option<Vec<Option<&'p t::Pat>>> + 'a;

impl This {
    /// The parameters a recursive call by a hypothesis of the `match` at
    /// `node` must pass on, or None where it has no such hypothesis.
    fn kept(&self, node: t::NodeId) -> Option<Vec<usize>> {
        match &self.whole {
            None => Some(vec![]),
            Some(whole) => whole
                .iter()
                .find(|(n, _)| *n == node)
                .map(|(_, on)| on.clone()),
        }
    }

    /// The binders a `match` on parameter `p` takes into its motive
    /// (`logic.fn.total.nested`): the other parameters and the `needs`
    /// proofs, whose types may mention `p`, so a recursive call may pass
    /// any arguments for them. A parameter that an enclosing `match`
    /// refined is not one: the arm reads it as that `match`'s constructor
    /// and its fields, so the motive holds it there, and a recursive call
    /// through this `match`'s hypotheses passes it unchanged. Empty when
    /// there are none.
    fn generalized(&self, p: t::LocalId, s: &Scope) -> Vec<usize> {
        // A fn with a measure recurses through its recursion, never a
        // hypothesis, and the measure's bound is the fn's own binders.
        if self.fuel.is_some() {
            return vec![];
        }
        (self.logical..self.locals.len())
            .filter(|&j| self.locals[j] != p && !s.is_refined(self.locals[j]))
            .collect()
    }

    /// The fn's result type where the scope stands: `ret` at the current
    /// value of each of the fn's binders.
    fn ret_here(&self, s: &Scope) -> Option<c::TmTree> {
        let vals = self
            .locals
            .iter()
            .map(|x| s.local_at(*x))
            .collect::<Option<Vec<_>>>()?;
        Some(rebase(&self.ret, self.locals.len(), &vals))
    }

    /// The result's type at `value`, a recursive call. The recursion of a
    /// measure takes every binder of the fn; a hypothesis is that of its
    /// field, and takes the other binders when it is general.
    fn result_of(&self, value: &c::TmTree, s: &Scope) -> Option<c::TmTree> {
        let mut args = vec![];
        let mut head = value;
        while let c::TmTree::App { f, a } = head {
            args.push((**a).clone());
            head = f;
        }
        let c::TmTree::Bound { i } = head else {
            return None;
        };
        let mut args = args.into_iter().rev();
        let vals: Option<Vec<_>> = if self.fuel.is_some() {
            let args = args.skip(self.generics.len());
            Some(args.take(self.locals.len()).collect())
        } else {
            let at = s.binders.len() - 1 - *i as usize;
            let h = s.ih.iter().find(|h| h.at == at)?;
            (0..self.locals.len())
                .map(|j| {
                    if j == self.logical + h.param {
                        s.local_at(h.field)
                    } else if h.general.as_ref().is_some_and(|g| g.contains(&j)) {
                        args.next()
                    } else {
                        s.local_at(self.locals[j])
                    }
                })
                .collect()
        };
        Some(rebase(&self.ret, self.locals.len(), &vals?))
    }

    /// Whether the type of one of the binders `g`, or the result's,
    /// mentions binder `p`.
    fn depends_on(&self, p: t::LocalId, g: &[usize]) -> bool {
        let Some(at) = self.locals.iter().position(|x| *x == p) else {
            return true;
        };
        g.iter()
            .filter(|&&j| j > at)
            .any(|&j| mentions(&self.domains[j], (j - 1 - at) as u32))
            || mentions(&self.ret, (self.locals.len() - 1 - at) as u32)
    }
}

/// The bound of a fn with a measure in an arm of a `match`
/// (`logic.fn.total`): the measure as the arm reads the fn's binders, and
/// that it is at most the measure at the binders themselves, which is what
/// the recursion asks a call to be below.
#[derive(Clone)]
struct Bound {
    /// How many binders `measure` stands under.
    depth: usize,
    measure: c::TmTree,
    /// The binder of the proof, among the scope's.
    proof: usize,
}

/// What a `match` on a variable of the logic carries into its arms
/// (`logic.match.refine`), beside the value: the proofs whose propositions
/// mention the variable, and the bound of a fn with a measure. Each arm
/// takes them again, stated at its constructor. A `match` that is no proof
/// keeps only those that an arm uses: it is the same term as one written
/// where there are no such proofs.
#[derive(Default)]
struct Carried {
    /// The proofs, binders of the fn, with their types.
    proofs: Vec<(t::LocalId, c::TmTree)>,
    /// What the bound says, and its proof where the `match` stands.
    bound: Option<(c::TmTree, c::TmTree)>,
    /// What the motive binds, outermost first: the value, then `proofs`.
    /// Each a term where the `match` stands, closed by [`close_binders`].
    binds: Vec<c::TmTree>,
}

impl Carried {
    fn is_empty(&self) -> bool {
        self.proofs.is_empty() && self.bound.is_none()
    }

    /// `t`, a term under the scope's `n` binders, under the motive's binders
    /// so far, with each value they stand for replaced by its binder.
    fn under(&self, t: &c::TmTree, n: u32) -> Option<c::TmTree> {
        let last = self.binds.len() - 1;
        let t = super::binding::bind(close_binders(t, n), &|u| {
            let at = self.binds.iter().position(|b| b == u)?;
            Some((last - at) as u32)
        })?;
        open_binders(&t, n, self.binds.len() as u32)
    }

    /// The same, or None where `t` mentions none of them.
    fn changed(&self, t: &c::TmTree, n: u32) -> Option<c::TmTree> {
        let moved = super::holes::shift(t, self.binds.len() as u32);
        self.under(t, n).filter(|u| *u != moved)
    }

    /// The motive over a value of type `whole`, into `result`, which is
    /// under the binders of the value and the proofs.
    fn motive(&self, whole: &c::TmTree, result: c::TmTree) -> c::TmTree {
        let mut body = result;
        if let Some((says, _)) = &self.bound {
            body = pi(says.clone(), super::holes::shift(&body, 1));
        }
        for (_, ty) in self.proofs.iter().rev() {
            body = pi(ty.clone(), body);
        }
        c::TmTree::Lam {
            domain: Arc::new(whole.clone()),
            body: Arc::new(body),
        }
    }
}

/// `t` without the binder that stands under its `outer` outermost ones, each
/// a `fun` or a `Π`. `None` where `t` uses it.
fn without_binder(t: &c::TmTree, outer: usize) -> Option<c::TmTree> {
    let (domain, body, lambda) = match t {
        c::TmTree::Lam { domain, body } => (domain, body, true),
        c::TmTree::Pi { domain, body } => (domain, body, false),
        _ => return None,
    };
    if outer == 0 {
        return super::holes::unshift(body, 1);
    }
    let (domain, body) = (domain.clone(), Arc::new(without_binder(body, outer - 1)?));
    Some(match lambda {
        true => c::TmTree::Lam { domain, body },
        false => c::TmTree::Pi { domain, body },
    })
}

/// A minor premise of a `match` that carries proofs, without the `j`th of
/// them. Its hypotheses, which stand after its `fields`, take them too.
/// `None` where the arm uses it.
fn without_carried(
    minor: &c::TmTree,
    fields: usize,
    hypotheses: usize,
    j: usize,
) -> Option<c::TmTree> {
    let c::TmTree::Lam { domain, body } = minor else {
        return without_binder(minor, j);
    };
    let (domain, body) = match (fields, hypotheses) {
        (0, 0) => return without_binder(minor, j),
        (0, h) => (
            Arc::new(without_binder(domain, j)?),
            without_carried(body, 0, h - 1, j)?,
        ),
        (f, h) => (domain.clone(), without_carried(body, f - 1, h, j)?),
    };
    Some(c::TmTree::Lam {
        domain,
        body: Arc::new(body),
    })
}

/// Whether de Bruijn index `i` occurs free in `t`.
fn mentions(t: &c::TmTree, i: u32) -> bool {
    let hit = std::cell::Cell::new(false);
    super::holes::map_free(t, 0, &|j, d| {
        if j == i {
            hit.set(true);
        }
        c::TmTree::Bound { i: j + d }
    });
    hit.get()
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

/// The fn's own `n` binders, the outermost, under `depth` binders.
fn fn_binders(n: usize, depth: usize) -> Vec<c::TmTree> {
    (0..n)
        .map(|j| c::TmTree::Bound {
            i: (depth - 1 - j) as u32,
        })
        .collect()
}

/// A logical entry's type `ty`, a tree, put in the program's store `st`.
pub(super) fn entry_core(st: &mut proverb_store::terms::Store, ty: &c::TmTree) -> c::LogicalTy {
    c::LogicalTy::Ty {
        r#type: t_::id(st, ty),
    }
}

fn conjunction(props: &[c::TmTree]) -> c::TmTree {
    props
        .iter()
        .rev()
        .cloned()
        .reduce(|tail, head| t_::and_prop(head, tail))
        .expect("nonempty evidence tuple")
}

impl<'s> Scope<'s> {
    pub fn new(
        logical: &'s [t::LocalId],
        modeled: &'s [t::LocalId],
        names: &'s [String],
    ) -> Scope<'s> {
        Scope {
            logical,
            opaque: &[],
            modeled,
            names,
            parts: vec![],
            entry: vec![],
            binders: vec![],
            components: vec![],
            width_predecessor: None,
            refined: vec![],
            bound: None,
            this: None,
            recursive: false,
            ih: vec![],
            next_id: None,
            asked: 0,
            holes: None,
            proof_sites: vec![],
            strategies: vec![],
            given: vec![],
            interface: None,
            goal: None,
            deciding: false,
            goal_is_type: false,
            openings: vec![],
            field_proofs: vec![],
            prerequisites: None,
            stated: &[],
            inferred: vec![],
            recursion: None,
            smaller: vec![],
            not_smaller: None,
        }
    }

    /// A scope in a body, its current values numbered from `next_id`.
    pub fn in_body(logical: &'s [t::LocalId], names: &'s [String], next_id: u32) -> Scope<'s> {
        Scope {
            next_id: Some(next_id),
            ..Scope::new(logical, &[], names)
        }
    }

    /// The next free number, and the holes that strategies fill.
    pub fn numbered(self) -> (Option<u32>, Vec<(u32, t::NodeId)>) {
        (self.next_id, self.strategies)
    }

    /// The type of local `x` where no written type says it: its binder's.
    fn known_type(&self, x: t::LocalId) -> Option<c::TmTree> {
        let (_, depth, ty) = self.inferred.iter().rev().find(|(y, ..)| *y == x)?;
        Some(super::holes::shift(ty, (self.binders.len() - depth) as u32))
    }

    /// The binder of local `x` where a term stands.
    pub(super) fn local_at(&self, x: t::LocalId) -> Option<c::TmTree> {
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

    /// Whether an arm's constructor stands for `x` here
    /// (`logic.match.refine`), as [`Scope::local_at`] reads it.
    fn is_refined(&self, x: t::LocalId) -> bool {
        let i = self.binders.iter().rev().position(|b| *b == Some(x));
        self.refined
            .iter()
            .rev()
            .find(|(y, _, _)| *y == x)
            .is_some_and(|(_, depth, _)| i.is_none_or(|i| self.binders.len() - 1 - i < *depth))
    }

    /// Bind the components named `names` before a tuple component, the
    /// nearest last: a term reads component `j` of `n` as the bound
    /// variable `n - 1 - j` (`types.tuple.dependent`).
    pub(super) fn components(&mut self, names: &[Option<t::LocalId>]) {
        self.binders.extend_from_slice(names);
        self.components.extend(names.iter().flatten());
    }

    /// Whether `x` is a tuple's component bound here: a snapshot.
    fn is_component(&self, x: t::LocalId) -> bool {
        self.components.contains(&x) && self.binders.contains(&Some(x))
    }

    /// What the next term lowered proves.
    pub(super) fn set_goal(&mut self, goal: c::TmTree) {
        self.goal = Some(goal);
    }

    /// `f` under the binders `xs`.
    pub(super) fn under_each<T>(
        &mut self,
        xs: &[Option<t::LocalId>],
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let base = self.binders.len();
        self.binders.extend_from_slice(xs);
        let outer = std::mem::take(&mut self.openings);
        let r = f(self);
        self.openings = outer;
        self.binders.truncate(base);
        r
    }

    /// Stand under one more binder, of type `ty`, that `x` names. What it
    /// names proves is the binder's type, as no written type says it.
    /// [`Self::reset`] takes it off.
    pub(super) fn push_named(&mut self, x: Option<t::LocalId>, ty: &c::TmTree) {
        if let Some(x) = x {
            self.inferred.push((x, self.binders.len(), ty.clone()));
        }
        self.binders.push(x);
    }

    /// How many types and smaller names are in scope, for [`Self::reset`].
    pub(super) fn marks(&self) -> (usize, usize) {
        (self.inferred.len(), self.smaller.len())
    }

    /// Back to `base` binders and the marks taken there.
    pub(super) fn reset(&mut self, base: usize, (inferred, smaller): (usize, usize)) {
        self.binders.truncate(base);
        self.inferred.truncate(inferred);
        self.smaller.truncate(smaller);
    }

    pub(super) fn push_smaller(&mut self, m: Smaller) {
        self.smaller.push(m);
    }

    pub(super) fn smaller_named(&self, x: t::LocalId) -> Option<&Smaller> {
        self.smaller.iter().rev().find(|m| m.is(x))
    }

    pub(super) fn recursion(&self) -> Option<&Recursion> {
        self.recursion.as_ref()
    }

    pub(super) fn set_recursion(&mut self, r: Option<Recursion>) {
        self.recursion = r;
    }

    /// Remember where `value`, a proof written for the stated `prop`, comes
    /// from, for the error if it proves something else. A hole is its own.
    fn stated_proof(
        &mut self,
        e: &t::Expr,
        written: super::Written,
        prop: &c::TmTree,
        value: &c::TmTree,
    ) {
        if self.holes.is_some() && !matches!(e.kind, t::ExprKind::Hole) {
            self.proof_sites.push(super::ProofSite {
                node: e.node,
                written,
                prop: prop.clone(),
                proof: value.clone(),
            });
        }
    }

    /// How many binders stand around the term being read.
    pub(super) fn binder_count(&self) -> usize {
        self.binders.len()
    }

    /// Drop the components bound since there were `n` binders.
    pub(super) fn leave_components(&mut self, n: usize) {
        self.binders.truncate(n);
    }

    /// The proofs left to the search so far.
    fn proofs(&self) -> Proofs {
        Proofs {
            asked: self.asked,
            holes: self.holes.as_ref().map_or(0, Vec::len),
            next_id: self.next_id,
            prerequisites: self.prerequisites.as_ref().map_or(0, Vec::len),
            strategies: self.strategies.len(),
        }
    }

    /// Forgets the proofs left since `before`, with the terms that left
    /// them: a term is lowered again under a fact.
    fn drop_proofs_after(&mut self, before: Proofs) {
        self.asked = before.asked;
        self.next_id = before.next_id;
        self.strategies.truncate(before.strategies);
        if let Some(holes) = &mut self.holes {
            holes.truncate(before.holes);
        }
        if let Some(needs) = &mut self.prerequisites {
            needs.truncate(before.prerequisites);
        }
    }

    pub(super) fn under<T>(
        &mut self,
        b: Option<t::LocalId>,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        self.binders.push(b);
        let outer = std::mem::take(&mut self.openings);
        let r = f(self);
        self.openings = outer;
        self.binders.pop();
        r
    }
}

/// `if c { then } else { els }` of type `ty`, each branch under the fact of
/// what `c` is: `Bool.rec` into `c = b -> ty` at `c`, then `Eq.refl c`.
/// `then` and `els` stand under that fact, `ty` and `c` outside it. `level`
/// is 1 for values and 0 for proofs.
fn branch(
    ty: &c::TmTree,
    c: c::TmTree,
    level: proverb_core::proof_kernel::Level,
    then: c::TmTree,
    els: c::TmTree,
) -> c::TmTree {
    let bool_ = || t_::c("Bool", &[]);
    let motive = c::TmTree::Lam {
        domain: Arc::new(bool_()),
        body: Arc::new(pi(
            t_::eq(
                bool_(),
                super::holes::shift(&c, 1),
                c::TmTree::Bound { i: 0 },
            ),
            super::holes::shift(ty, 2),
        )),
    };
    let arm = |value: bool, body: c::TmTree| c::TmTree::Lam {
        domain: Arc::new(c::TmTree::IsBool {
            t: Arc::new(c.clone()),
            value,
        }),
        body: Arc::new(body),
    };
    let refl = t_::apps(t_::c("Eq.refl", &[1]), [bool_(), c.clone()]);
    let (els, then) = (arm(false, els), arm(true, then));
    t_::apps(
        t_::at_levels("Bool.rec", [level]),
        [motive, els, then, c, refl],
    )
}

/// The payload binders and the arm equation are the same for a
/// written match on a snapshot and a union's observation of its bytes.
/// The type of the values of a shape (`Shape.asType`): a scalar's type,
/// or the shape's own type.
pub(super) fn shape_type(s: c::ShapeTree) -> c::TmTree {
    match s {
        c::ShapeTree::Scalar { r#type } | c::ShapeTree::Proof { prop: r#type } => {
            Arc::unwrap_or_clone(r#type)
        }
        s => c::TmTree::ShapeTy { s: Arc::new(s) },
    }
}

/// The shape of the snapshot type `t`.
fn shape_of(t: c::TmTree) -> c::ShapeTree {
    match t {
        c::TmTree::ShapeTy { s } => Arc::unwrap_or_clone(s),
        t => c::ShapeTree::Scalar {
            r#type: Arc::new(t),
        },
    }
}

/// `s` with its variables replaced by `sub`'s terms, which stand outside it.
/// A part that becomes a snapshot type is that type's shape.
pub(super) fn fields_under(s: &c::ShapeTree, sub: &[(String, c::TmTree)]) -> c::ShapeTree {
    let at = |t: &c::TmTree| super::holes::subst_under(t, sub);
    match s {
        c::ShapeTree::Scalar { r#type } => shape_of(at(r#type)),
        c::ShapeTree::Proof { prop } => c::ShapeTree::Proof {
            prop: Arc::new(at(prop)),
        },
        c::ShapeTree::Record { name, fields } => {
            let mut out = Vec::with_capacity(fields.len());
            for (j, (f, s)) in fields.iter().enumerate() {
                // a field is under a binder for each one before it
                let moved: Vec<(String, c::TmTree)>;
                let sub = if j == 0 {
                    sub
                } else {
                    moved = (sub.iter())
                        .map(|(x, t)| (x.clone(), super::holes::shift(t, j as u32)))
                        .collect();
                    &moved
                };
                out.push((f.clone(), fields_under(s, sub)));
            }
            c::ShapeTree::Record {
                name: name.clone(),
                fields: out,
            }
        }
        c::ShapeTree::Named { name, args } => c::ShapeTree::Named {
            name: name.clone(),
            args: args.iter().map(at).collect(),
        },
    }
}

/// Adds the names of the variables that `s` mentions.
fn free_vars(s: &c::ShapeTree, out: &mut BTreeSet<String>) {
    let seen = std::cell::RefCell::new(out);
    s.any_var(&|x| {
        let mut seen = seen.borrow_mut();
        if !seen.contains(x) {
            seen.insert(x.to_string());
        }
        false
    });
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
pub(super) fn bool_eq(a: c::TmTree, b: c::TmTree) -> c::TmTree {
    let motive = c::TmTree::Lam {
        domain: Arc::new(t_::c("Bool", &[])),
        body: Arc::new(t_::c("Bool", &[])),
    };
    let not_b = t_::app(t_::c("Bool.not", &[]), b.clone());
    t_::apps(t_::c("Bool.rec", &[1]), [motive, not_b, b, a])
}

/// The name of the proof `id` of what a call in a statement needs.
pub(super) fn need(id: u32) -> String {
    format!("$need{id}")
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
    if n == 0 {
        return Some(t.clone());
    }
    let names: Vec<_> = (0..n).map(binder_var).collect();
    super::binding::bind(t.clone(), &|u| match u {
        c::TmTree::Var { x } => names
            .iter()
            .position(|name| name == x)
            .map(|i| i as u32 + extra),
        _ => None,
    })
}

fn pi(domain: c::TmTree, body: c::TmTree) -> c::TmTree {
    c::TmTree::Pi {
        domain: Arc::new(domain),
        body: Arc::new(body),
    }
}

/// The terms of a declaration's type arguments ([`Types::type_arg_terms`]).
/// One type is the argument of many calls, and of many types.
pub(super) type ArgumentTerms = RefCell<proverb_core::intern::FxMap<t::TyId, [c::TmTree; 8]>>;

impl Types<'_> {
    /// The type parameter whose bound meets a bound at `ty`: `ty` itself,
    /// or the parameter whose model `<a as Model>::M` is, since a bound
    /// `a: I` is over `a`'s model (`core.check.trait`).
    fn bound_param(&self, ty: t::TyId) -> Option<&str> {
        match self.d.ty(ty) {
            t::Ty::Param(a) => Some(a),
            _ => super::model_param(self.d, ty),
        }
    }

    /// The bounds of this logic fn or implementation on models of type
    /// parameters, as [`super::Env::logic_wheres`] lists them.
    fn own_wheres(&self) -> impl Iterator<Item = &t::WhereBound> {
        let wheres = match &self.d.kind {
            t::DeclKind::LogicFn(f) => &f.wheres[..],
            t::DeclKind::Impl(i) => &i.wheres,
            _ => &[],
        };
        wheres
            .iter()
            .filter(|w| super::model_param(self.d, w.ty).is_some())
    }

    /// For each bound `ModelOf<a>: tr` of the logic fn or implementation
    /// `path`, in order, `tr` and the proof parameter that holds its
    /// witness, or `None` where a bound of `a` already brings one (`T: Eq`
    /// has `ModelOf<T>: Equiv`): a trait has one witness at a model, so
    /// that every `==` there is the same relation.
    fn where_vars(&self, path: &str) -> Vec<(String, Option<String>)> {
        let Some(wheres) = self.env.logic_wheres.get(path) else {
            return vec![];
        };
        let bounds = |a: &str| {
            let generics = self.env.logic_generics.get(path);
            let own = generics.and_then(|gs| gs.iter().find(|g| g.name == a));
            own.map_or(&[][..], |g| &g.bounds[..])
        };
        wheres
            .iter()
            .enumerate()
            .map(|(n, (a, tr))| {
                let mut todo: Vec<&str> = bounds(a).iter().map(|(i, _)| i.as_str()).collect();
                let mut at = 0;
                let mut brought = wheres[..n].iter().any(|w| w.0 == *a && w.1 == *tr);
                while let Some(&i) = todo.get(at) {
                    at += 1;
                    brought |= self.env.interfaces.get(i).is_some_and(|f| {
                        f.wheres.iter().any(|w| {
                            w.r#trait == *tr
                                && w.args.is_empty()
                                && matches!(&w.at, c::TmTree::Var { x } if *x == f.params[0])
                        })
                    });
                    for s in self.env.simple_supers.get(i).into_iter().flatten() {
                        if !todo.contains(&s.as_str()) {
                            todo.push(s);
                        }
                    }
                }
                let var = k::dict_name(&k::model_name(a), &self.core_name(tr));
                (tr.clone(), (!brought).then_some(var))
            })
            .collect()
    }

    /// The proof parameters of this declaration for its bounds on models
    /// ([`Self::where_vars`]), each with its type: the trait's interface at
    /// the model and its supertraits' witnesses in scope.
    pub(super) fn where_binders(&self, node: t::NodeId) -> R<Vec<(String, c::TmTree)>> {
        let vars = self.where_vars(self.d.path_of(self.d.path));
        let mut open = vec![];
        for (w, (tr, var)) in self.own_wheres().zip(vars) {
            let (Some(var), Some(iface)) = (var, self.env.interfaces.get(&tr)) else {
                continue;
            };
            let (args, _) = self.bound_witness(node, &w.bound, w.ty, None)?;
            open.push((
                var,
                t_::apps(
                    self.env.adt_const(&iface.name, &iface.name, &args, None),
                    args,
                ),
            ));
        }
        // each after those its type names: its supertraits' witnesses
        let mut out: Vec<(String, c::TmTree)> = vec![];
        while !open.is_empty() {
            let ready = open.iter().position(|(_, ty)| {
                let waits = |x: &str| open.iter().any(|(y, _)| y == x);
                !ty.any_var(&waits)
            });
            let Some(j) = ready else {
                return unsupported(node, "bounds on a model that need each other");
            };
            out.push(open.remove(j));
        }
        Ok(out)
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
                t::Ty::Int(_) | t::Ty::Char => Sort::Nat,
                t::Ty::Bool => Sort::Bool,
                t::Ty::Slice(_) | t::Ty::Array { .. } => Sort::Other(ty),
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
            t::Ty::Int(_) | t::Ty::Char => Sort::Nat,
            t::Ty::Bool => Sort::Bool,
            t::Ty::Prop => Sort::Prop,
            // a handle is read as the value it leads to (`types.static`)
            t::Ty::Static(u) => return self.sort(node, *u),
            // a raw pointer is read as itself (`mach.model`)
            t::Ty::Param(_) | t::Ty::Snap(_) | t::Ty::Arrow { .. } | t::Ty::Ptr(_) => {
                Sort::Other(ty)
            }
            t::Ty::Tuple(_) | t::Ty::Float { .. } | t::Ty::Array { .. } | t::Ty::Slice(_) => {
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
            // a run-time struct or enum without a model is seen by its
            // snapshot (`types.logical.snapshot`)
            t::Ty::Adt { path, .. }
                if {
                    let p = self.d.path_of(*path);
                    declared(&self.env.adts.0, p).is_some()
                        || declared(&self.env.adts.1, p).is_some()
                } =>
            {
                Sort::Other(ty)
            }
            _ => return unsupported(node, "a logical value of this type"),
        })
    }

    /// The sort of a value's model: a run-time integer's is `Nat` or `Int`,
    /// a `bool`'s `Bool` (`logic.model`).
    pub(super) fn model_sort(&self, node: t::NodeId, ty: t::TyId) -> R<Sort> {
        // A custom model can project a type argument's model, as
        // Ref<k, T> does. Compare the instantiated model, not the
        // nominal carrier or its runtime representation.
        let carrier = self.concrete_model(ty).unwrap_or(ty);
        if let t::Ty::Adt { path, args, .. } = self.d.ty(carrier)
            && self.env.own_models.contains_key(self.d.path_of(*path))
        {
            let model = self.own_model_type(node, self.d.path_of(*path), args)?;
            for sort in [Sort::Nat, Sort::Int, Sort::Bool, Sort::Prop] {
                if model == sort_type(sort) {
                    return Ok(sort);
                }
            }
        }
        Ok(match self.d.ty(ty) {
            t::Ty::Int(i) if self.int(*i).1 => Sort::Int,
            t::Ty::Int(_) | t::Ty::Char => Sort::Nat,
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

    /// Whether proofs see a value of the run-time struct or enum `path` by
    /// its snapshot: it has no model, as one that contains itself has none
    /// (`types.logical.model.structural`, `Kernel::model_of_ty`).
    fn seen_by_snapshot(&self, path: &str) -> bool {
        let env = self.env;
        !env.models.contains_key(path)
            && !env.own_models.contains_key(path)
            && !env.awaited.contains(path)
            && !env.logical_adts.contains_key(path)
            && !env.bound.contains_key(path)
            && (declared(&env.adts.0, path).is_some() || declared(&env.adts.1, path).is_some())
    }

    /// The run-time type whose snapshot a value of `ty` is in logic: `T` for
    /// `Snap<T>`, and the type itself for one seen by its snapshot.
    fn snapshot_of(&self, ty: t::TyId) -> Option<t::TyId> {
        let ty = self.concrete_model(ty).unwrap_or(ty);
        match self.d.ty(ty) {
            t::Ty::Snap(of) => Some(*of),
            t::Ty::Adt { path, .. } => self.seen_by_snapshot(self.d.path_of(*path)).then_some(ty),
            _ => None,
        }
    }

    /// Whether the fields of a value of `ty`, whose names logic reads at
    /// the types their declaration gives them, are snapshots.
    pub(super) fn holds_snapshots(&self, ty: t::TyId) -> bool {
        !matches!(self.d.ty(ty), t::Ty::Snap(_)) && self.snapshot_of(ty).is_some()
    }

    /// The Core type of a logical struct or enum at its arguments, or of a
    /// type parameter, named by its name.
    fn type_term(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        if let Some(x) = self.concrete_model(ty) {
            return self.model_type(node, x);
        }
        match self.d.ty(ty) {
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
                            r#type: Arc::new(self.model_type(node, *u)?),
                        })
                    })
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TmTree::ShapeTy {
                    s: Arc::new(t_::positional("()", parts)),
                })
            }
            t::Ty::Float { .. } => self.model_type(node, ty),
            t::Ty::Snap(u) => self.snapshot_type(node, *u),
            t::Ty::Array { .. } | t::Ty::Slice(_) => self.model_type(node, ty),
            t::Ty::Ptr(_) => self.snapshot_type(node, ty),
            t::Ty::Static(u) => self.type_term(node, *u),
            t::Ty::Arrow { .. } => self.arrow_component(node, ty, None),
            // `<a as I<..>>::N`: the variable Core gives the bound `a: I`
            // for it (`core.ty.assoc`).
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                let family = match args.first().map(|a| self.d.ty(*a)) {
                    // `ModelOf<a>`: in logic a type parameter stands for its
                    // model, as the kernel's model of it does
                    // (`core.check.trait`).
                    Some(t::Ty::Param(a)) if self.d.path_of(*r#trait) == super::MODEL => {
                        return Ok(c::TmTree::Var {
                            x: self.model_var(a),
                        });
                    }
                    // a bound's binding is the member at every index
                    Some(t::Ty::Param(a))
                        if self
                            .assoc_binding(a, self.d.path_of(*r#trait), &args[1..], name)
                            .is_some() =>
                    {
                        return self.assoc_term(
                            node,
                            a,
                            self.d.path_of(*r#trait),
                            &args[1..],
                            name,
                        );
                    }
                    Some(t::Ty::Param(a)) => {
                        self.assoc_term(node, a, self.d.path_of(*r#trait), &args[1..], name)?
                    }
                    Some(_) => self.bound_assoc(node, self.d.path_of(*r#trait), args, name)?,
                    None => {
                        return unsupported(node, "an associated type of a concrete type in logic");
                    }
                };
                // an indexed member (`Self::Inside<{k}>`) is a family applied
                // to its index terms (`gen.assoc`)
                Ok(t_::apps(family, self.index_tms(node, indices)?))
            }
            // a struct with its own model is seen as that model
            // (`types.logical.model.replace`)
            t::Ty::Adt { path, args, .. }
                if self.env.own_models.contains_key(self.d.path_of(*path)) =>
            {
                self.own_model_type(node, self.d.path_of(*path), args)
            }
            t::Ty::Adt { path, .. } if self.env.awaited.contains(self.d.path_of(*path)) => {
                unsupported(node, "a type before its model is made")
            }
            // a runtime struct whose indices are all of opaque logical
            // types (`Lifetime`) has a model that does not take them
            // (`types.logical.opaque`)
            // a run-time struct or enum without a model is seen by its
            // snapshot (`types.logical.snapshot`)
            t::Ty::Adt { path, .. } if self.seen_by_snapshot(self.d.path_of(*path)) => {
                self.snapshot_type(node, ty)
            }
            t::Ty::Adt { path, indices, .. }
                if !indices.is_empty() && !self.env.models.contains_key(self.d.path_of(*path)) =>
            {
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
                    return Ok(t_::apps(self.env.adt_const(core, core, &args, None), args));
                }
                let Some(adt) = self.adt(self.d.path_of(*path)) else {
                    return unsupported(node, "a logical value of this type");
                };
                let args = self.adt_args(node, self.d.path_of(*path), args)?;
                Ok(t_::apps(
                    self.env.adt_const(&adt.name, &adt.name, &args, None),
                    args,
                ))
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
    pub(super) fn adt_at(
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
        let args = self.adt_args(node, self.d.path_of(*path), args)?;
        Ok((&adt.name, adt, args))
    }

    /// The arguments of the inductive type of `path` at the type arguments
    /// `args`: a logical struct's or enum's are their models; a runtime
    /// one's model takes each one's model type, and before it the snapshot
    /// type where its fields use that (`Kernel.modelOfTy`).
    fn adt_args(&self, node: t::NodeId, path: &str, args: &[t::TyId]) -> R<Vec<c::TmTree>> {
        let logical = self.env.logical_adts.contains_key(path);
        let model = self.env.models.get(path);
        let mut out = vec![];
        for (i, &a) in args.iter().enumerate() {
            if let t::Ty::Const(n) = self.d.ty(a) {
                out.push(len_tm(n));
                continue;
            }
            if logical {
                out.push(self.model_type(node, a)?);
                continue;
            }
            // the typer writes a runtime type's model over its arguments'
            // models, `Option<ModelOf<u32>>` for `ModelOf<Option<u32>>`:
            // that argument is `u32`, whose snapshot type the model takes
            let a = match self.d.ty(a) {
                t::Ty::Assoc { r#trait, args, .. } if self.d.path_of(*r#trait) == super::MODEL => {
                    args.first().copied().unwrap_or(a)
                }
                _ => a,
            };
            if model.is_some_and(|m| m.snapshots.contains(&i)) {
                out.push(self.snapshot_type(node, a)?);
            }
            out.push(self.model_type(node, a)?);
        }
        Ok(out)
    }

    /// A constructor of a logical struct or enum applied to its fields
    /// (`core.decl.inductive`): the type's arguments first.
    fn construct(&self, e: &t::Expr, ctor: &str, fields: Vec<c::TmTree>) -> R<c::TmTree> {
        let (path, adt, args) = self.adt_at(e.node, e.ty)?;
        if !adt.ctors.iter().any(|(c, _)| c == ctor) {
            return unsupported(e.node, "this constructor in logic");
        }
        // a std type bound to Core's own by language item (`Asset C`) is
        // built with Core's constructor
        let head = self.env.bound.get(path).map_or(path, |n| n.as_str());
        Ok(t_::apps(
            self.env
                .adt_const(head, &format!("{head}.{ctor}"), &args, None),
            args.into_iter().chain(fields),
        ))
    }

    /// The fields written for the constructor `ctor` of the value `e`, each
    /// at its declared type, as a logic fn's arguments are at its
    /// parameters: a run-time place is its model (`logic.capture`), and a
    /// `Nat` where the field is an `Int` is that `Int`.
    fn ctor_fields(
        &self,
        e: &t::Expr,
        ctor: &str,
        fields: &[&t::Expr],
        s: &mut Scope,
    ) -> R<Vec<c::TmTree>> {
        let (_, adt, args) = self.adt_at(e.node, e.ty)?;
        let Some((_, decl)) = adt.ctors.iter().find(|(c, _)| c == ctor) else {
            return unsupported(e.node, "this constructor in logic");
        };
        let inst: Vec<(String, c::TmTree)> = adt.params.iter().cloned().zip(args).collect();
        let int = t_::c("Int", &[]);
        // A literal can name its fields in any order. Its proof holes
        // see the values of the preceding fields in declaration order.
        let mut prior: Vec<c::TmTree> = Vec::with_capacity(fields.len());
        let mut positions = None;
        for (i, (v, (_, ty))) in fields.iter().zip(decl).enumerate() {
            if adt.proofs.get(i) == Some(&true) {
                let by_name = positions.get_or_insert_with(|| field_positions(decl));
                let goal = map_siblings(
                    &super::holes::subst_under(ty, &inst),
                    by_name,
                    |j, depth| super::holes::shift(&prior[j], depth),
                );
                prior.push(self.proof_of(v, goal, s)?);
                continue;
            }
            let value = match &v.kind {
                t::ExprKind::Use { place, .. }
                    if !self.logical_value(v.ty) && !self.rooted_in_binder(place, s) =>
                {
                    self.model(v, s)?
                }
                _ => self.term(v, s)?,
            };
            prior.push(
                match ty.subst(&inst) == int && self.sort(v.node, v.ty)? == Sort::Nat {
                    true => t_::int_of_nat(value),
                    false => value,
                },
            );
        }
        Ok(prior)
    }

    /// A `match` in logic on a tuple, which has one shape: each name of the
    /// pattern is a component of the value. A proof proves the proposition
    /// due there of the tuple of those components, which is the value
    /// (`logic.match.refine`).
    #[allow(clippy::too_many_arguments)]
    fn tuple_match(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        parts: &[t::TyId],
        arms: &[t::Arm],
        goal: Option<c::TmTree>,
        deciding: bool,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(arm) = arms.first() else {
            return unsupported(e.node, "a `match` in logic that misses a case");
        };
        if arm.guard.is_some() || arm.name.is_some() {
            return unsupported(arm.pat.node, "a guarded or named arm on a tuple in logic");
        }
        let value = self.term(scrutinee, s)?;
        let ty = self.logical_type(scrutinee.node, scrutinee.ty)?;
        let c::TmTree::ShapeTy { s: shape } = &ty else {
            return unsupported(scrutinee.node, "a logical value of this type");
        };
        let component = |i: usize| c::TmTree::Field {
            t: Arc::new(value.clone()),
            f: i.to_string(),
        };
        // what the arm names, with the type and the value of each
        let named: Vec<(t::LocalId, c::TmTree, c::TmTree)> = match &arm.pat.kind {
            t::PatKind::Tuple(ps) if ps.len() == parts.len() => {
                let mut named = vec![];
                for (i, p) in ps.iter().enumerate() {
                    if let Some(x) = self.field_binder(p)? {
                        named.push((x, self.model_type(p.node, parts[i])?, component(i)));
                    }
                }
                named
            }
            t::PatKind::Wild => vec![],
            t::PatKind::Bind {
                local, sub: None, ..
            } => vec![(*local, ty.clone(), value.clone())],
            _ => return unsupported(arm.pat.node, "this pattern in logic"),
        };
        let rebuilt = c::TmTree::Record {
            s: shape.clone(),
            values: (0..parts.len()).map(component).collect(),
        };
        let depth = s.binders.len();
        let goal = match goal {
            Some(g) => {
                let n = depth as u32;
                let at = close_binders(&value, n);
                let body = super::trees::abstract_term(&close_binders(&g, n), &at, 0)
                    .and_then(|b| open_binders(&b, n, 1));
                let Some(body) = body else {
                    return unsupported(e.node, "a proof by `match` of a proposition of this form");
                };
                Some(super::holes::instantiate(&body, &rebuilt))
            }
            None => None,
        };
        let refined = named_local(scrutinee).filter(|x| s.local_at(*x).is_some());
        if let Some(x) = refined {
            s.refined.push((x, depth, rebuilt));
        }
        s.binders.extend(named.iter().map(|(x, ..)| Some(*x)));
        s.goal = goal.map(|g| super::holes::shift(&g, named.len() as u32));
        s.deciding = deciding;
        let body = self.term(&arm.body, s);
        s.binders.truncate(depth);
        if refined.is_some() {
            s.refined.pop();
        }
        let lets = named.into_iter().enumerate().rev();
        Ok(
            lets.fold(body?, |body, (k, (_, ty, value))| c::TmTree::LetE {
                ty: Arc::new(super::holes::shift(&ty, k as u32)),
                value: Arc::new(super::holes::shift(&value, k as u32)),
                body: Arc::new(body),
            }),
        )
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
        let deciding = std::mem::take(&mut s.deciding);
        let proves = matches!(self.d.ty(e.ty), t::Ty::Proof(_));
        if matches!(self.d.ty(scrutinee.ty), t::Ty::Proof(_)) {
            let proof = self.term(scrutinee, s)?;
            if let Some(prop) = self.taken_apart(scrutinee, &proof, s)? {
                return self.match_arms(e, scrutinee, proof, &prop, arms, goal, s);
            }
            if !arms.is_empty() {
                return unsupported(e.node, "a `match` on a proof of this proposition");
            }
        }
        // `match p {}` on a proof of `False`: what is due here, from it
        if arms.is_empty() && matches!(self.d.ty(scrutinee.ty), t::Ty::Proof(_)) {
            let proof = self.term(scrutinee, s)?;
            // only a proof of `False` has no ways to be proved
            // (`logic.prop.match.proof`, `ops.match.exhaustive`)
            let prop = self.proof_type(scrutinee, &proof, s)?;
            if super::trees::beta_head(prop) != t_::c("False", &[]) {
                return Err(super::Unsupported {
                    node: e.node,
                    construct:
                        "a `match` with no arms on a proof of a proposition other than `False`"
                            .into(),
                    internal: false,
                    file: None,
                    diagnostic: Some(super::SourceError {
                        file: self.d.file,
                        code: crate::codes::NOT_EXHAUSTIVE.0,
                        message: super::SourceMessage::Plain(
                            "a `match` with no arms needs a proof of `False`",
                        ),
                        help: "Give an arm for each way the proposition is proved.".into(),
                    }),
                });
            }
            // typed `!` where a proof is due: that proof
            let never = matches!(self.d.ty(e.ty), t::Ty::Never);
            let (ty, level) = match goal {
                Some(g) if proves => (g, 0),
                Some(g) if never && s.goal_is_type => (g, 1),
                Some(g) if never => (g, 0),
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
        if let Some(of) = self.snapshot_of(scrutinee.ty) {
            return self.snapshot_match(
                e,
                scrutinee,
                of,
                arms,
                proves.then_some(goal).flatten(),
                proves,
                s,
            );
        }
        if let t::Ty::Tuple(parts) = self.d.ty(scrutinee.ty)
            && !parts.is_empty()
        {
            return self.tuple_match(e, scrutinee, parts, arms, goal, deciding, s);
        }
        let (path, adt, args) = self.adt_at(scrutinee.node, scrutinee.ty)?;
        let inst: Vec<(String, c::TmTree)> = adt.params.iter().cloned().zip(args.clone()).collect();
        let whole = t_::apps(self.env.adt_const(path, path, &args, None), args.clone());
        // A `match` that proves: its proposition is the one due where it
        // stands, at each arm's constructor (`logic.match.refine`).
        // A `match` with no arms is typed `!`: its value is the one due
        // where it stands (`ops.match.exhaustive`).
        let never = matches!(self.d.ty(e.ty), t::Ty::Never);
        let result = match (proves, goal) {
            (true, Some(g)) => g,
            (true, None) => {
                return unsupported(
                    e.node,
                    "a proof by `match` whose proposition is not known here",
                );
            }
            (false, Some(g)) if never => g,
            (false, _) => self.logical_type(e.node, e.ty)?,
        };
        // A match on a parameter of the fn being defined, at its result
        // type, gives each recursive field bound by name its hypothesis.
        // For a fn whose result is a value, only a `match` in head position
        // does: its arms are the fn's body at its constructors, so a
        // hypothesis there is the fn at the field (`logic.fn.total.nested`).
        // the variable of the logic the scrutinee is: a local, or the model
        // of one that the logic holds as its model
        let scrutinee_local = match named_local(scrutinee) {
            Some(x) => Some(x),
            None => match &scrutinee.kind {
                t::ExprKind::Use { place, .. } => match &place.kind {
                    t::ExprKind::Model(inner) => named_local(inner).filter(|x| {
                        s.local_at(*x).is_some() && self.term(scrutinee, s).ok() == s.local_at(*x)
                    }),
                    _ => None,
                },
                t::ExprKind::Model(inner) => named_local(inner).filter(|x| {
                    s.local_at(*x).is_some() && self.term(scrutinee, s).ok() == s.local_at(*x)
                }),
                _ => None,
            },
        };
        let matched = match (scrutinee_local, &s.this) {
            (Some(x), Some(this))
                if this.ret_here(s).as_ref() == Some(&result) && !s.is_refined(x) =>
            {
                this.params.iter().position(|q| *q == x)
            }
            _ => None,
        };
        // only a `match` that is the fn's value recurses on the fn
        let kept = s.this.as_ref().and_then(|this| this.kept(e.node));
        let on_param = matched.filter(|_| kept.is_some());
        // Its motive takes the other parameters and the `needs` proofs
        // when there are any, so a recursive call may pass other arguments.
        // Only a recursive type, or a binder or result whose type mentions
        // the parameter, needs the generalized motive; otherwise it is
        // plain, so the fn unfolds to the match as written.
        let recursive = adt
            .ctors
            .iter()
            .any(|(_, fields)| adt.own_fields(fields) > 0);
        let general = match (on_param, &s.this) {
            (Some(p), Some(this)) => {
                let g = this.generalized(this.params[p], s);
                (!g.is_empty() && (recursive || this.depends_on(this.params[p], &g)))
                    .then_some((p, g))
            }
            _ => None,
        };
        // A scrutinee that is a variable of the logic (`logic.match.refine`).
        let refined = scrutinee_local.filter(|x| s.local_at(*x).is_some());
        let shapes_tested = |a: &t::Arm| match &a.pat.kind {
            t::PatKind::Variant { fields, .. } => fields.iter().any(tests_a_shape),
            t::PatKind::Struct { fields, .. } => fields.iter().any(|(_, p)| tests_a_shape(p)),
            _ => false,
        };
        // arms matched field by field are not refined, below
        let carried = match refined {
            Some(_) if general.is_none() && !arms.iter().any(shapes_tested) => {
                self.carried(scrutinee, s)?
            }
            _ => Carried::default(),
        };
        // A proof of a simple motive uses the scrutinee twice. Lower it
        // once, so both uses see exactly the same capture and proof slots.
        let subject = if proves && general.is_none() && carried.is_empty() {
            Some(self.term(scrutinee, s)?)
        } else {
            None
        };
        // A read of a run-time place is not a logical variable. Give
        // each written arm its equation, leaving the goal and earlier
        // facts alone (logic.match.refine).
        let read = subject
            .as_ref()
            .filter(|value| s.next_id.is_some() && refined.is_none() && super::reads_now(value));
        let mut motive = match &general {
            Some((p, g)) => self.general_motive(e.node, &whole, *p, g, s)?,
            None if let Some(value) = read => {
                // fun z => (value === z) -> goal
                let eq = t_::eq(
                    super::holes::shift(&whole, 1),
                    super::holes::shift(value, 1),
                    t_::bound(0),
                );
                t_::lam(whole.clone(), pi(eq, super::holes::shift(&result, 2)))
            }
            None if !carried.is_empty() => {
                let n = s.binders.len() as u32;
                let result = match proves {
                    true => carried.under(&result, n),
                    false => Some(super::holes::shift(&result, carried.binds.len() as u32)),
                };
                let Some(result) = result else {
                    return unsupported(e.node, "a proof by `match` of a proposition of this form");
                };
                carried.motive(&whole, result)
            }
            None if let Some(value) = &subject => {
                // the proposition at the scrutinee abstracted: each arm
                // proves it at its constructor
                let n = s.binders.len() as u32;
                let x = close_binders(value, n);
                let body = super::trees::abstract_term(&close_binders(&result, n), &x, 0)
                    .and_then(|b| open_binders(&b, n, 1));
                let Some(body) = body else {
                    return unsupported(e.node, "a proof by `match` of a proposition of this form");
                };
                c::TmTree::Lam {
                    domain: Arc::new(whole.clone()),
                    body: Arc::new(body),
                }
            }
            None => c::TmTree::Lam {
                domain: Arc::new(whole.clone()),
                body: Arc::new(result.clone()),
            },
        };
        // The binders of the fn that the motive takes.
        let takes: Vec<t::LocalId> = match (&general, &s.this) {
            (Some((_, g)), Some(this)) => g.iter().map(|&j| this.locals[j]).collect(),
            _ => carried.proofs.iter().map(|(x, _)| *x).collect(),
        };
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
            if shapes_tested(arm) {
                // the model of a local is refined where the arms can use it
                // (a hole); arms matched field by field are not, as they
                // were before such a scrutinee was refined at all
                if proves
                    || general.is_some()
                    || refined.is_some() && named_local(scrutinee).is_some()
                {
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
                let recursive = adt.own_fields(fields);
                s.binders
                    .extend(std::iter::repeat_n(None, fields.len() + recursive));
                let body = self.match_rows(e.node, rows, &result, outer, deciding, s);
                s.binders.truncate(outer);
                let mut minor = body?;
                for _ in 0..recursive {
                    minor = c::TmTree::Lam {
                        domain: Arc::new(result.clone()),
                        body: Arc::new(minor),
                    };
                }
                minors.push(bind_constructor_fields(fields, &inst, minor));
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
            let recursive = adt.own_fields(fields);
            let nf = fields.len();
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
            // what the arm proves, under the binders it takes, and the bound
            let mut general_goal = None;
            let mut bound = None;
            if general.is_some() || !carried.is_empty() || read.is_some() {
                let mut r = 0;
                for (j, (_, ty)) in fields.iter().enumerate() {
                    if adt.is_itself(ty) {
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
                    self.env
                        .adt_const(path, &format!("{path}.{ctor}"), &args, None),
                    args.iter()
                        .cloned()
                        .chain((0..nf).map(|j| c::TmTree::Bound {
                            i: (recursive + nf - 1 - j) as u32,
                        })),
                );
                let mut ty = at(nf + recursive, value);
                let takes = takes.iter().map(|x| Some(*x));
                for x in takes.chain(carried.bound.iter().map(|_| None)) {
                    let c::TmTree::Pi { domain, body } = ty else {
                        unreachable!("the motive takes each generalized binder");
                    };
                    if x.is_none() {
                        bound = Some(self.bound_in_arm(&domain, s, nf + recursive + taken.len()));
                    }
                    taken.push((x, Arc::unwrap_or_clone(domain)));
                    ty = Arc::unwrap_or_clone(body);
                }
                if read.is_some() {
                    let c::TmTree::Pi { domain, body } = ty else {
                        unreachable!("the motive takes the scrutinee equation");
                    };
                    taken.push((arm.name, Arc::unwrap_or_clone(domain)));
                    ty = Arc::unwrap_or_clone(body);
                }
                general_goal = Some(ty);
            } else if proves {
                let mut r = 0;
                for (j, (_, ty)) in fields.iter().enumerate() {
                    if adt.is_itself(ty) {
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
            all.extend(taken.iter().map(|(x, _)| *x));
            let base = s.binders.len();
            s.binders.extend(all.iter().copied());
            let ihs = s.ih.len();
            if let Some(param) = matched {
                let mut r = 0;
                for (j, (_, ty)) in fields.iter().enumerate() {
                    if !adt.is_itself(ty) {
                        continue;
                    }
                    if let Some(field) = binders[j] {
                        s.ih.push(Hypothesis {
                            field,
                            at: base + nf + r,
                            param,
                            general: general.as_ref().map(|(_, g)| g.clone()),
                            kept: kept.clone(),
                        });
                    }
                    r += 1;
                }
            }
            // The constructor at the fields, under `extra` more binders.
            let n = all.len() as u32;
            let ctor_at = |extra: u32| {
                t_::apps(
                    self.env
                        .adt_const(path, &format!("{path}.{ctor}"), &args, None),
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
            let body_at = |s: &mut Scope, goal: Option<c::TmTree>| {
                s.goal = goal;
                s.deciding = deciding;
                self.term(&arm.body, s)
            };
            let arm_body = |s: &mut Scope| match &arm.pat.kind {
                t::PatKind::Bind {
                    local, sub: None, ..
                } => {
                    // `x => body`: `x` is the constructor at the fields.
                    let value = ctor_at(0);
                    let ty = whole.clone();
                    s.under(Some(*local), |s| {
                        body_at(s, arm_goal.as_ref().map(|g| super::holes::shift(g, 1)))
                    })
                    .map(|body| c::TmTree::LetE {
                        ty: Arc::new(ty),
                        value: Arc::new(value),
                        body: Arc::new(body),
                    })
                }
                _ => match arm.name {
                    // `h: p =>` on a variable of the logic: in the arm the
                    // variable is the constructor, so `h` is reflexivity
                    // (`ops.match.named`)
                    Some(h) if refined.is_some() => {
                        let value = ctor_at(0);
                        let ty = self.equal(whole.clone(), value.clone(), value.clone());
                        let refl = self.refl(whole.clone(), value);
                        s.under(Some(h), |s| {
                            body_at(s, arm_goal.as_ref().map(|g| super::holes::shift(g, 1)))
                        })
                        .map(|body| c::TmTree::LetE {
                            ty: Arc::new(ty),
                            value: Arc::new(refl),
                            body: Arc::new(body),
                        })
                    }
                    Some(_) if read.is_some() => body_at(s, arm_goal.clone()),
                    Some(_) => unsupported(
                        arm.pat.node,
                        "a named arm in logic on something other than a variable",
                    ),
                    None => body_at(s, arm_goal.clone()),
                },
            };
            // `logic.match.refine`: a match on a logical variable checks
            // each arm with the variable replaced by the arm's constructor,
            // so a fact the arm states about it is stated at the
            // constructor.
            if let Some(x) = refined {
                s.refined.push((x, s.binders.len(), ctor_at(0)));
            }
            let outer_bound = s.bound.clone();
            if bound.is_some() {
                s.bound = bound;
            }
            let body = arm_body(s);
            s.bound = outer_bound;
            if refined.is_some() {
                s.refined.pop();
            }
            s.binders.truncate(s.binders.len() - all.len());
            s.ih.truncate(ihs);
            let mut minor = body?;
            for (_, domain) in taken.into_iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Arc::new(domain),
                    body: Arc::new(minor),
                };
            }
            for ty in ih_tys.into_iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Arc::new(ty),
                    body: Arc::new(minor),
                };
            }
            minors.push(bind_constructor_fields(fields, &inst, minor));
        }
        let mut rest = vec![];
        if let Some(value) = read {
            // At the original read the equation is reflexivity.
            rest.push(t_::apps(t_::c("Eq.refl", &[1]), [whole, value.clone()]));
        }
        let x = match subject {
            Some(value) => value,
            None => self.term(scrutinee, s)?,
        };
        // A generalized motive is applied to the parameters and proofs
        // where the match stands.
        for x in takes {
            match s.local_at(x) {
                Some(v) => rest.push(v),
                None => return unsupported(e.node, "a parameter out of scope"),
            }
        }
        let carries = !carried.is_empty();
        rest.extend(carried.bound.map(|(_, proof)| proof));
        if carries && !proves {
            for j in (0..rest.len()).rev() {
                let unused = minors
                    .iter()
                    .zip(&adt.ctors)
                    .map(|(minor, (_, fields))| {
                        let own = adt.own_fields(fields);
                        without_carried(minor, fields.len(), own, j)
                    })
                    .collect::<Option<Vec<_>>>();
                if let (Some(without), Some(m)) = (unused, without_binder(&motive, j + 1)) {
                    (minors, motive) = (without, m);
                    rest.remove(j);
                }
            }
        }
        // a proof's motive is into `Prop`, as is that of a `match` with no
        // arms where a proof is due
        let level = if proves || (never && !s.goal_is_type) {
            0.into()
        } else if never {
            1.into()
        } else {
            self.scoped_level(&self.logical_type(e.node, e.ty)?)
        };
        let mut by = Eliminator::Recursor;
        if adt.nested {
            // without the hypotheses, where no arm uses one
            let plain = minors.iter().zip(&adt.ctors).map(|(minor, (_, fields))| {
                (0..adt.own_fields(fields))
                    .try_fold(minor.clone(), |arm, _| without_binder(&arm, fields.len()))
            });
            match plain.collect::<Option<Vec<_>>>() {
                Some(plain) => (by, minors) = (Eliminator::Cases, plain),
                None => by = Eliminator::Induction,
            }
        }
        let cases = adt.eliminator(by, path, self.env.adt_levels(path, &args), level);
        Ok(t_::apps(
            cases,
            args.into_iter()
                .chain([motive])
                .chain(minors)
                .chain([x])
                .chain(rest),
        ))
    }

    /// A `match` on `proof`, a proof of the declared proposition `prop`
    /// (`logic.prop.match`).
    #[allow(clippy::too_many_arguments)]
    fn match_arms(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        proof: c::TmTree,
        prop: &c::TmTree,
        arms: &[t::Arm],
        goal: Option<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        for a in arms {
            if a.guard.is_some() || a.name.is_some() {
                return unsupported(a.pat.node, "a guard or a name on an arm that takes a proof");
            }
        }
        let proves = matches!(self.d.ty(e.ty), t::Ty::Proof(_) | t::Ty::Never);
        let is_false = t_::c("False", &[]);
        let due = match goal {
            Some(g) if proves && !s.goal_is_type => g,
            // no way to prove it: a value due here follows from `False`
            _ if arms.is_empty() => is_false.clone(),
            _ => {
                return unsupported(
                    e.node,
                    "a proof by `match` whose proposition is not known here",
                );
            }
        };
        let chosen = |name: &str| {
            arms.iter().find(|a| match &a.pat.kind {
                t::PatKind::Proof { arm, .. } => arm == name,
                t::PatKind::Wild | t::PatKind::Bind { sub: None, .. } => true,
                _ => false,
            })
        };
        let value = self.match_proof(
            e.node,
            scrutinee,
            proof,
            prop,
            &due,
            &mut |name| chosen(name).map(|a| &a.pat),
            &mut |name, due, s| {
                let arm = chosen(name).expect("an arm with a pattern");
                self.proof_of(&arm.body, due, s)
            },
            s,
        )?;
        if due != is_false || proves {
            return Ok(value);
        }
        let ty = self.logical_type(e.node, e.ty)?;
        Ok(t_::apps(t_::c("False.elim", &[1]), [ty, value]))
    }

    /// `e`, a proof due at `goal`.
    fn proof_of(&self, e: &t::Expr, goal: c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        self.logic_stmts(&[], e, Some(&goal), s)
    }

    /// Whether `e` is a `Nat`.
    pub(super) fn is_nat(&self, e: &t::Expr) -> R<bool> {
        Ok(self.sort(e.node, e.ty)? == Sort::Nat)
    }

    /// The proposition the type of the proof `e` states.
    pub(super) fn stated_proposition(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        match self.d.ty(e.ty) {
            t::Ty::Proof(p) if !matches!(self.d.term(*p).kind, t::ExprKind::Hole) => {
                self.stated_or_term(*p, s)
            }
            _ => unsupported(e.node, "a proof built where its proposition is not known"),
        }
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
        let deciding = std::mem::take(&mut s.deciding);
        if let Some(of) = self.snapshot_of(scrutinee.ty) {
            return self.snapshot_matches(e, scrutinee, of, pat, guard, deciding, s);
        }
        let ty = self.model_type(scrutinee.node, scrutinee.ty)?;
        let value = self.term(scrutinee, s)?;
        let prop = self.logical_type(e.node, e.ty)?;
        self.matched_prop(ty, value, pat, prop, s, &mut |s| match guard {
            Some(g) => {
                s.deciding = deciding;
                self.term(g, s)
            }
            None => Ok(t_::c("True", &[])),
        })
    }

    /// The proposition that `value`, a model of type `ty`, matches `pat`, and
    /// that `guard` holds, read where `pat`'s bindings are in scope
    /// (`logic.matches`).
    pub(super) fn matched_prop(
        &self,
        ty: c::TmTree,
        value: c::TmTree,
        pat: &t::Pat,
        prop: c::TmTree,
        s: &mut Scope,
        guard: &mut dyn FnMut(&mut Scope) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        let level = s.binders.len();
        let body = s.under(None, |s| self.shape_prop(level, pat, &prop, s, guard))?;
        Ok(c::TmTree::LetE {
            ty: Arc::new(ty),
            value: Arc::new(value),
            body: Arc::new(body),
        })
    }

    /// What a `match` on `scrutinee`, a variable of the logic, carries into
    /// its arms.
    fn carried(&self, scrutinee: &t::Expr, s: &mut Scope) -> R<Carried> {
        let value = self.term(scrutinee, s)?;
        let Some(this) = &s.this else {
            return Ok(Carried::default());
        };
        let own: Option<Vec<_>> = this.locals.iter().map(|x| s.local_at(*x)).collect();
        let Some(own) = own else {
            return Ok(Carried::default());
        };
        let depth = s.binders.len();
        let n = depth as u32;
        let mut out = Carried {
            binds: vec![close_binders(&value, n)],
            ..Carried::default()
        };
        for (j, x) in this.locals.iter().enumerate().skip(this.logical) {
            let ty = rebase(&this.domains[j], j, &own);
            if let Some(ty) = out.changed(&ty, n) {
                out.proofs.push((*x, ty));
                out.binds.push(close_binders(&own[j], n));
            }
        }
        if let Some(measure) = &this.fuel {
            let locals = this.locals.len();
            let whole = rebase(measure, locals, &fn_binders(locals, depth));
            let here = self.measure_here(measure, locals, s);
            if let Some(at) = out.changed(&here, n) {
                let whole_at = super::holes::shift(&whole, out.binds.len() as u32);
                let proof = match &s.bound {
                    Some(b) => c::TmTree::Bound {
                        i: (depth - 1 - b.proof) as u32,
                    },
                    None => t_::apps(t_::c("Nat.le.refl", &[]), [whole]),
                };
                out.bound = Some((t_::nat_le(at, whole_at), proof));
            }
        }
        Ok(out)
    }

    /// The fn's measure as the scope reads the fn's binders: at what the
    /// arms it stands in say they are, where the bound was carried there.
    fn measure_here(&self, measure: &c::TmTree, n: usize, s: &Scope) -> c::TmTree {
        let depth = s.binders.len();
        match &s.bound {
            Some(b) => super::holes::shift(&b.measure, (depth - b.depth) as u32),
            None => rebase(measure, n, &fn_binders(n, depth)),
        }
    }

    /// The bound an arm has from `says`, the type of its binder that takes
    /// it, `before` binders into the arm.
    fn bound_in_arm(&self, says: &c::TmTree, s: &Scope, before: usize) -> Bound {
        let depth = s.binders.len() + before;
        match super::trees::spine(says) {
            Some((_, _, args)) if args.len() == 2 => Bound {
                depth,
                measure: args[0].clone(),
                proof: depth,
            },
            _ => unreachable!("a bound is `_ <= _`"),
        }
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
            domain: Arc::new(whole.clone()),
            body: Arc::new(body),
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
                    ty: Arc::new(ty),
                    value: Arc::new(value),
                    body: Arc::new(body),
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
            t::PatKind::Variant { .. } | t::PatKind::Struct { .. }
                if self.holds_snapshots(p.ty) =>
            {
                let of = SnapshotCases {
                    node: p.node,
                    ty: p.ty,
                    column: level,
                    result: &|_| prop.clone(),
                    u: 1.into(),
                };
                self.snapshot_cases(
                    of,
                    &|ctor, names| ctor_parts(p, ctor, names),
                    s,
                    &mut |arm, s| match ctor_parts(p, arm.ctor, arm.names) {
                        None => Ok(t_::c("False", &[])),
                        Some(parts) => {
                            let parts: Vec<_> = (arm.columns.iter().zip(parts))
                                .filter_map(|(at, q)| Some(((*at)?, q?)))
                                .collect();
                            self.fields_prop(&parts, prop, s, rest)
                        }
                    },
                )
            }
            t::PatKind::Variant { .. } | t::PatKind::Struct { .. } => {
                let (path, adt, args) = self.adt_at(p.node, p.ty)?;
                let inst: Vec<(String, c::TmTree)> =
                    adt.params.iter().cloned().zip(args.clone()).collect();
                let whole = t_::apps(self.env.adt_const(path, path, &args, None), args.clone());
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
                    let recursive = adt.hypotheses(fields);
                    let base = s.binders.len();
                    s.binders
                        .extend(std::iter::repeat_n(None, fields.len() + recursive));
                    let body = match &parts {
                        None => Ok(t_::c("False", &[])),
                        Some(parts) => {
                            let parts: Vec<_> = (parts.iter().enumerate())
                                .filter_map(|(j, q)| Some((base + j, (*q)?)))
                                .collect();
                            self.fields_prop(&parts, prop, s, rest)
                        }
                    };
                    s.binders.truncate(base);
                    let mut minor = body?;
                    for _ in 0..recursive {
                        minor = c::TmTree::Lam {
                            domain: Arc::new(prop.clone()),
                            body: Arc::new(minor),
                        };
                    }
                    minors.push(bind_constructor_fields(fields, &inst, minor));
                }
                let motive = c::TmTree::Lam {
                    domain: Arc::new(whole),
                    body: Arc::new(prop.clone()),
                };
                let x = at(s, level);
                let cases = adt.eliminator(
                    adt.for_cases(),
                    path,
                    self.env.adt_levels(path, &args),
                    1.into(),
                );
                Ok(t_::apps(
                    cases,
                    args.into_iter().chain([motive]).chain(minors).chain([x]),
                ))
            }
            t::PatKind::Tuple(_)
            | t::PatKind::Slice { .. }
            | t::PatKind::Any { .. }
            | t::PatKind::Proof { .. } => {
                unsupported(p.node, "this pattern in `matches!` in logic")
            }
        }
    }

    /// The binders at the levels in `parts` have the shapes there, then
    /// `rest`.
    fn fields_prop(
        &self,
        parts: &[(usize, &t::Pat)],
        prop: &c::TmTree,
        s: &mut Scope,
        rest: &mut dyn FnMut(&mut Scope) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        match parts.split_first() {
            None => rest(s),
            Some(((at, q), more)) => self.shape_prop(*at, q, prop, s, &mut |s: &mut Scope<'_>| {
                self.fields_prop(more, prop, s, rest)
            }),
        }
    }

    /// The case analysis `of` of a binder that holds the snapshot of a value
    /// seen by it. The fields of a snapshot are snapshots and a pattern
    /// takes models, so each field that `parts` has a pattern for in some
    /// row is bound to its model around the arm. A field without one has
    /// no column.
    fn snapshot_cases<'p>(
        &self,
        of: SnapshotCases<'_>,
        parts: &PatternParts<'_, 'p>,
        s: &mut Scope,
        body: &mut dyn FnMut(SnapshotArm<'_>, &mut Scope) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        let shape = self.snapshot_shape(of.node, of.ty)?;
        let base = s.binders.len();
        let bound = |s: &Scope, level: usize| c::TmTree::Bound {
            i: (s.binders.len() - 1 - level) as u32,
        };
        // one arm: `value` gives a field's snapshot
        let mut arm = |ctor: &str,
                       names: &[String],
                       value: &dyn Fn(&Scope, usize) -> c::TmTree,
                       s: &mut Scope|
         -> R<c::TmTree> {
            let tested = parts(ctor, names).unwrap_or_default();
            let mut lets = vec![];
            let mut columns = vec![None; names.len()];
            for (j, q) in tested.iter().enumerate() {
                let Some(q) = q else { continue };
                let at = self.model_of(q.node, q.ty, value(s, j))?;
                lets.push((self.model_type(q.node, q.ty)?, at));
                columns[j] = Some(s.binders.len());
                s.binders.push(None);
            }
            let arm = SnapshotArm {
                ctor,
                names,
                columns: &columns,
            };
            let body = body(arm, s)?;
            Ok(
                (lets.into_iter().rev()).fold(body, |body, (ty, value)| c::TmTree::LetE {
                    ty: Arc::new(ty),
                    value: Arc::new(value),
                    body: Arc::new(body),
                }),
            )
        };
        if let Some(fields) = self.env.fields_of(&shape) {
            let names: Vec<String> = fields.into_iter().map(|(f, _)| f).collect();
            let value = |s: &Scope, j: usize| c::TmTree::Field {
                t: Arc::new(bound(s, of.column)),
                f: names[j].clone(),
            };
            let whole = arm("mk", &names, &value, s);
            s.binders.truncate(base);
            return whole;
        }
        let Some(variants) = self.env.variants_of(&shape) else {
            return unsupported(of.node, "a pattern of this type in logic");
        };
        let mut arms = Vec::with_capacity(variants.len());
        for (variant, fields) in &variants {
            s.binders.extend(std::iter::repeat_n(None, fields.len()));
            let names: Vec<String> = fields.iter().map(|(f, _)| f.clone()).collect();
            let value = |s: &Scope, j: usize| bound(s, base + j);
            let minor = arm(variant, &names, &value, s);
            s.binders.truncate(base);
            arms.push((fields.iter().rev()).fold(minor?, |body, (_, field)| {
                t_::lam(shape_type(field.clone()), body)
            }));
        }
        Ok(c::TmTree::Cases {
            t: Arc::new(bound(s, of.column)),
            r: Arc::new(t_::lam(shape_type(shape.clone()), (of.result)(base + 1))),
            u: of.u.clone(),
            s: Arc::new(shape),
            arms,
        })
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
        deciding: bool,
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
            s.deciding = deciding;
            let body = self.term(&first.arm.body, s);
            s.binders = saved;
            return body;
        };
        // A tuple column: its components, each the projection of the
        // column, are columns of their own, each typed under those before
        // it (`types.tuple.dependent`, `logic.match`).
        if let t::PatKind::Tuple(_) = &p.kind {
            return self.match_tuple_column(node, rows, pos, p, result, base, deciding, s);
        }
        if self.holds_snapshots(p.ty) {
            let mut patterns = vec![];
            for row in &rows {
                let Some((_, q)) = row.cols.iter().find(|(q, _)| *q == pos) else {
                    return unsupported(node, "this pattern in logic");
                };
                patterns.push(q.filter(|q| tests_a_shape(q)));
            }
            // a pattern some row has for each field, whose type it tells
            let tested = |ctor: &str, names: &[String]| {
                let mut all = (patterns.iter().flatten())
                    .filter_map(|q| ctor_parts(q, ctor, names))
                    .collect::<Vec<_>>()
                    .into_iter();
                let first = all.next()?;
                Some(all.fold(first, |known, row| {
                    known.into_iter().zip(row).map(|(p, q)| p.or(q)).collect()
                }))
            };
            let of = SnapshotCases {
                node,
                ty: p.ty,
                column: pos,
                result: &shifted,
                u: self.scoped_level(result),
            };
            return self.snapshot_cases(of, &tested, s, &mut |arm, s| {
                let mut cases = vec![];
                for (row, q) in rows.iter().zip(&patterns) {
                    let parts = match q {
                        None => vec![None; arm.names.len()],
                        Some(q) => match ctor_parts(q, arm.ctor, arm.names) {
                            Some(parts) => parts,
                            None => continue,
                        },
                    };
                    // a binding of the column keeps naming it
                    let mut cols = row.cols.clone();
                    if q.is_some() {
                        cols.retain(|(at, _)| *at != pos);
                    }
                    let fields = arm.columns.iter().zip(parts);
                    cols.extend(fields.filter_map(|(at, q)| Some(((*at)?, q))));
                    cases.push(Row { cols, arm: row.arm });
                }
                self.match_rows(node, cases, result, base, deciding, s)
            });
        }
        let (path, adt, args) = self.adt_at(p.node, p.ty)?;
        let inst: Vec<(String, c::TmTree)> = adt.params.iter().cloned().zip(args.clone()).collect();
        let whole = t_::apps(self.env.adt_const(path, path, &args, None), args.clone());
        let motive = c::TmTree::Lam {
            domain: Arc::new(whole),
            body: Arc::new(shifted(depth + 1)),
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
            let recursive = adt.hypotheses(fields);
            s.binders.extend(std::iter::repeat_n(None, nf + recursive));
            let body = self.match_rows(node, cases, result, base, deciding, s);
            s.binders.truncate(depth);
            let mut minor = body?;
            for r in (0..recursive).rev() {
                minor = c::TmTree::Lam {
                    domain: Arc::new(shifted(depth + nf + r)),
                    body: Arc::new(minor),
                };
            }
            minors.push(bind_constructor_fields(fields, &inst, minor));
        }
        let us = self.env.adt_levels(path, &args);
        let cases = adt.eliminator(adt.for_cases(), path, us, self.scoped_level(result));
        Ok(t_::apps(
            cases,
            args.into_iter()
                .chain([motive])
                .chain(minors)
                .chain([c::TmTree::Bound {
                    i: (depth - 1 - pos) as u32,
                }]),
        ))
    }

    /// The rows of [`Self::match_rows`] at a column `pos` that a row tests
    /// with a tuple pattern `p`: each component a column of its own,
    /// bound to the column's projection. The rows go on over the
    /// components, a function of them applied to the projections
    /// `col.0, col.1, ..`, so a component's type may name those before it
    /// (`types.tuple.dependent`): the application instantiates it.
    #[allow(clippy::too_many_arguments)]
    fn match_tuple_column(
        &self,
        node: t::NodeId,
        rows: Vec<Row<'_>>,
        pos: usize,
        p: &t::Pat,
        result: &c::TmTree,
        base: usize,
        deciding: bool,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let depth = s.binders.len();
        let parts = self.tuple_component_types(p.node, p.ty)?;
        let n = parts.len();
        let mut cases = vec![];
        for row in &rows {
            let Some(at) = row.cols.iter().position(|(q, _)| *q == pos) else {
                return unsupported(node, "this pattern in logic");
            };
            let q = row.cols[at].1;
            let comps: Vec<Option<&t::Pat>> = match q.map(|q| &q.kind) {
                None | Some(t::PatKind::Wild) | Some(t::PatKind::Bind { sub: None, .. }) => {
                    vec![None; n]
                }
                Some(t::PatKind::Tuple(ps)) if ps.len() == n => ps.iter().map(Some).collect(),
                Some(_) => return unsupported(q.map_or(node, |q| q.node), "this pattern in logic"),
            };
            // a binding of the column keeps naming it
            let mut cols = row.cols.clone();
            if q.is_some_and(tests_a_shape) {
                cols.remove(at);
            }
            cols.extend(comps.into_iter().enumerate().map(|(j, q)| (depth + j, q)));
            cases.push(Row { cols, arm: row.arm });
        }
        s.binders.extend(std::iter::repeat_n(None, n));
        let body = self.match_rows(node, cases, result, base, deciding, s);
        s.binders.truncate(depth);
        let mut minor = body?;
        for part in parts.into_iter().rev() {
            minor = c::TmTree::Lam {
                domain: Arc::new(part),
                body: Arc::new(minor),
            };
        }
        let col = c::TmTree::Bound {
            i: (depth - 1 - pos) as u32,
        };
        Ok(t_::apps(
            minor,
            (0..n).map(|j| c::TmTree::Field {
                t: Arc::new(col.clone()),
                f: j.to_string(),
            }),
        ))
    }

    /// The types of a tuple's components in logic, each under binders for
    /// those before it (the innermost the one just before), as the
    /// positional record of its model has them (`Kernel::model_of_ty`,
    /// `types.tuple.dependent`).
    fn tuple_component_types(&self, node: t::NodeId, ty: t::TyId) -> R<Vec<c::TmTree>> {
        match shape_of(self.model_type(node, ty)?) {
            c::ShapeTree::Record { fields, .. } => Ok(fields
                .into_iter()
                .map(|(_, f)| match f {
                    // a proof component: a proof of its proposition
                    c::ShapeTree::Proof { prop } => Arc::unwrap_or_clone(prop),
                    f => shape_type(f),
                })
                .collect()),
            _ => unsupported(node, "a tuple pattern of this type in logic"),
        }
    }

    /// The binder a field's pattern gives: a binding, or none for `_`.
    /// A `match` on the snapshot of a runtime enum `of`: case analysis of
    /// the snapshot by its shape, each arm a function of its variant's
    /// payload, the payload's snapshots (`types.logical.snapshot`,
    /// `logic.match`).
    #[allow(clippy::too_many_arguments)]
    fn snapshot_match(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        of: t::TyId,
        arms: &[t::Arm],
        goal: Option<c::TmTree>,
        proves: bool,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        // A `match` that proves: each arm proves the proposition due where
        // it stands, with the arm's equation as a fact; the case analysis
        // is into `Prop` (`logic.match`, `logic.hole.fact`).
        if proves && goal.is_none() {
            return unsupported(
                e.node,
                "a proof by `match` whose proposition is not known here",
            );
        }
        let shape = self.snapshot_shape(scrutinee.node, of)?;
        if let Some(mut fields) = self.env.fields_of(&shape) {
            let vars = self.level_binders();
            for (_, field) in &mut fields {
                if let c::ShapeTree::Proof { prop } | c::ShapeTree::Scalar { r#type: prop } = field
                {
                    self.env.field_levels(Arc::make_mut(prop), &vars);
                }
            }
            return self.struct_match(e, scrutinee, (&shape, &fields), arms, goal, s);
        }
        let Some(variants) = self.env.variants_of(&shape) else {
            return unsupported(e.node, "a `match` in logic on a snapshot of this type");
        };
        let result = match goal {
            Some(g) => g,
            None => self.logical_type(e.node, e.ty)?,
        };
        let scrut = self.term(scrutinee, s)?;
        let mut minors = Vec::with_capacity(variants.len());
        for (variant, fields) in &variants {
            // The first arm that covers the variant.
            let mut chosen = None;
            for a in arms {
                if a.guard.is_some() {
                    return unsupported(a.pat.node, "a guard in logic");
                }
                if a.name.is_some() {
                    return unsupported(
                        a.pat.node,
                        "a named arm in logic on something other than a variable",
                    );
                }
                let covers = match &a.pat.kind {
                    t::PatKind::Wild => true,
                    t::PatKind::Variant { variant: v, .. } => v == variant,
                    _ => return unsupported(a.pat.node, "this pattern of a snapshot in logic"),
                };
                if covers {
                    chosen = Some(a);
                    break;
                }
            }
            let Some(arm) = chosen else {
                return unsupported(e.node, "a `match` in logic that misses a case");
            };
            let binders: Vec<Option<t::LocalId>> = match &arm.pat.kind {
                t::PatKind::Variant { fields: ps, .. } => {
                    ps.iter().map(|p| self.field_binder(p)).collect::<R<_>>()?
                }
                _ => vec![None; fields.len()],
            };
            if binders.len() != fields.len() {
                return unsupported(arm.pat.node, "this pattern of a snapshot in logic");
            }
            let base = s.binders.len();
            self.bind_fields(scrutinee.ty, &binders, s);
            // the arm's equation, `scrutinee === variant(payload)`, a fact
            // its proofs may use (`logic.hole.fact`: the current arm of an
            // explicit match)
            s.binders.push(None);
            let nf = fields.len() as u32;
            s.goal = proves.then(|| super::holes::shift(&result, nf + 1));
            let body = self.term(&arm.body, s);
            s.binders.truncate(base);
            minors.push(self.shape_arm(&shape, &scrut, variant, fields, body?));
        }
        let level = if proves {
            0.into()
        } else {
            self.scoped_level(&result)
        };
        Ok(self.shape_cases(shape, scrut, result, level, minors))
    }

    /// A `match` on the snapshot of a runtime struct: it has one
    /// constructor, so the arm stands for the whole `match`, under a `let`
    /// for each field its pattern names. The kernel converts a struct to
    /// the constructor at its fields, so a scrutinee that is a variable is
    /// written out by them in what is to be proved; for any other, that
    /// they are equal is a fact (`logic.match.refine`). `goal` is what a
    /// proof by `match` proves.
    fn struct_match(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        (shape, fields): (&c::ShapeTree, &[(String, c::ShapeTree)]),
        arms: &[t::Arm],
        goal: Option<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        use super::holes::{instantiate, shift};
        // the first arm covers every value
        let Some(arm) = arms.first() else {
            return unsupported(e.node, "a `match` in logic that misses a case");
        };
        if arm.guard.is_some() {
            return unsupported(arm.pat.node, "a guard in logic");
        }
        if arm.name.is_some() {
            return unsupported(
                arm.pat.node,
                "a named arm in logic on something other than a variable",
            );
        }
        let pats = match &arm.pat.kind {
            t::PatKind::Wild => &[][..],
            t::PatKind::Struct { fields, .. } => fields,
            _ => return unsupported(arm.pat.node, "this pattern of a snapshot in logic"),
        };
        let depth = s.binders.len();
        let mut scrut = self.term(scrutinee, s)?;
        // the fields' values here: the names bound to them, or the fields
        // of the scrutinee
        let mut values: Vec<c::TmTree> = vec![];
        // each `let` around the arm, the outermost first
        let mut lets = vec![];
        for (j, (f, field)) in fields.iter().enumerate() {
            let value = c::TmTree::Field {
                t: Arc::new(scrut.clone()),
                f: f.clone(),
            };
            let bound = match pats.iter().find(|(g, _)| g == f) {
                Some((_, p)) => self.field_binder(p)?,
                None => None,
            };
            let Some(x) = bound else {
                values.push(value);
                continue;
            };
            // a field's type is under a binder for each field before it
            let ty = shape_type(field.clone());
            let ty = (0..j)
                .rev()
                .fold(ty, |ty, i| instantiate(&ty, &shift(&values[i], i as u32)));
            lets.push((ty, value));
            self.bind_fields(scrutinee.ty, &[Some(x)], s);
            scrut = shift(&scrut, 1);
            for v in &mut values {
                *v = shift(v, 1);
            }
            values.push(c::TmTree::Bound { i: 0 });
        }
        let whole = shift(&shape_type(shape.clone()), lets.len() as u32);
        let c::TmTree::ShapeTy { s: at } = &whole else {
            unreachable!("a struct's shape is a record");
        };
        let written = c::TmTree::Record {
            s: at.clone(),
            values: values.clone(),
        };
        let goal = goal.map(|g| shift(&g, lets.len() as u32));
        if matches!(scrut, c::TmTree::Bound { .. } | c::TmTree::Var { .. }) {
            // each field read off the variable is that field's value, and
            // the variable itself is the struct
            let n = s.binders.len() as u32;
            let fields = fields.iter().zip(&values).map(|((f, _), v)| {
                let t = Arc::new(scrut.clone());
                (c::TmTree::Field { t, f: f.clone() }, v)
            });
            let (reads, values): (Vec<_>, Vec<_>) = fields
                .chain([(scrut.clone(), &written)])
                .map(|(t, v)| (close_binders(&t, n), close_binders(v, n)))
                .unzip();
            let replaced = |g: &c::TmTree| {
                let read = |t: &c::TmTree| Some(reads.iter().position(|r| r == t)? as u32);
                let g = super::binding::bind(close_binders(g, n), &read)?;
                let g = super::holes::map_free(&g, 0, &|j, _| values[j as usize].clone());
                open_binders(&g, n, 0)
            };
            let goal = goal.map(|g| replaced(&g).unwrap_or(g));
            s.goal = goal;
        } else {
            lets.push((
                self.equal(whole.clone(), scrut.clone(), written),
                self.refl(whole, scrut),
            ));
            s.binders.push(None);
            s.goal = goal.map(|g| shift(&g, 1));
        }
        let body = self.term(&arm.body, s);
        s.binders.truncate(depth);
        Ok(lets
            .into_iter()
            .rev()
            .fold(body?, |body, (ty, value)| c::TmTree::LetE {
                ty: Arc::new(ty),
                value: Arc::new(value),
                body: Arc::new(body),
            }))
    }

    /// `matches!(x, P if g)` on a snapshot `x` of an enum or union
    /// (`types.logical.snapshot`): a case on its shape, each variant `P`
    /// covers `g` (or `True`) over the payload's fields, each other
    /// `False`.
    #[allow(clippy::too_many_arguments)]
    fn snapshot_matches(
        &self,
        e: &t::Expr,
        scrutinee: &t::Expr,
        of: t::TyId,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
        deciding: bool,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let shape = self.snapshot_shape(scrutinee.node, of)?;
        let Some(variants) = self.env.variants_of(&shape) else {
            return unsupported(e.node, "`matches!` in logic on the snapshot of a struct");
        };
        let mut minors = Vec::with_capacity(variants.len());
        for (variant, fields) in &variants {
            let binders: Option<Vec<Option<t::LocalId>>> = match &pat.kind {
                t::PatKind::Wild => Some(vec![None; fields.len()]),
                t::PatKind::Variant {
                    variant: v,
                    fields: ps,
                    ..
                } if v == variant => {
                    Some(ps.iter().map(|p| self.field_binder(p)).collect::<R<_>>()?)
                }
                t::PatKind::Variant { .. } => None,
                _ => return unsupported(pat.node, "this pattern of a snapshot in logic"),
            };
            let mut minor = match binders {
                None => t_::c("False", &[]),
                Some(binders) => {
                    if binders.len() != fields.len() {
                        return unsupported(pat.node, "this pattern of a snapshot in logic");
                    }
                    match guard {
                        None => t_::c("True", &[]),
                        Some(g) => {
                            let base = s.binders.len();
                            self.bind_fields(scrutinee.ty, &binders, s);
                            s.deciding = deciding;
                            let body = self.term(g, s);
                            s.binders.truncate(base);
                            body?
                        }
                    }
                }
            };
            for (_, field) in fields.iter().rev() {
                minor = c::TmTree::Lam {
                    domain: Arc::new(shape_type(field.clone())),
                    body: Arc::new(minor),
                };
            }
            minors.push(minor);
        }
        let prop = self.logical_type(e.node, e.ty)?;
        Ok(c::TmTree::Cases {
            t: Arc::new(self.term(scrutinee, s)?),
            r: Arc::new(c::tree::lam(shape_type(shape.clone()), prop)),
            u: 1.into(),
            s: Arc::new(shape),
            arms: minors,
        })
    }

    /// Binds the names a pattern gives to fields of a value of `ty`, whose
    /// snapshots they are. Those of a type seen by its snapshot have the
    /// fields' own types, so logic reads each name as its value's model.
    fn bind_fields(&self, ty: t::TyId, names: &[Option<t::LocalId>], s: &mut Scope) {
        s.binders.extend(names);
        if self.holds_snapshots(ty) {
            s.components.extend(names.iter().flatten());
        }
    }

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
        if adt.proofs.get(at) == Some(&true) {
            return Ok(project_evidence(self.env, path, adt, fields, &args, at, b));
        }
        Ok(project_field(
            self.env,
            (path, &adt.params),
            fields,
            &adt.proofs,
            &args,
            at,
            b,
        ))
    }

    /// The field `field` of `base`, a value whose type is a shape. Core
    /// reads it from a term that says its shape (`core.syntax.terms`). One
    /// that does not, as a call, is read from a `let` at the type of `base`,
    /// whose binder says it.
    fn shape_field(&self, base: &t::Expr, field: &str, s: &mut Scope) -> R<c::TmTree> {
        let value = self.term(base, s)?;
        Self::field_of_shape(value, field, || self.logical_type(base.node, base.ty))
    }

    /// [`Self::shape_field`] of `value`, whose type is `ty`.
    fn field_of_shape(
        value: c::TmTree,
        field: &str,
        ty: impl FnOnce() -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        use c::TmTree as T;
        let value = Arc::new(value);
        let read = |value| T::Field {
            t: value,
            f: field.to_string(),
        };
        Ok(match *value {
            T::Var { .. }
            | T::Bound { .. }
            | T::Field { .. }
            | T::SetField { .. }
            | T::Record { .. }
            | T::Cases { .. }
            | T::Model { .. }
            // what the place holds is written here later
            | T::Now { .. } => read(value),
            _ => T::LetE {
                ty: Arc::new(ty()?),
                value,
                body: Arc::new(read(Arc::new(T::Bound { i: 0 }))),
            },
        })
    }

    /// What the compiler declares about the size of the values of the type
    /// `of` (`types.logical.size`, `types.snapshot.size`): the size, or an
    /// equation with what it says.
    fn size(
        &self,
        node: t::NodeId,
        member: t::SizeMember,
        of: t::TyId,
        args: Option<&[t::Expr]>,
        s: &mut Scope,
    ) -> R<(c::TmTree, Option<c::TmTree>)> {
        // A function of a run-time argument takes its snapshots, which the
        // fields of a logical type don't store as such.
        if let t::Ty::Adt { args, .. } = self.d.ty(of)
            && self.env.logical(self.d, of)
            && args.iter().any(|&a| {
                let open = matches!(self.d.ty(a), t::Ty::Param(_) | t::Ty::Tuple(_));
                !open && !self.env.logical(self.d, a)
            })
        {
            return unsupported(node, "the measure of a logical type at a run-time type");
        }
        let ty = self.snapshot_type(node, of)?;
        let (name, params) = match &ty {
            c::TmTree::ShapeTy { s } if let c::ShapeTree::Named { name, args } = &**s => {
                (c::snaps::type_name(name), args.clone())
            }
            ty => match super::trees::spine(ty) {
                Some((name, _, args)) => (name.to_string(), args.into_iter().cloned().collect()),
                None => return unsupported(node, "the size of a value of this type"),
            },
        };
        let Some(stored) = self.env.size_functions(&name) else {
            return unsupported(node, "the size of a value of this type");
        };
        let count = stored.iter().filter(|s| **s).count();
        let levels = self.env.size_levels(&name, &params);
        let by = t_::apps(
            t_::at_levels(&sizes::by_name(&name), levels.clone()),
            params.clone(),
        );
        let Some(args) = args else {
            return match (member, count) {
                (t::SizeMember::Equation(_), _) => {
                    unsupported(node, "an equation of a size that is not called")
                }
                (_, 0) => Ok((by, None)),
                // the functions come before the value there, and after it here
                (_, n) => {
                    let n = n as u32;
                    let functions = (0..n).rev().map(|i| c::TmTree::Bound { i });
                    let value = c::TmTree::Bound { i: n };
                    let body = t_::apps(super::holes::shift(&by, n + 1), functions.chain([value]));
                    let to_nat = |t: &c::TmTree| t_::pi(t.clone(), t_::c("Nat", &[]));
                    let types = params.iter().zip(&stored).filter(|(_, s)| **s);
                    let body = (types.enumerate().collect::<Vec<_>>().into_iter().rev()).fold(
                        body,
                        |body, (i, (t, _))| {
                            t_::lam(super::holes::shift(&to_nat(t), i as u32 + 1), body)
                        },
                    );
                    Ok((t_::lam(ty, body), None))
                }
            };
        };
        let args = (args.iter().map(|a| self.term(a, s))).collect::<R<Vec<_>>>()?;
        let Some(first) = args.len().checked_sub(count) else {
            return unsupported(node, "a size with other functions");
        };
        // `|b| f(b)` is `f`, as the equations write it
        let functions: Vec<_> = (args[first..].iter().cloned())
            .map(|f| match f {
                c::TmTree::Lam { domain, body } => {
                    sizes::applied(Arc::unwrap_or_clone(domain), Arc::unwrap_or_clone(body))
                }
                f => f,
            })
            .collect();
        let mut values = args;
        values.truncate(first);
        let t::SizeMember::Equation(ctor) = member else {
            return Ok((t_::apps(by, functions.into_iter().chain(values)), None));
        };
        let made = |values: &[c::TmTree]| -> R<c::TmTree> {
            Ok(match &ty {
                c::TmTree::ShapeTy { s } => {
                    let variants = self.env.variants_of(s.as_ref()).unwrap_or_default();
                    let Some((v, _)) = variants.into_iter().nth(ctor as usize) else {
                        return unsupported(node, "a size of this variant");
                    };
                    c::TmTree::Variant {
                        s: s.clone(),
                        v,
                        values: values.to_vec(),
                    }
                }
                _ => {
                    let Some(c) = self.env.size_constructor(&name, ctor as usize) else {
                        return unsupported(node, "a size of this variant");
                    };
                    let all = params.iter().chain(values).cloned();
                    t_::apps(t_::at_levels(&c, levels.clone()), all)
                }
            })
        };
        let fields = match &ty {
            c::TmTree::ShapeTy { s } => self.env.fields_of(s.as_ref()),
            _ => None,
        };
        let names: Vec<String> = fields.iter().flatten().map(|(f, _)| f.clone()).collect();
        let of = match (fields, &values[..]) {
            (Some(_), [x]) => sizes::Of::Struct(x.clone(), &names),
            _ => sizes::Of::Made {
                ctor: ctor as usize,
                made: made(&values)?,
                fields: values,
            },
        };
        match self.env.size_equation(&name, &params, &functions, of) {
            Some((proof, says)) => Ok((proof, Some(says))),
            None => unsupported(node, "the size of a value of this type"),
        }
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
            return unsupported(node, "a logical member the compiler could not lower");
        };
        let Some(iface) = self.env.interfaces.get(&m.r#trait) else {
            return unsupported(
                node,
                "a logical member of a trait the compiler could not lower",
            );
        };
        Ok(self.member_at(node, m, iface, callee, interface)?.0)
    }

    /// A structural conversion can usually be left to Core's model term.
    /// A type parameter can later be instantiated with a type whose own
    /// model is not recoverable from its snapshot. Preserve its conversion
    /// function in the contract before substituting the argument.
    fn needs_conversion(&self, ty: t::TyId) -> bool {
        match self.d.ty(ty) {
            t::Ty::Param(_) | t::Ty::Assoc { .. } => true,
            t::Ty::Adt { path, args, .. } => {
                self.env.declares_own(self.d.path_of(*path))
                    || args.iter().any(|&a| self.needs_conversion(a))
            }
            t::Ty::Tuple(ts) => ts.iter().any(|&u| self.needs_conversion(u)),
            t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) => {
                self.needs_conversion(*u)
            }
            _ => false,
        }
    }

    fn structural_model(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        args: &[t::TyId],
        at: c::TmTree,
    ) -> R<c::TmTree> {
        let model = self.model_type(node, ty)?;
        if !self.needs_conversion(ty) {
            return Ok(c::TmTree::Model {
                t: Arc::new(at),
                r: Arc::new(model),
            });
        }
        let shape = self.snapshot_shape(node, ty)?;
        self.constructed_model(node, &shape, ty, args, at)
    }

    fn constructed_model(
        &self,
        node: t::NodeId,
        shape: &c::ShapeTree,
        ty: t::TyId,
        args: &[t::TyId],
        at: c::TmTree,
    ) -> R<c::TmTree> {
        let model = self.model_type(node, ty)?;
        let Some((name, levels, models)) = super::trees::spine(&model) else {
            return unsupported(node, "a structural model without a constructor");
        };
        // Keep the formal positions distinct even when two parameters
        // have identical snapshots and model types.
        // Runtime models take a type parameter's model, and its snapshot
        // type where the fields use that. Only the model's position
        // requires a conversion of the value, and a const parameter's
        // number none.
        let of = match self.d.ty(ty) {
            t::Ty::Adt { path, .. } => self.env.models.get(self.d.path_of(*path)),
            _ => None,
        };
        let mut converted = vec![];
        for (i, &a) in args.iter().enumerate() {
            if matches!(self.d.ty(a), t::Ty::Const(_)) {
                converted.push(None);
                continue;
            }
            if of.is_some_and(|m| m.snapshots.contains(&i)) {
                converted.push(None);
            }
            converted.push(Some(a));
        }
        if models.len() != converted.len() {
            return unsupported(node, "a structural model with inconsistent parameters");
        }
        let vars: Vec<_> = (0..models.len()).map(|i| format!("$arg{i}")).collect();
        let formal = t_::apps(
            t_::at_levels(name, levels.to_vec()),
            vars.iter().map(|x| t_::var(x)),
        );
        let sub: Vec<_> = vars.into_iter().zip(models.into_iter().cloned()).collect();
        let fields = match self.d.ty(ty) {
            t::Ty::Adt { path, .. } if self.env.own_holders.contains(self.d.path_of(*path)) => {
                let (shapes, given) = self.arguments(node, ty, args)?;
                self.params_at(&self.path(*path), shapes, &given)
            }
            _ => None,
        };
        self.aggregate_model(
            node,
            shape,
            &formal,
            at,
            (&converted, &sub),
            fields.as_ref(),
        )
    }

    /// The model of `at` as [`Self::model_of`], a struct's written as its
    /// constructor at the models of the fields: a definition applied to it
    /// then reads each field as the source does, `at.f`.
    pub(super) fn model_by_fields(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        at: c::TmTree,
    ) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Adt { path, args, .. }
                if !self.env.logical_adts.contains_key(self.d.path_of(*path))
                    && !self.env.own_models.contains_key(self.d.path_of(*path)) =>
            {
                let shape = self.snapshot_shape(node, ty)?;
                match self.env.fields_of(&shape) {
                    Some(_) => self.constructed_model(node, &shape, ty, args, at),
                    None => self.model_of(node, ty, at),
                }
            }
            _ => self.model_of(node, ty, at),
        }
    }

    /// The model of `at`, of the type `formal` where the variables of
    /// `bindings` stand for the type arguments', field by field. A shape
    /// does not say which of its parts have their own models: `fields` has
    /// the types the declaration gives them, where one of them holds such a
    /// value.
    fn aggregate_model(
        &self,
        node: t::NodeId,
        shape: &c::ShapeTree,
        formal: &c::TmTree,
        at: c::TmTree,
        bindings: (&[Option<t::TyId>], &[(String, c::TmTree)]),
        fields: Option<&ParamsAt>,
    ) -> R<c::TmTree> {
        use c::{ShapeTree as S, TmTree as T};
        let (actual, replacements) = bindings;
        if let T::Var { x } = formal
            && let Some(i) = replacements.iter().position(|(a, _)| a == x)
            && let Some(converted) = actual[i]
        {
            return self.model_of(node, converted, at);
        }
        let model = formal.subst(replacements);
        if let T::ShapeTy { s } = &model {
            // An explicit Snap<U> field already contains its logical value.
            // Its product representation is not a model constructor.
            if **s == *shape {
                return Ok(at);
            }
            // a tuple's is the tuple of its components' (`Self::model_of`)
            if let S::Record { name, fields } = shape
                && name == "()"
                && let Some(formals) = components(formal)
                && formals.len() == fields.len()
            {
                let part = |(i, ((_, s), formal)): (usize, (&(String, S), c::TmTree))| {
                    self.aggregate_model(node, s, &formal, component(&at, i), bindings, None)
                };
                let values = fields.iter().zip(formals).enumerate();
                return Ok(T::Record {
                    s: s.clone(),
                    values: values.map(part).collect::<R<_>>()?,
                });
            }
        }
        let structural = || T::Model {
            t: Arc::new(at.clone()),
            r: Arc::new(model.clone()),
        };
        let name = match shape {
            S::Record { name, .. } | S::Named { name, .. } => name,
            S::Scalar { r#type } => {
                return Ok(scalar_model(r#type, &model, at.clone()).unwrap_or_else(structural));
            }
            _ => return Ok(structural()),
        };
        let Some(adt) = self.env.models.get(name) else {
            return Ok(structural());
        };
        let Some((target, levels, args)) = super::trees::spine(formal) else {
            return Ok(structural());
        };
        if target != adt.name || args.len() != adt.params.len() {
            return Ok(structural());
        }
        let sub: Vec<_> = adt
            .params
            .iter()
            .cloned()
            .zip(args.iter().copied().cloned())
            .collect();
        let declared = fields.map(|of| (of, self.field_types(&of.name)));
        let construct = |i: usize, fields: &[(String, S)], variant: bool| {
            // model_ctors omits evidence. Keep the original offsets since
            // the case arm still binds the complete snapshot payload.
            let kept = fields
                .iter()
                .enumerate()
                .filter(|(_, (_, s))| !matches!(s, S::Proof { .. }));
            let Some((ctor, types)) = adt
                .ctors
                .get(i)
                .filter(|(_, ts)| ts.len() == kept.clone().count())
            else {
                return unsupported(node, "a model whose fields differ from the snapshot");
            };
            let mut values: Vec<_> = args.iter().map(|t| t.subst(replacements)).collect();
            for ((j, (field, s)), (_, ty)) in kept.zip(types) {
                let value = if variant {
                    T::Bound {
                        i: (fields.len() - j - 1) as u32,
                    }
                } else {
                    T::Field {
                        t: Arc::new(at.clone()),
                        f: field.clone(),
                    }
                };
                let formal = ty.subst(&sub);
                // A type parameter's own field is read as its argument. Another
                // type may have the same model as the argument, as `Ref<k, T>`
                // has that of `T`, and is read by its own.
                let bound =
                    matches!(&formal, T::Var { x } if replacements.iter().any(|r| r.0 == *x));
                let written = (declared.as_ref())
                    .and_then(|(of, types)| Some((*of, *types.get(i)?.get(j)?)))
                    .filter(|(_, u)| !(bound && matches!(u, c::Ty::Param { .. })));
                let inner = match written {
                    Some((of, u)) => match self.own_part(node, u, of) {
                        Some(OwnPart::Reader(f)) => {
                            values.push(super::trees::beta_head(t_::app(f, value)));
                            continue;
                        }
                        Some(OwnPart::Fields(inner)) => Some(inner),
                        None => None,
                    },
                    None => None,
                };
                values.push(self.aggregate_model(
                    node,
                    s,
                    &formal,
                    value,
                    bindings,
                    inner.as_ref(),
                )?);
            }
            Ok(t_::apps(
                t_::at_levels(&format!("{target}.{ctor}"), levels.to_vec()),
                values,
            ))
        };
        if let Some(fields) = self.env.fields_of(shape) {
            return construct(0, &fields, false);
        }
        let Some(variants) = self.env.variants_of(shape) else {
            return Ok(structural());
        };
        let mut arms = vec![];
        for (i, (_, fields)) in variants.iter().enumerate() {
            let mut arm = construct(i, fields, true)?;
            // The model of a payload reads its shape at its binder, a
            // scalar's as well.
            for (_, s) in fields.iter().rev() {
                arm = c::tree::lam(
                    T::ShapeTy {
                        s: Arc::new(s.clone()),
                    },
                    arm,
                );
            }
            arms.push(arm);
        }
        Ok(T::Cases {
            s: Arc::new(shape.clone()),
            t: Arc::new(at),
            r: Arc::new(c::tree::lam(shape_type(shape.clone()), model.clone())),
            u: self.scoped_level(&model),
            arms,
        })
    }

    /// The function a call of the logical member `m` names
    /// (`core.check.trait`): at a known implementation, the logic fn that
    /// implements it; through a bound `a: I`, that member of the bound's
    /// witness, the variable Core gives it, at `a`, the trait's arguments
    /// and the bound's associated types.
    pub(super) fn member_at(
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
                let types = &callee.types;
                let f = self
                    .env
                    .impl_members
                    .get(self.d.path_of(*path))
                    .and_then(|ms| ms.get(&m.name));
                let Some(f) = f else {
                    // A selected default is the definition already applied
                    // to this implementation's prefix. Keep the application
                    // intact for call_result, including proof arguments.
                    let (dict, _) = self.witness_selected(
                        node,
                        self.d.path_of(*path),
                        types,
                        args,
                        impls,
                        interface,
                    )?;
                    if let Some((ctor, _, fields)) = super::opening::spine(&dict)
                        && ctor == format!("{}.mk", iface.name)
                        && let Some(field) = fields.get(iface.params.len() + at)
                        && iface.defaults.contains_key(&m.name)
                    {
                        let ty = self.call_result(self.d.path_of(callee.item), field);
                        return Ok(((*field).clone(), ty));
                    }
                    return unsupported(node, "an implementation without this logical member");
                };
                let indices = self.impl_index_terms(node, self.d.path_of(*path), types)?;
                if args.is_empty() && indices.is_empty() {
                    return Ok((
                        t_::c(f, &[]),
                        self.env.logic_types.get(f).map(|ty| ty.concrete.clone()),
                    ));
                }
                // a generic implementation's member at the implementation's
                // type arguments and what meets its bounds
                // (`core.check.trait`)
                let callee = t::Callee {
                    outputs: vec![],
                    item: *path,
                    types: args.clone(),
                    logical: vec![],
                    impls: impls.clone(),
                    agree: Vec::new(),
                };
                let mut at = self.generic_args(node, f, &callee, interface)?;
                at.extend(indices.into_iter().map(|(_, t)| t));
                // The remaining parameters are in the caller's context.
                // In particular, a proof hole in `<[T] as FromBytes>::any`
                // needs the domain after applying the element dictionaries.
                let member = t_::apps(self.logical_constant(f, &at), at);
                let ty = self.call_result(f, &member);
                Ok((member, ty))
            }
            Some(t::ImplRef::Bound(by, ty)) => {
                let (args, dict) = self.bound_witness(node, by, *ty, interface)?;
                let field = |j| iface.projection(self.env, &args, j, dict.clone());
                // its type: the interface's at the arguments, the members
                // it names projected from the same witness
                let written = &iface.members[at].1;
                let mut inst: Vec<(String, c::TmTree)> = iface
                    .params
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                for (j, (n, _)) in iface.members[..at].iter().enumerate() {
                    let x = field_var(n);
                    if written.any_var(&|y| y == x) {
                        inst.push((x, field(j)));
                    }
                }
                let mut ty = super::holes::subst_under(written, &inst);
                let mut value = field(at);
                let vars = self.level_binders();
                if !vars.is_empty() {
                    self.env.field_levels(&mut value, &vars);
                    self.env.field_levels(&mut ty, &vars);
                }
                Ok((value, Some(ty)))
            }
            _ => unsupported(node, "a logical member met by a built-in implementation"),
        }
    }

    /// The model type of a type argument, as a term (`core.check.trait`):
    /// a logical type's own, a run-time type's model, or a type
    /// parameter's variable. A type whose declaration names no model is
    /// seen by its snapshot type (`Kernel.modelImage`).
    pub(super) fn image(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Param(n) => Ok(c::TmTree::Var {
                x: self.model_var(n),
            }),
            _ => {
                self.model_made(node, ty)?;
                self.model_type(node, ty).or_else(|_| {
                    self.snapshot_type(node, ty).or_else(|_| {
                        // nothing stands in for a type that has no value in
                        // proofs: a law about it is refused
                        // (`Kernel.modelImage`)
                        match super::no_snapshot::has_no_value(self.env, self.d, ty) {
                            true => Ok(c::TmTree::Unrepresented {
                                what: "the model type of a type without values in proofs".into(),
                            }),
                            false => {
                                unsupported(node, "a logical member at a type without a model")
                            }
                        }
                    })
                })
            }
        }
    }

    // Fields are checked in the scope of their enclosing declaration.
    // Dictionary selection and associated type substitution must agree.
    pub(super) fn scope_params(&self) -> &[t::TyParam] {
        match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => &f.type_params,
            t::DeclKind::Impl(i) => &i.type_params,
            t::DeclKind::Struct(s) => &s.type_params,
            t::DeclKind::Enum(e) => &e.type_params,
            t::DeclKind::Prop(p) => &p.type_params,
            _ => &[],
        }
    }

    /// The type parameters in scope, each with a bound's trait and the
    /// models of that bound's arguments; in a trait's declaration, `Self`
    /// with the trait.
    fn scope_bounds(&self, node: t::NodeId) -> R<Vec<(String, String, Vec<c::TmTree>)>> {
        if let t::DeclKind::Trait(tr) = &self.d.kind {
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
        let mut out = vec![];
        for q in self.scope_params() {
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
        let mut scope = self.scope_bounds(node)?;
        // Core brings the dictionaries of supertraits into the same scope.
        // Reuse their witnesses instead of introducing independent ones.
        let mut index = 0;
        while index < scope.len() {
            let (a, owner, _) = scope[index].clone();
            index += 1;
            if let Some(parents) = self.env.simple_supers.get(&owner) {
                for parent in parents {
                    if !scope.iter().any(|(x, i, _)| x == &a && i == parent) {
                        scope.push((a.clone(), parent.clone(), vec![]));
                    }
                }
            }
        }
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
            if !iface.wheres.iter().any(|w| w.r#trait == tr) {
                continue;
            }
            // A projected where-clause carries only logical images here.
            // Do not guess which repeated owner supplied the witness.
            let mut owners = self
                .scope_params()
                .iter()
                .filter(|q| q.name == a)
                .flat_map(|q| &q.bounds)
                .filter(|b| self.d.path_of(b.r#trait) == i);
            let source = owners.next().map_or(&[][..], |b| b.args.as_slice());
            if owners.any(|b| !self.same_arguments(&b.args, source)) {
                return unsupported(node, "a where projection from repeated trait applications");
            }
            let vals: Vec<c::TmTree> = std::iter::once(c::TmTree::Var {
                x: self.model_var(&a),
            })
            .chain(bargs)
            .chain(
                iface
                    .assocs
                    .iter()
                    .map(|n| self.assoc_term(node, &a, &i, source, n))
                    .collect::<R<Vec<_>>>()?,
            )
            .chain(iface.super_dicts_at(self.env, &a))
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

    /// `ty`'s key (`logic.typeid`, `Kernel.typeIdOf`): its constructor's
    /// atom over its parts' keys, a type parameter's read from its bound
    /// `tr`'s dictionary.
    fn type_key(&self, node: t::NodeId, tr: &str, ty: t::TyId) -> R<c::TmTree> {
        use c::typeid::{atom, path, spine};
        let keys = |ts: &[t::TyId]| {
            ts.iter()
                .map(|u| self.type_key(node, tr, *u))
                .collect::<R<Vec<_>>>()
        };
        // Use the same constructors as Kernel.typeIdOf. Lengths
        // are atoms, const type arguments carry their own tag.
        let number = |n: &t::LenKey| c::tree::app(c::tree::c("TypeId.Atom", &[]), len_tm(n));
        let flag = |b: bool| atom(b as u64);
        Ok(match self.d.ty(ty) {
            t::Ty::Param(a) => {
                let (_, w) = self.witness_in_scope(node, tr, &[], ty, None)?;
                c::typeid::typed_key(&self.model_var(a), w)
            }
            t::Ty::Adt {
                path: p,
                args,
                indices,
            } if indices.is_empty() => {
                let mut parts = vec![path(&self.core_name(self.d.path_of(*p)))];
                parts.extend(keys(args)?);
                spine(1, parts)
            }
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                let size = matches!(i, t::IntTy::Isize | t::IntTy::Usize);
                spine(2, vec![atom(width as u64), flag(signed), flag(size)])
            }
            t::Ty::Bool => atom(3),
            t::Ty::Char => atom(4),
            t::Ty::Float { width } => spine(5, vec![atom(*width as u64)]),
            t::Ty::Str => atom(6),
            t::Ty::Never => atom(7),
            t::Ty::Ptr(u) => spine(8, vec![self.type_key(node, tr, *u)?]),
            t::Ty::Array { elem, len } => {
                spine(9, vec![self.type_key(node, tr, *elem)?, number(len)])
            }
            t::Ty::Const(n) => spine(12, vec![number(n)]),
            t::Ty::Static(u) => spine(13, vec![self.type_key(node, tr, *u)?]),
            t::Ty::Slice(u) => spine(10, vec![self.type_key(node, tr, *u)?]),
            t::Ty::Tuple(ts) => spine(11, keys(ts)?),
            _ => return unsupported(node, "the key of this type"),
        })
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
        self.witness_in_scope(node, self.d.path_of(by.r#trait), &by.args, ty, interface)
    }

    /// [`Self::bound_witness`] for the trait `tr` at `targs`.
    fn witness_in_scope(
        &self,
        node: t::NodeId,
        tr: &str,
        targs: &[t::TyId],
        ty: t::TyId,
        interface: Option<&str>,
    ) -> R<(Vec<c::TmTree>, c::TmTree)> {
        let Some(iface) = self.env.interfaces.get(tr) else {
            return unsupported(node, "a bound whose trait has no interface");
        };
        // A logical parameter is its own model. A law referring to a
        // supertrait through a ModelOf<Self> clause uses the dictionary
        // stored in that field. Use the same projection at the call site:
        // an independent direct dictionary need not be definitionally equal.
        // Keep associated types and their direct dictionaries together.
        let direct = self.direct_bound(node, ty, tr)?;
        let logical = iface.assocs.is_empty()
            && matches!(self.d.ty(ty), t::Ty::Param(a)
                if self.scope_params().iter().any(|q| q.name == *a && q.logical));
        if (!direct || logical)
            && let Some((a, i, k, vals)) = self.where_source(node, ty, tr, targs)?
            && (!direct || self.bound_param(ty) == Some(a.as_str()))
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
                .chain(w.dicts.iter().map(sub))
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
            let dict = owner.projection(
                self.env,
                &vals,
                at,
                c::TmTree::Var {
                    x: k::dict_name(&a, &self.core_name(&i)),
                },
            );
            return Ok((args, dict));
        }
        // a key, from the type itself (`logic.typeid`, `Kernel.witnessOf`)
        if self.core_name(tr) == c::typeid::TYPED && self.bound_param(ty).is_none() {
            let key = self.type_key(node, tr, ty)?;
            let me = self.model_type(node, ty)?;
            let dict = c::tree::apps(c::tree::c("Typed.interface.mk", &[]), [me.clone(), key]);
            return Ok((vec![me], dict));
        }
        let Some(a) = self.bound_param(ty) else {
            return unsupported(node, "a bound on something other than a type parameter");
        };
        // this declaration's own bound on the parameter's model
        if !direct
            && let Some(var) = self
                .where_vars(self.d.path_of(self.d.path))
                .into_iter()
                .zip(self.own_wheres())
                .find_map(|((i, var), w)| var.filter(|_| i == tr && self.same_ty(w.ty, ty)))
        {
            if !targs.is_empty() || !iface.assocs.is_empty() {
                return unsupported(node, "a bound on a model whose trait has parameters");
            }
            let mut args = vec![c::TmTree::Var {
                x: self.model_var(a),
            }];
            for (s, _) in &iface.supers {
                args.push(self.witness_in_scope(node, s, &[], ty, interface)?.1);
            }
            return Ok((args, c::TmTree::Var { x: var }));
        }
        let mut args = vec![c::TmTree::Var {
            x: self.model_var(a),
        }];
        for u in targs {
            args.push(self.image(node, *u)?);
        }
        for n in &iface.assocs {
            // The interface abstracts over unsized receivers too. In a
            // default executable method Self has a runtime type binder,
            // with the same size and fits bindings as any other parameter.
            if let Some(extent) = self.extent_binding(a, n) {
                args.push(extent);
            } else if a == "Self" && interface.is_none() && n == super::RECEIVER_SIZE {
                args.push(t_::lam(
                    t_::var(a),
                    super::receiver_layout_size(self.env.pointer_width, a),
                ));
            } else if a == "Self" && interface.is_none() && n == super::RECEIVER_FITS {
                args.push(super::sized_fits(self.env.pointer_width, a));
            } else {
                args.push(self.assoc_term(node, a, tr, targs, n)?);
            }
        }
        args.extend(iface.super_dicts_at(self.env, a));
        Ok((
            args,
            c::TmTree::Var {
                x: k::dict_name(
                    a,
                    &k::slot_trait(&self.core_name(tr), self.bound_index(node, a, tr, targs)?),
                ),
            },
        ))
    }

    // Compare source types before taking logical images (both u32 and u64
    // model as Nat). Number applications in declaration order as Core does.
    pub(super) fn bound_index(
        &self,
        node: t::NodeId,
        a: &str,
        tr: &str,
        args: &[t::TyId],
    ) -> R<usize> {
        let mut seen: Vec<&[t::TyId]> = vec![];
        for b in self
            .scope_params()
            .iter()
            .filter(|q| q.name == a)
            .flat_map(|q| &q.bounds)
            .filter(|b| self.d.path_of(b.r#trait) == tr)
        {
            if self.same_arguments(&b.args, args) {
                return Ok(seen.len());
            }
            if !seen.iter().any(|xs| self.same_arguments(xs, &b.args)) {
                seen.push(&b.args);
            }
        }
        if seen.is_empty() {
            Ok(0)
        } else {
            unsupported(node, "a bound without matching type arguments")
        }
    }

    fn same_arguments(&self, xs: &[t::TyId], ys: &[t::TyId]) -> bool {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| self.same_ty(x, y))
    }

    /// `<a as tr<..>>::N` for a type parameter `a`: the image of `U` when a
    /// bound `a: tr<.., N = U>` in scope fixes it (`core.ty.assoc`), else
    /// the variable Core gives the bound `a: tr` for it.
    pub(super) fn assoc_term(
        &self,
        node: t::NodeId,
        a: &str,
        tr: &str,
        args: &[t::TyId],
        n: &str,
    ) -> R<c::TmTree> {
        // a supertrait's associated type is that of the same receiver
        if let Some((s, m)) = super::super_assoc(n) {
            return self.assoc_term(node, a, s, &[], m);
        }
        // a type argument's snapshot type, which the bound's argument fixes
        if let Some(i) = super::argument_snapshot(n) {
            let Some(&u) = args.get(i) else {
                return unsupported(node, "a bound without its trait's arguments");
            };
            return self.snapshot_type(node, u);
        }
        // an associated type's snapshot type, which the bound's binding
        // fixes, else Core's variable for it (`Kernel.shapeOfTy`)
        if let Some(m) = super::assoc_snapshot(n) {
            let fixed = self
                .scope_params()
                .iter()
                .filter(|q| q.name == a)
                .flat_map(|q| &q.bounds)
                .filter(|b| self.d.path_of(b.r#trait) == tr && self.same_arguments(&b.args, args))
                .flat_map(|b| &b.bindings)
                .find(|(x, _)| x == m);
            return match fixed {
                Some((_, u)) => self.snapshot_type(node, *u),
                None => Ok(c::TmTree::Var {
                    x: k::assoc_name(
                        a,
                        &k::slot_trait(tr, self.bound_index(node, a, tr, args)?),
                        m,
                    ),
                }),
            };
        }
        if let Some(extent) = self.extent_binding(a, n) {
            return Ok(extent);
        }
        if n == super::RECEIVER_LAYOUT {
            return Ok(t_::var(&k::layout_name(a)));
        }
        if n == super::RECEIVER_SIZE {
            return Ok(if a == "Self" {
                t_::var(super::RECEIVER_SIZE)
            } else {
                let snap = self.assoc_term(node, a, tr, args, super::RECEIVER_SNAPSHOT)?;
                t_::lam(snap, super::receiver_layout_size(self.env.pointer_width, a))
            });
        }
        if n == super::RECEIVER_FITS {
            return Ok(if a == "Self" {
                t_::var(super::RECEIVER_FITS)
            } else {
                super::sized_fits(self.env.pointer_width, a)
            });
        }
        // Core fixes the receiver snapshot to the runtime parameter
        // itself (see `bound_on`). Projecting a fresh associated
        // model here would give a forwarded postcondition a different
        // dictionary type from the one used at the member call.
        if n == super::RECEIVER_SNAPSHOT && (a == "Self" || !self.logic_generic(a)) {
            return Ok(c::TmTree::Var { x: a.into() });
        }
        // a logical parameter is its own snapshot (`types.logical.snapshot`)
        if n == super::RECEIVER_SNAPSHOT
            && self.scope_params().iter().any(|q| q.name == a && q.logical)
        {
            return Ok(c::TmTree::Var {
                x: self.model_var(a),
            });
        }
        match self.assoc_binding(a, tr, args, n) {
            Some(u) => self.image(node, u),
            None => Ok(c::TmTree::Var {
                x: self.assoc_var(
                    a,
                    &k::slot_trait(tr, self.bound_index(node, a, tr, args)?),
                    n,
                ),
            }),
        }
    }

    /// The type a bound `a: tr<args..>` binds its member `<a as tr>::n` to,
    /// if any.
    pub(super) fn assoc_binding(
        &self,
        a: &str,
        tr: &str,
        args: &[t::TyId],
        n: &str,
    ) -> Option<t::TyId> {
        self.scope_params()
            .iter()
            .filter(|q| q.name == a)
            .flat_map(|q| &q.bounds)
            .filter(|b| self.d.path_of(b.r#trait) == tr && self.same_arguments(&b.args, args))
            .flat_map(|b| &b.bindings)
            .find(|(m, _)| m == n)
            .map(|(_, u)| *u)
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
            Some(a) => self.assoc_term(node, a, tr, rest, n),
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
        let def = self.logic_fn_parts(f, &names, false, Some(r#trait))?;
        Ok((*def.ty).clone())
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
        // models, associated types and bounds' witnesses, and over the
        // indices its types fix, which selecting it at types instantiates
        // (`core.check.trait`).
        let own = self.env.logic_generics.get(self.d.path_of(self.d.path));
        let declared = self
            .env
            .impl_indices
            .get(self.d.path_of(self.d.path))
            .map_or(&[][..], |x| x);
        let indices: Vec<&str> = declared
            .iter()
            .filter(|x| x.of_trait.is_none())
            .map(|x| x.name.as_str())
            .collect();
        // its members take its indices as declared, and those of the trait
        // are what a use of the witness gives them
        if declared[..indices.len()]
            .iter()
            .any(|x| x.of_trait.is_some())
        {
            return unsupported(
                node,
                "an implementation that declares an index of its trait before one of its own",
            );
        }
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
            if n == super::RECEIVER_SNAPSHOT {
                assocs.push(self.snapshot_type(node, i.self_ty)?);
                continue;
            }
            if n == super::RECEIVER_LAYOUT {
                assocs.push(self.layout(node, i.self_ty)?);
                continue;
            }
            if n == super::RECEIVER_SIZE {
                let mut x = t_::bound(0);
                let ty = i.byte_tail.unwrap_or(i.self_ty);
                if i.byte_tail.is_some() {
                    let t::Ty::Adt { path, .. } = self.d.ty(i.self_ty) else {
                        return unsupported(node, "a byte tail without its record");
                    };
                    let Some((name, _)) = self
                        .env
                        .structs
                        .get(self.d.path_of(*path))
                        .and_then(|s| s.fields.last())
                    else {
                        return unsupported(node, "a byte tail without its field");
                    };
                    x = c::TmTree::Field {
                        t: Arc::new(x),
                        f: name.clone(),
                    };
                }
                let body = self.measure_bytes(node, ty, x, false, false)?;
                assocs.push(t_::lam(self.snapshot_type(node, i.self_ty)?, body));
                continue;
            }
            if n == super::RECEIVER_FITS {
                let ty = i.byte_tail.unwrap_or(i.self_ty);
                let body = self.measure_bytes(node, ty, t_::bound(0), true, false)?;
                assocs.push(t_::lam(t_::c("Nat", &[]), body));
                continue;
            }
            if let Some((s, m)) = super::super_assoc(n) {
                assocs.push(self.super_assoc_value(node, i, s, m)?);
                continue;
            }
            if let Some(k) = super::argument_snapshot(n) {
                let Some(&u) = tr.args.get(k) else {
                    return unsupported(node, "an implementation without its trait's arguments");
                };
                assocs.push(self.snapshot_type(node, u)?);
                continue;
            }
            if let Some(m) = super::assoc_snapshot(n) {
                let Some((_, u)) = i.assoc_tys.iter().find(|(a, _)| a == m) else {
                    return unsupported(node, "an implementation without an associated type");
                };
                assocs.push(self.snapshot_type(node, *u)?);
                continue;
            }
            if let Some((_, u)) = i.assoc_tys.iter().find(|(m, _)| m == n) {
                assocs.push(self.image(node, *u)?);
                continue;
            }
            // an associated type with its own logical parameters: the
            // family of its value's models over theirs (`gen.assoc`)
            if let Some(a) = i.assoc_values.iter().find(|a| a.name == *n) {
                let locals = super::assoc_locals(i, a);
                let over = Types {
                    locals: Some(&locals),
                    arguments: None,
                    ..*self
                };
                let mut family = over.image(node, a.value)?;
                for l in a.indices.iter().rev() {
                    let local = &locals[l.0 as usize];
                    let domain = over.image(node, local.ty)?;
                    let Some(body) = super::trees::abstract_var(&family, &local.name, 0) else {
                        return unsupported(node, "an associated type's value over its parameters");
                    };
                    family = t_::lam(domain, body);
                }
                assocs.push(family);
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
        // what meets each supertrait whose dictionary the interface takes
        // (`core.check.trait`)
        for (s, _) in &iface.supers {
            let Some((_, r)) = i.super_impls.iter().find(|(p, _)| self.d.path_of(*p) == s) else {
                return unsupported(
                    node,
                    "an implementation not known to meet its trait's supertraits",
                );
            };
            args.push(self.met_by(node, i.self_ty, r)?);
        }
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
                let Some(default) = iface.defaults.get(m) else {
                    return unsupported(node, "an implementation without a logical member");
                };
                let mut at: Vec<_> = args.iter().chain(&fields).cloned().collect();
                for (of, k, _, _) in default_vars(self.env, iface) {
                    let ty = match of {
                        DefaultVar::Receiver => i.self_ty,
                        DefaultVar::Argument(j) => tr.args[j],
                        DefaultVar::Assoc(n) => match i.assoc_tys.iter().find(|(a, _)| a == n) {
                            Some((_, u)) => *u,
                            None => {
                                return unsupported(
                                    node,
                                    "an implementation without an associated type",
                                );
                            }
                        },
                    };
                    at.push(self.type_arg_terms(node, ty)?[k].clone());
                }
                let us = self
                    .env
                    .function_slots(default)
                    .iter()
                    .map(|&i| self.env.level_of(&at[i]))
                    .collect::<Vec<_>>();
                let value = t_::apps(t_::at_levels(default, us), at);
                fields.push(value);
                continue;
            };
            let f = self.d.path_of(*f);
            let mut vars = match own {
                Some(_) => self.own_generic_vars(f),
                None => vec![],
            };
            vars.extend(indices.iter().map(|x| x.to_string()));
            let field = if self.env.restated.contains(f) {
                super::restate::name(f)
            } else {
                f.to_string()
            };
            fields.push(t_::apps(
                t_::c(&field, &vec![1; self.env.function_slots(f).len()]),
                vars.into_iter().map(|x| c::TmTree::Var { x }),
            ));
        }
        let w = t_::apps(
            self.env
                .adt_const(&iface.name, &format!("{}.mk", iface.name), &args, None),
            args.into_iter().chain(fields),
        );
        Ok((w, assocs))
    }

    /// The value the implementation `i` has for the associated type `m` of
    /// its trait's supertrait `s`, as `s`'s interface takes it.
    fn super_assoc_value(
        &self,
        node: t::NodeId,
        i: &t::ImplDecl,
        s: &str,
        m: &str,
    ) -> R<c::TmTree> {
        if let Some(u) = super::super_type(self.d, i, s, m) {
            return self.image(node, u);
        }
        // one that `s`'s interface hides, or a family: from the witness of
        // what meets `s` here
        let Some((_, r)) = i.super_impls.iter().find(|(p, _)| self.d.path_of(*p) == s) else {
            return unsupported(
                node,
                "an implementation not known to meet its trait's supertraits",
            );
        };
        let at = (self.env.interfaces.get(s)).and_then(|si| si.assocs.iter().position(|n| n == m));
        let Some(at) = at else {
            return unsupported(node, "a supertrait's associated type in logic");
        };
        match r {
            t::ImplRef::Impl {
                path, args, impls, ..
            } => {
                let path = self.d.path_of(*path);
                let (_, mut values) =
                    self.witness_selected(node, path, &[i.self_ty], args, impls, None)?;
                Ok(values.swap_remove(at))
            }
            t::ImplRef::Bound(by, ty) => {
                let (mut args, _) = self.bound_witness(node, by, *ty, None)?;
                Ok(args.swap_remove(1 + by.args.len() + at))
            }
            t::ImplRef::Builtin { .. } => {
                unsupported(node, "a supertrait met by a built-in implementation")
            }
        }
    }

    /// What a trait's statement of a law names, at the implementation
    /// `imp` of the trait `tr`: each of the trait's parameters (the
    /// receiver's model, the trait's arguments and associated types) and
    /// each member of its witness, as the implementation's witness has
    /// them (`gen.trait.contract.restate`).
    fn law_instance(&self, node: t::NodeId, imp: &str, tr: &str) -> R<Vec<(String, c::TmTree)>> {
        let (Some((w, _)), Some(iface)) =
            (self.env.witnesses.get(imp), self.env.interfaces.get(tr))
        else {
            return unsupported(
                node,
                "a restated law of an implementation without a witness",
            );
        };
        let mut args = vec![];
        let mut t = w;
        while let c::TmTree::App { f, a } = t {
            args.push((**a).clone());
            t = f;
        }
        args.reverse();
        let names = iface
            .params
            .iter()
            .cloned()
            .chain(iface.members.iter().map(|(m, _)| field_var(m)));
        if args.len() != iface.params.len() + iface.members.len() {
            return unsupported(
                node,
                "a restated law of an implementation without a witness",
            );
        }
        Ok(names.zip(args).collect())
    }

    /// The variables a generic declaration's binders are, in its own
    /// scope as Core gives them (`generic_binders`, `Kernel.scopeContext`):
    /// each type parameter's model, then for each bound whose trait has
    /// logical members the associated types it does not fix and its
    /// witness.
    pub(super) fn own_generic_vars(&self, path: &str) -> Vec<String> {
        let mut out = self.parameter_vars(path);
        out.extend(self.bound_vars(path));
        out
    }

    /// Whether the generic declaration `path` takes its type parameter `a`
    /// as a run-time function does, by its own variables: an
    /// implementation's (`Env::runtime_params`), and each of a struct's own
    /// model function (`types.logical.model.replace`).
    fn takes_type_vars(&self, path: &str, a: &str) -> bool {
        let runtime = self.env.runtime_params.get(path);
        self.env.own_model_fns.contains(path) || runtime.is_some_and(|r| r.iter().any(|x| x == a))
    }

    /// How much the generic declaration `path` takes of such a type
    /// parameter `a`: a struct's own model function takes all of it.
    fn used_of(&self, path: &str, a: &str) -> Used {
        match self.env.own_model_fns.contains(path) {
            true => Used::All,
            false => super::used_params::of_param(self.env.used_params.get(path), a),
        }
    }

    /// Those of [`Self::own_generic_vars`] that are the parameters' own.
    fn parameter_vars(&self, path: &str) -> Vec<String> {
        let mut out = vec![];
        let Some(generics) = self.env.logic_generics.get(path) else {
            return out;
        };
        for g in generics {
            let a = &g.name;
            if g.r#const {
                out.extend(const_vars(a));
                continue;
            }
            if self.takes_type_vars(path, a) {
                let uses = self.used_of(path, a);
                out.extend(uses.taken(type_vars(a)));
                if uses == Used::Storage {
                    out.push(k::storage_name(a));
                }
                continue;
            }
            out.push(k::model_name(a));
        }
        out
    }

    /// Those of [`Self::own_generic_vars`] that the parameters' bounds
    /// bring.
    pub(super) fn bound_vars(&self, path: &str) -> Vec<String> {
        let mut out = vec![];
        let Some(generics) = self.env.logic_generics.get(path) else {
            return out;
        };
        for super::LogicGeneric {
            name: a, bounds, ..
        } in generics
        {
            let trs: Vec<&str> = bounds.iter().map(|(tr, _)| tr.as_str()).collect();
            for j in self.dict_order(&trs) {
                let (tr, fixed) = &bounds[j];
                // the slot of a second application of one trait
                let index = bounds[..j].iter().filter(|(i, _)| i == tr).count();
                let runtime_a = self.takes_type_vars(path, a);
                let Some(iface) = self.env.interfaces.get(tr) else {
                    for n in self.open_assocs(tr, fixed) {
                        let x = k::assoc_name(a, &k::slot_trait(tr, index), n);
                        match runtime_a {
                            true => out.extend(self.assoc_vars(tr, n, type_vars(&x))),
                            false => out.push(k::model_name(&x)),
                        }
                    }
                    continue;
                };
                for n in iface.assocs.iter().filter(|n| {
                    !fixed.contains(n)
                        && super::argument_snapshot(n).is_none()
                        && super::assoc_snapshot(n).is_none()
                        && super::super_assoc(n).is_none()
                }) {
                    let x = k::assoc_name(a, &k::slot_trait(tr, index), n);
                    if runtime_a {
                        // hidden snapshot types are no binders of a
                        // run-time parameter's.
                        if n.starts_with('$') {
                            continue;
                        }
                        out.extend(self.assoc_vars(tr, n, type_vars(&x)));
                        continue;
                    }
                    out.push(k::model_name(&x));
                }
                out.push(k::dict_name(a, &k::slot_trait(&self.core_name(tr), index)));
            }
        }
        out.extend(self.where_vars(path).into_iter().filter_map(|(_, x)| x));
        out
    }

    /// The associated types that a bound on the trait `tr`, which has no
    /// interface, leaves open: it fixes `fixed`. A generic logic fn takes
    /// each as it takes those of a trait with one. `Model` leaves none: every
    /// type has a model, which the parameter itself brings.
    fn open_assocs<'b>(
        &'b self,
        tr: &str,
        fixed: &'b [String],
    ) -> impl Iterator<Item = &'b String> + 'b {
        let all = match tr {
            super::MODEL => &[][..],
            _ => self.env.trait_assocs.get(tr).map_or(&[][..], |ns| ns),
        };
        all.iter().filter(move |n| !fixed.contains(n))
    }

    /// The associated types that the trait `tr` itself declares.
    fn run_time_assocs(&self, tr: &str) -> impl Iterator<Item = &String> {
        let all = match self.env.interfaces.get(tr) {
            Some(i) => &i.assocs[..],
            None => self.env.trait_assocs.get(tr).map_or(&[][..], |ns| ns),
        };
        (all.iter()).filter(|n| !n.starts_with('$') && super::super_assoc(n).is_none())
    }

    /// The witness `w` of the implementation `i` as a definition over its
    /// type parameters and their bounds' witnesses: its type, the trait's
    /// interface at what `w` gives its constructor before the members, and
    /// its value.
    pub(super) fn witness_definition(
        &self,
        node: t::NodeId,
        iface: &super::Interface,
        i: &t::ImplDecl,
        w: c::TmTree,
    ) -> R<(c::TmTree, c::TmTree)> {
        let Some((_, _, args)) = super::trees::spine(&w) else {
            return unsupported(node, "a generic implementation of this form");
        };
        let args = &args[..args.len() - iface.members.len()];
        // both are open over the implementation's own variables
        let binders = self.generic_binders(node, &i.type_params)?;
        let own = self.own_generic_vars(self.d.path_of(self.d.path));
        if own.len() != binders.len() {
            return unsupported(node, "a generic implementation of this form");
        }
        let named: Vec<(String, c::TmTree)> = own
            .into_iter()
            .zip(binders.iter().map(|(x, _)| t_::var(x)))
            .collect();
        let (_, levels, _) = super::trees::spine(&w).unwrap();
        let mut ty = t_::apps(
            t_::at_levels(&iface.name, levels.to_vec()),
            args.iter().copied().cloned(),
        )
        .subst(&named);
        let mut value = w.subst(&named);
        for (x, domain) in binders.iter().rev() {
            let (Some(t), Some(v)) = (
                super::trees::abstract_var(&ty, x, 0),
                super::trees::abstract_var(&value, x, 0),
            ) else {
                return unsupported(node, "a generic implementation of this form");
            };
            // a bound on a parameter's model names that model as `w` does
            let domain = domain.subst(&named);
            ty = pi(domain.clone(), t);
            value = c::TmTree::Lam {
                domain: Arc::new(domain),
                body: Arc::new(v),
            };
        }
        Ok((ty, value))
    }

    /// The order of a type parameter's bounds, on the traits `trs`, that
    /// its binders take (`generic_binders`), as Core's scope gives them
    /// (`Kernel.dictOrder`): each bound after the bounds whose
    /// dictionaries or associated types its trait's interface takes,
    /// otherwise as written.
    pub(super) fn dict_order(&self, trs: &[&str]) -> Vec<usize> {
        fn visit(tys: &Types<'_>, trs: &[&str], j: usize, fuel: usize, out: &mut Vec<usize>) {
            if out.contains(&j) {
                return;
            }
            if fuel > 0
                && let Some(iface) = tys.env.interfaces.get(trs[j])
            {
                let typed = iface.assocs.iter().filter_map(|n| super::super_assoc(n));
                let supers = iface.supers.iter().map(|(s, _)| s.as_str());
                for s in supers.chain(typed.map(|(s, _)| s)) {
                    if let Some(i) = trs.iter().position(|t| *t == s) {
                        visit(tys, trs, i, fuel - 1, out);
                    }
                }
            }
            if !out.contains(&j) {
                out.push(j);
            }
        }
        let mut out = vec![];
        for j in 0..trs.len() {
            visit(self, trs, j, trs.len(), &mut out);
        }
        out
    }

    /// The indices of the implementation `path` that its types fix, by
    /// name, with the terms they take at the types `at`: the receiver's,
    /// then the trait's arguments' where they are known
    /// (`core.check.trait`).
    pub(super) fn impl_index_terms(
        &self,
        node: t::NodeId,
        path: &str,
        at: &[t::TyId],
    ) -> R<Vec<(String, c::TmTree)>> {
        let Some(indices) = self.env.impl_indices.get(path) else {
            return Ok(vec![]);
        };
        indices
            .iter()
            .filter(|x| x.of_trait.is_none())
            .map(|x| {
                let known = x
                    .place
                    .as_ref()
                    .and_then(|place| super::index_at(self.d, at, place))
                    .filter(|&id| !matches!(self.d.term(id).kind, t::ExprKind::Hole));
                match known {
                    Some(id) => Ok((x.name.clone(), self.index_tm(node, id)?)),
                    None => unsupported(
                        node,
                        "an implementation for a type with an index left to find here",
                    ),
                }
            })
            .collect()
    }

    /// `t`, what the implementations `callee` selects give, where `s`
    /// stands. The indices of the types they are selected at
    /// ([`Self::impl_index_terms`]) name this declaration's logical
    /// parameters, which a logic fn's body reads as its binders.
    fn at_binders(&self, t: c::TmTree, callee: &t::Callee, s: &Scope) -> c::TmTree {
        fn indexed(env: &super::Env, d: &t::TypedDecl, impls: &[t::ImplRef]) -> bool {
            impls.iter().any(|r| match r {
                t::ImplRef::Impl { path, impls, .. } => {
                    env.impl_indices.contains_key(d.path_of(*path)) || indexed(env, d, impls)
                }
                _ => false,
            })
        }
        let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.d.kind else {
            return t;
        };
        if !indexed(self.env, self.d, &callee.impls) {
            return t;
        }
        let here: Vec<(String, c::TmTree)> = f
            .generic
            .iter()
            .filter_map(|&(x, _)| Some((s.names[x.0 as usize].clone(), s.local_at(x)?)))
            .collect();
        if here.is_empty() {
            t
        } else {
            super::holes::subst_under(&t, &here)
        }
    }

    /// The witness of the generic implementation `path` selected at the
    /// types `at` ([`Self::impl_index_terms`]), its type arguments `args`,
    /// its bounds met by `impls`, and its associated types there
    /// (`core.check.trait`): its open witness with its parameters'
    /// variables replaced as a call of a generic logic fn passes them, and
    /// its indices as `at` fixes them.
    pub(super) fn witness_selected(
        &self,
        node: t::NodeId,
        path: &str,
        at: &[t::TyId],
        args: &[t::TyId],
        impls: &[t::ImplRef],
        interface: Option<&str>,
    ) -> R<(c::TmTree, Vec<c::TmTree>)> {
        let Some((w, assocs)) = self.env.witnesses.get(path) else {
            return unsupported(node, "an implementation whose logical members do not lower");
        };
        let terms: Vec<&c::TmTree> = std::iter::once(w).chain(assocs).collect();
        let mut out = self.at_selected(node, path, at, args, impls, interface, &terms)?;
        let assocs = out.split_off(1);
        Ok((out.remove(0), assocs))
    }

    /// `terms`, over the parameters and indices of the implementation `path`
    /// at the types `at`, for the types `args` with their bounds met by
    /// `impls`.
    #[expect(clippy::too_many_arguments)]
    fn at_selected(
        &self,
        node: t::NodeId,
        path: &str,
        at: &[t::TyId],
        args: &[t::TyId],
        impls: &[t::ImplRef],
        interface: Option<&str>,
        terms: &[&c::TmTree],
    ) -> R<Vec<c::TmTree>> {
        let indices = self.impl_index_terms(node, path, at)?;
        if args.is_empty() && indices.is_empty() {
            return Ok(terms.iter().map(|u| (*u).clone()).collect());
        }
        let callee = t::Callee {
            outputs: vec![],
            item: self.d.path,
            types: args.to_vec(),
            logical: vec![],
            impls: impls.to_vec(),
            agree: Vec::new(),
        };
        let vals = self.generic_args(node, path, &callee, interface)?;
        let vars = self.own_generic_vars(path);
        if vars.len() != vals.len() {
            return unsupported(node, "a generic implementation at these arguments");
        }
        let mut inst: Vec<(String, c::TmTree)> =
            vars.into_iter().zip(vals).chain(indices).collect();
        // A bound also gives its trait's supertraits, whose dictionaries are
        // no binders of the implementation unless it writes them.
        let mut supplied = impls.iter();
        let generics = self.env.logic_generics.get(path).into_iter().flatten();
        for (g, u) in generics.zip(args) {
            for (tr, _) in &g.bounds {
                let Some(r) = supplied.next() else {
                    return unsupported(node, "a missing bound on a generic implementation");
                };
                for s in self.env.supers_of(tr) {
                    let x = k::dict_name(&g.name, &self.core_name(s));
                    if self.env.interfaces.contains_key(s)
                        && !inst.iter().any(|(y, _)| *y == x)
                        && terms.iter().any(|t| t.any_var(&|v| v == x))
                    {
                        inst.push((x, self.super_witness(node, r, *u, s)?));
                    }
                }
            }
        }
        let vars = self.level_binders();
        let sub = |u: &&c::TmTree| {
            let mut t = super::holes::subst_under(u, &inst);
            self.env.field_levels(&mut t, &vars);
            t
        };
        Ok(terms.iter().map(sub).collect())
    }

    /// The witness of the supertrait `s` that `r`, what meets a bound of
    /// `at` on a subtrait of it, gives with it.
    fn super_witness(&self, node: t::NodeId, r: &t::ImplRef, at: t::TyId, s: &str) -> R<c::TmTree> {
        match r {
            t::ImplRef::Impl {
                path, args, impls, ..
            } => {
                let path = self.d.path_of(*path);
                let met = self.env.super_witnesses.get(path);
                let Some((_, w)) = met.and_then(|met| met.iter().find(|(p, _)| p == s)) else {
                    return unsupported(
                        node,
                        "an implementation not known to meet its trait's supertraits",
                    );
                };
                let mut out = self.at_selected(node, path, &[at], args, impls, None, &[w])?;
                Ok(out.remove(0))
            }
            t::ImplRef::Bound(by, ty)
                if self.direct_bound(node, *ty, self.d.path_of(by.r#trait))? =>
            {
                let a = self.bound_param(*ty).expect("the parameter of a bound");
                Ok(c::TmTree::Var {
                    x: k::dict_name(a, &self.core_name(s)),
                })
            }
            _ => unsupported(node, "a supertrait of an indirect bound"),
        }
    }

    /// What meets the supertraits with interfaces of the trait that `i`
    /// implements, those known so far, and whether that is all of them.
    pub(super) fn super_witnesses(
        &self,
        node: t::NodeId,
        i: &t::ImplDecl,
    ) -> (Vec<(String, c::TmTree)>, bool) {
        let mut met = vec![];
        let mut all = true;
        for (p, r) in &i.super_impls {
            let s = self.d.path_of(*p);
            if !self.env.interfaces.contains_key(s) {
                continue;
            }
            match self.met_by(node, i.self_ty, r) {
                Ok(w) => met.push((s.to_string(), w)),
                Err(_) => all = false,
            }
        }
        (met, all)
    }

    /// The witness of what meets a supertrait of the trait implemented for
    /// `at`.
    fn met_by(&self, node: t::NodeId, at: t::TyId, r: &t::ImplRef) -> R<c::TmTree> {
        match r {
            t::ImplRef::Impl {
                path, args, impls, ..
            } => Ok(self
                .witness_selected(node, self.d.path_of(*path), &[at], args, impls, None)?
                .0),
            t::ImplRef::Bound(by, ty) => Ok(self.bound_witness(node, by, *ty, None)?.1),
            _ => unsupported(node, "a supertrait met by a built-in implementation"),
        }
    }

    /// The terms of the associated type `n` of the implementation
    /// `path` selected at the type `at` with the arguments `args`
    /// ([`Env::assoc_terms`]), as [`Self::witness_selected`] instantiates its
    /// witness.
    #[expect(clippy::too_many_arguments)]
    pub(super) fn assoc_terms_selected(
        &self,
        node: t::NodeId,
        path: &str,
        at: t::TyId,
        args: &[t::TyId],
        impls: &[t::ImplRef],
        interface: Option<&str>,
        n: &str,
    ) -> R<[c::TmTree; 8]> {
        let found = self.env.assoc_terms.get(path);
        let Some((_, terms)) = found.and_then(|ts| ts.iter().find(|(m, _)| m == n)) else {
            if let Some(waits) = self.waits {
                waits.set(true);
            }
            return unsupported(node, "an implementation without an associated type");
        };
        let terms = terms.each_ref();
        let out = self.at_selected(node, path, &[at], args, impls, interface, &terms)?;
        Ok(out.try_into().expect("a term for each"))
    }

    /// The terms of the associated type `n` of what `r` meets a bound with
    /// at the type `at`: those of the implementation
    /// ([`Self::assoc_terms_selected`]), or what a bound in scope says of it.
    fn assoc_terms_met(
        &self,
        node: t::NodeId,
        r: &t::ImplRef,
        at: t::TyId,
        interface: Option<&str>,
        n: &str,
    ) -> R<[c::TmTree; 8]> {
        match r {
            t::ImplRef::Impl {
                path, args, impls, ..
            } => {
                let p = self.d.path_of(*path);
                self.assoc_terms_selected(node, p, at, args, impls, interface, n)
            }
            t::ImplRef::Bound(by, ty) => {
                let Some(a) = self.bound_param(*ty) else {
                    return unsupported(node, "a bound met by a `where` bound in logic");
                };
                let tr = self.d.path_of(by.r#trait);
                match self.assoc_binding(a, tr, &by.args, n) {
                    Some(u) => self.type_arg_terms(node, u),
                    None => {
                        let u = self.assoc_term(node, a, tr, &by.args, n)?;
                        self.assoc_terms_of_bound(node, u)
                    }
                }
            }
            t::ImplRef::Builtin { .. } => {
                unsupported(node, "an associated type of a built-in implementation")
            }
        }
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
                        let (wit, assocs) =
                            self.witness_selected(node, path, &[], args, impls, None)?;
                        Ok((Some(wit), assocs))
                    }
                    None if !w.field && w.assocs.is_empty() => Ok((None, vec![])),
                    None => {
                        unsupported(node, "an implementation whose logical members do not lower")
                    }
                }
            }
            t::ImplRef::Bound(by, ty) if w.field => {
                let (args, dict) = self.bound_witness(node, by, *ty, None)?;
                // the bound's associated types, between its arguments and
                // its supertraits' dictionaries
                let assocs = args
                    .iter()
                    .skip(1 + by.args.len())
                    .take(w.assocs.len())
                    .cloned()
                    .collect();
                Ok((Some(dict), assocs))
            }
            _ => unsupported(
                node,
                "a `where` bound met by a generic or built-in implementation",
            ),
        }
    }

    /// An inductive type of the kernel with the parameters `typed` and the
    /// constructors `ctors` (`core.decl.inductive`). Each parameter's type
    /// is over the parameters before it, by name or as binders: a `const`
    /// parameter is a `Nat`, an associated type with its own logical
    /// parameters is a family (`gen.assoc`), and a trait's interface also
    /// takes its supertraits' dictionaries (`core.check.trait`).
    pub(super) fn inductive_over(
        &self,
        st: &mut proverb_store::terms::Store,
        name: &str,
        typed: &[(String, c::TmTree)],
        ctors: Vec<super::LogicalCtor>,
    ) -> R<proverb_core::proof_kernel::Inductive> {
        use proverb_core::proof_kernel::Level;
        use proverb_core::proof_kernel::{Ctor, Inductive, Term};
        let node = self.d.node;
        let mut typed = typed.to_vec();
        let slots = self.env.adt_slots(name);
        let levels: Vec<_> = (0..slots.len() as u32).map(Level::param).collect();
        let mut vars = vec![];
        for (&i, u) in slots.iter().zip(&levels) {
            let Some((x, c::TmTree::Sort { u: domain })) = typed.get_mut(i) else {
                return unsupported(node, "an inductive level parameter without a type binder");
            };
            *domain = u.clone();
            vars.push((x.clone(), u.clone()));
        }
        let mut ctors = ctors;
        if !vars.is_empty() || name.ends_with(".interface") || name.ends_with(".model") {
            for (_, ty) in &mut typed {
                self.env.field_levels(ty, &vars);
            }
            for (_, fields) in &mut ctors {
                for (_, ty) in fields {
                    self.env.field_levels(ty, &vars);
                }
            }
        }
        let result_level = if name.ends_with(".interface") && !levels.is_empty() {
            levels.iter().cloned().reduce(Level::join)
        } else {
            None
        };
        let params: Vec<String> = typed.iter().map(|(p, _)| p.clone()).collect();
        let params = &params[..];
        // a parameter over the large types makes what it holds large
        let carriers: Vec<&str> = typed
            .iter()
            .filter(|(_, ty)| *ty == c::TmTree::Sort { u: 2.into() })
            .map(|(p, _)| p.as_str())
            .collect();
        let level = if self.env.large_types.contains(name)
            || ctors
                .iter()
                .any(|(_, fs)| fs.iter().any(|(_, ty)| self.env.large_over(ty, &carriers)))
        {
            2
        } else {
            1
        };
        // a field may be the snapshot of a struct with type parameters at
        // another's model
        let known = self.env.type_decls();
        let domains = typed
            .iter()
            .enumerate()
            .map(|(j, (_, ty))| {
                t_::lower_under_at(st, known, &params[..j], ty).or_else(|_| {
                    unsupported(node, "a logical type the proof checker does not represent")
                })
            })
            .collect::<R<Vec<Term>>>()?;
        let over_params = |mut t: Term| {
            for domain in domains.iter().rev() {
                t = Term::Pi {
                    domain: Box::new(domain.clone()),
                    body: Box::new(t),
                };
            }
            t
        };
        let whole = t_::apps(
            t_::at_levels(name, levels.clone()),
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
                        domain: Arc::new(f.clone()),
                        body: Arc::new(
                            super::trees::abstract_var(&body, &field_var(n), 0).unwrap_or(body),
                        ),
                    });
                // Lower under the actual domains. Names alone lose the sort
                // needed by snapshots and products inside a field.
                let closed = typed.iter().rev().fold(ty, |body, (x, domain)| {
                    let body = super::trees::abstract_var(&body, x, 0).unwrap_or(body);
                    t_::pi(domain.clone(), body)
                });
                let ty = t_::lower_under_at(st, known, &[], &closed).or_else(|_| {
                    unsupported(node, "a logical type the proof checker does not represent")
                })?;
                Ok(Ctor {
                    name: format!("{name}.{c}"),
                    r#type: ty.into(),
                })
            })
            .collect::<R<Vec<_>>>()?;
        Ok(Inductive {
            group: vec![],
            level_params: levels.len() as u32,
            name: name.to_string(),
            params: params.len() as u32,
            r#type: over_params(Term::Sort {
                level: if let Some(u) = result_level {
                    if level == 2 { u.join(Level::Num(2)) } else { u }
                } else if levels.is_empty() {
                    level.into()
                } else {
                    self.env.level_of(&t_::at_levels(name, levels.clone()))
                },
            })
            .into(),
            ctors,
            after: None,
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

/// A trait witness currently being constructed. Only its projections
/// can be used. Preserve the identity of this dictionary even if a
/// different type has the same model as Self.
struct PartialWitness<'t, 'a> {
    tys: &'t Types<'a>,
    node: t::NodeId,
    dict: String,
    fields: Vec<(c::TmTree, String)>,
    active: Vec<String>,
}

impl PartialWitness<'_, '_> {
    fn specialize(&mut self, path: &str, args: &[&c::TmTree]) -> R<c::TmTree> {
        use c::TmTree as T;
        let Some(def) = self.tys.definition(path) else {
            return unsupported(self.node, "a helper whose proof is not available");
        };
        if def.level != 0
            || !def.holes.is_empty()
            || def.elided
            || def.fuel.is_some()
            || def.recursive
            || self.active.iter().any(|p| p == path)
        {
            return unsupported(self.node, "a helper requiring the complete trait witness");
        }
        let Some((mut ty, mut value)) = super::holes::instantiate_prefix(&def.ty, &def.value, args)
        else {
            return unsupported(self.node, "a helper with an incomplete generic application");
        };
        self.active.push(path.to_owned());
        self.abstract_fields(&mut ty)?;
        self.abstract_fields(&mut value)?;
        self.active.pop();
        Ok(T::LetE {
            ty: Arc::new(ty),
            value: Arc::new(value),
            body: Arc::new(T::Bound { i: 0 }),
        })
    }

    fn abstract_fields(&mut self, term: &mut c::TmTree) -> R<()> {
        use c::TmTree as T;
        // Projections have only free names, so matching under a binder
        // needs no index adjustment.
        if let Some((_, x)) = self.fields.iter().find(|(proj, _)| proj == term) {
            if let Some(owner) = self
                .tys
                .env
                .members
                .get(self.tys.d.path_of(self.tys.d.path))
                && *x == field_var(&owner.name)
            {
                let chain = self
                    .active
                    .iter()
                    .map(|path| path.rsplit("::").next().unwrap_or(path))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(super::Unsupported {
                    node: self.node,
                    file: None,
                    construct: "a circular logical default".into(),
                    diagnostic: Some(super::SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::PROOF_NOT_FOUND.0,
                        message: super::SourceMessage::Plain(
                            "this logical default calls itself through helpers",
                        ),
                        help: format!(
                            "The following helpers need this same law: {chain}. Use an independently established law."
                        ),
                    }),
                    internal: false,
                });
            }
            *term = T::Var { x: x.clone() };
            return Ok(());
        }
        // Follow forwarding only to the last incomplete dictionary in
        // the application spine. All later arguments remain applications.
        if let T::App { a, .. } = term
            && matches!(&**a, T::Var {x} if *x == self.dict)
            && let Some((path, [], args)) = super::trees::spine(term)
        {
            *term = self.specialize(path, &args)?;
            return Ok(());
        }
        match term {
            T::App { f, a } | T::Lam { domain: f, body: a } | T::Pi { domain: f, body: a } => {
                self.abstract_fields(Arc::make_mut(f))?;
                self.abstract_fields(Arc::make_mut(a))?;
            }
            T::LetE { ty, value, body } => {
                self.abstract_fields(Arc::make_mut(ty))?;
                self.abstract_fields(Arc::make_mut(value))?;
                self.abstract_fields(Arc::make_mut(body))?;
            }
            _ if term.any_var(&|x| x == self.dict) => {
                return unsupported(self.node, "a helper requiring the complete trait witness");
            }
            _ => {}
        }
        Ok(())
    }
}

/// In the declared type of a field, references to siblings have
/// private names. Build the index once per telescope, only on demand.
fn field_positions(fields: &[(String, c::TmTree)]) -> BTreeMap<String, usize> {
    fields
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (field_var(name), i))
        .collect()
}

fn map_siblings(
    ty: &c::TmTree,
    positions: &BTreeMap<String, usize>,
    mut at: impl FnMut(usize, u32) -> c::TmTree,
) -> c::TmTree {
    ty.map(0, &mut |part, depth| match part {
        c::TmTree::Var { x } => t_::Part::Is(positions.get(x).map(|&i| at(i, depth))),
        _ => t_::Part::Within,
    })
}

/// Introduce the constructor fields around a match arm. A dependent
/// field refers to the earlier binders of this same arm.
fn bind_constructor_fields(
    fields: &[(String, c::TmTree)],
    inst: &[(String, c::TmTree)],
    mut minor: c::TmTree,
) -> c::TmTree {
    let mut positions = None;
    for (i, (_, ty)) in fields.iter().enumerate().rev() {
        let mut domain = ty.subst(inst);
        if ty.any_var(&|x| x.starts_with("$field::")) {
            let by_name = positions.get_or_insert_with(|| field_positions(fields));
            domain = map_siblings(&domain, by_name, |j, d| c::TmTree::Bound {
                i: (i - 1 - j) as u32 + d,
            });
        }
        minor = c::TmTree::Lam {
            domain: Arc::new(domain),
            body: Arc::new(minor),
        };
    }
    minor
}

/// Project a logical proof with its proposition at the same receiver.
/// A later proof can name several earlier proofs, possibly repeatedly.
/// Bind each needed getter once, in declaration order, outside the
/// recursor motives. Expanding paths recursively duplicates diamonds.
fn project_evidence(
    env: &super::Env,
    path: &str,
    adt: &super::LogicalAdt,
    fields: &[(String, c::TmTree)],
    args: &[c::TmTree],
    at: usize,
    b: c::TmTree,
) -> c::TmTree {
    use super::holes::{instantiate, shift, subst_under};
    use t_::{app, apps, bound, lam, pi};
    let names = field_positions(fields);
    let mut needed = vec![false; at + 1];
    needed[at] = true;
    for i in (0..=at).rev() {
        if needed[i] {
            fields[i].1.map(0, &mut |part, _| {
                if let c::TmTree::Var { x } = part
                    && let Some(&j) = names.get(x)
                    && j < i
                {
                    needed[j] = true;
                }
                t_::Part::Within
            });
        }
    }
    let mut bindings = Vec::new();
    let mut slots = vec![0; at + 1];
    let whole = apps(env.adt_const(path, path, args, None), args.iter().cloned());
    let inst: Vec<_> = adt
        .params
        .iter()
        .cloned()
        .zip(args.iter().cloned())
        .collect();
    for (i, _) in needed.iter().enumerate().filter(|(_, used)| **used) {
        let n = bindings.len() as u32;
        let domain = shift(&whole, n);
        let ty = shift(&subst_under(&fields[i].1, &inst), n + 1);
        let result = map_siblings(&ty, &names, |j, depth| {
            app(bound(n - slots[j] + depth), bound(depth))
        });
        let level = if adt.proofs.get(i) == Some(&true) {
            0
        } else {
            1 + u32::from(env.large(&fields[i].1))
        };
        let minor = bind_constructor_fields(fields, &inst, bound((fields.len() - i - 1) as u32));
        let motive = lam(domain.clone(), result.clone());
        let get = apps(
            env.adt_const(path, &format!("{path}.rec"), args, Some(level)),
            args.iter()
                .map(|a| shift(a, n))
                .chain([motive, shift(&minor, n)]),
        );
        if i == at {
            let receiver = shift(&b, n);
            let mut prop = instantiate(&result, &receiver);
            let mut proof = app(get, receiver);
            for (ty, value) in bindings.into_iter().rev() {
                let wrap = |body| c::TmTree::LetE {
                    ty: Arc::clone(&ty),
                    value: Arc::clone(&value),
                    body: Arc::new(body),
                };
                prop = wrap(prop);
                proof = wrap(proof);
            }
            return c::TmTree::LetE {
                ty: Arc::new(prop),
                value: Arc::new(proof),
                body: Arc::new(bound(0)),
            };
        }
        slots[i] = n;
        bindings.push((Arc::new(pi(domain, result)), Arc::new(get)));
    }
    unreachable!("the requested field is needed")
}

/// The field `at` of `b`, a value of the logical structure `path` at
/// `args`, by its recursor, whose one minor premise returns that field.
/// A field whose type names earlier fields has them projected from the
/// same value. `proofs` marks the fields whose values are proofs, which
/// the recursor eliminates into `Prop` (none when it is empty).
pub(super) fn project_field(
    env: &super::Env,
    (path, params): (&str, &[String]),
    fields: &[(String, c::TmTree)],
    proofs: &[bool],
    args: &[c::TmTree],
    at: usize,
    b: c::TmTree,
) -> c::TmTree {
    use super::holes::{shift, subst_under};
    // The parameters at `args`, moved under `by` binders.
    let under = |by| -> Vec<(String, c::TmTree)> {
        let args = args.iter().map(|a| shift(a, by));
        params.iter().cloned().zip(args).collect()
    };
    let mut minor = c::TmTree::Bound {
        i: (fields.len() - 1 - at) as u32,
    };
    for (i, (name, ty)) in fields.iter().enumerate().rev() {
        let body = super::trees::abstract_var(&minor, &field_var(name), 0).unwrap_or(minor);
        minor = c::TmTree::Lam {
            // under the fields before it
            domain: Arc::new(subst_under(ty, &under(i as u32))),
            body: Arc::new(body),
        };
    }
    let whole = t_::apps(env.adt_const(path, path, args, None), args.iter().cloned());
    // The field's type at the motive's value: the earlier fields it names
    // projected from that value.
    let mut at_d = under(1);
    let shifted: Vec<c::TmTree> = args.iter().map(|a| shift(a, 1)).collect();
    let ty = &fields[at].1;
    for (i, (name, _)) in fields[..at].iter().enumerate() {
        let x = field_var(name);
        if ty.any_var(&|y| y == x) {
            let p = project_field(
                env,
                (path, params),
                fields,
                proofs,
                &shifted,
                i,
                c::TmTree::Bound { i: 0 },
            );
            at_d.push((x, p));
        }
    }
    let motive = c::TmTree::Lam {
        domain: Arc::new(whole),
        body: Arc::new(subst_under(ty, &at_d)),
    };
    let level = if proofs.get(at).copied().unwrap_or(false) {
        0
    } else {
        1 + u32::from(env.large(&subst_under(ty, &under(0))))
    };
    let nested = env.logical_adts.get(path).filter(|a| a.nested);
    let rec = match nested {
        Some(a) => a.eliminator(
            a.for_cases(),
            path,
            env.adt_levels(path, args),
            level.into(),
        ),
        None => env.adt_const(path, &format!("{path}.rec"), args, Some(level)),
    };
    t_::apps(rec, args.iter().cloned().chain([motive, minor, b]))
}

/// The logical member `name` of the interface at `args`, one for each of
/// its parameters, projected from its witness `w`.
pub(super) fn project_interface(
    env: &super::Env,
    interface: &super::Interface,
    name: &str,
    args: &[c::TmTree],
    w: c::TmTree,
) -> Option<c::TmTree> {
    let at = interface.members.iter().position(|(n, _)| n == name)?;
    Some(interface.projection(env, args, at, w))
}

impl super::Interface {
    /// The member `at` of the witness `w` of the interface at `args`: its
    /// projection over the interface's parameters, made once, at `args`.
    pub(super) fn projection(
        &self,
        env: &super::Env,
        args: &[c::TmTree],
        at: usize,
        w: c::TmTree,
    ) -> c::TmTree {
        let of = |args: &[c::TmTree], w| {
            let laws: Vec<bool> = (self.members.iter())
                .map(|(n, _)| self.laws.contains(n))
                .collect();
            let whole = (self.name.as_str(), &self.params[..]);
            project_field(env, whole, &self.members, &laws, args, at, w)
        };
        if args.len() != self.params.len() || !env.adt_slots(&self.name).is_empty() {
            let mut t = of(args, w);
            env.field_levels(&mut t, &[]);
            return t;
        }
        const WITNESS: &str = "$witness";
        let made = (self.projections.0)
            .get_or_init(|| self.members.iter().map(|_| OnceLock::new()).collect());
        let projection = made[at].get_or_init(|| {
            let vars: Vec<_> = (self.params.iter())
                .map(|x| c::TmTree::Var { x: x.clone() })
                .collect();
            of(&vars, c::TmTree::Var { x: WITNESS.into() })
        });
        let mut inst: Vec<_> = (self.params.iter().cloned())
            .zip(args.iter().cloned())
            .collect();
        inst.push((WITNESS.into(), w));
        super::holes::subst_under(projection, &inst)
    }
}

impl Types<'_> {
    /// Represent an erased tuple as a right-associated conjunction.
    /// Both the binder and each projection use these component propositions.
    fn evidence_parts(
        &self,
        node: t::NodeId,
        parts: &[t::TyId],
        s: &mut Scope,
    ) -> R<Vec<c::TmTree>> {
        parts
            .iter()
            .map(|&part| {
                let prop = self.entry_type(node, part, s)?;
                Ok(prop)
            })
            .collect()
    }

    /// Both sides of a source arrow refer to the surrounding scope.
    /// The anonymous argument appears only in Core, so shift the range
    /// once, after translating any propositions in that outer scope.
    fn arrow_component(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        mut scope: Option<&mut Scope>,
    ) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Arrow { param, ret } => Ok(pi(
                self.arrow_component(node, *param, scope.as_deref_mut())?,
                super::holes::shift(&self.arrow_component(node, *ret, scope)?, 1),
            )),
            t::Ty::Proof(p) => match scope {
                Some(s) => self.stated_or_term(*p, s),
                None => unsupported(node, "a proof outside its declaration scope"),
            },
            _ => self.logical_type(node, ty),
        }
    }

    pub(super) fn entry_type(&self, node: t::NodeId, ty: t::TyId, s: &mut Scope) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Proof(_) | t::Ty::Arrow { .. } => Ok(self.arrow_component(node, ty, Some(s))?),
            t::Ty::Tuple(parts) if t::is_evidence(&self.d.tys, ty) => {
                let props = self.evidence_parts(node, parts, s)?;
                Ok(conjunction(&props))
            }
            _ => self.logical_type(node, ty),
        }
    }

    /// The Core term of a typed term or proposition.
    pub(super) fn term(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        if !std::mem::take(&mut s.deciding) {
            return self.lowered(e, s);
        }
        use t::ExprKind as K;
        use t::LogicOp as O;
        // the forms whose parts a decider reads
        s.deciding = match &e.kind {
            K::LogicOp { op, .. } => {
                matches!(op, O::And | O::Or | O::Not | O::Implies | O::Iff)
            }
            K::If { .. }
            | K::Match { .. }
            | K::Matches { .. }
            | K::Block(_)
            | K::Quant { .. }
            | K::Unfold { .. } => true,
            _ => false,
        };
        let p = self.lowered(e, s)?;
        s.deciding = false;
        let p = match &e.kind {
            K::Same { callee, .. } => {
                super::deciding::decided_by(self.equality_decider(e.node, callee, &p, s)?, p)
            }
            K::Decided { call, by } => {
                super::deciding::decided_by(self.stated_decider(call, by, &p, s)?, p)
            }
            _ => p,
        };
        Ok(super::deciding::at(e.node, p))
    }

    /// The decider of `p`, an equation at a type whose `DecidableEq::same`
    /// decides it, which `callee` names (`logic.decide.forms`).
    fn equality_decider(
        &self,
        node: t::NodeId,
        callee: &t::Callee,
        p: &c::TmTree,
        s: &Scope,
    ) -> R<c::TmTree> {
        let path = self.d.path_of(callee.item);
        let (Some((owner, _)), Some(("Eq", _, args))) =
            (path.rsplit_once("::"), super::trees::spine(p))
        else {
            return unsupported(node, "an equation decided by no trait");
        };
        let evidence = self.generic_args(node, path, callee, s.interface.as_deref())?;
        let sides = args[1..].iter().map(|a| (*a).clone());
        Ok(t_::apps(
            t_::c(&super::declared::equality_name(owner), &[]),
            evidence.into_iter().chain(sides),
        ))
    }

    /// The decider of `p`, a `call` of a fn with `#[decidable(p)]`, for which
    /// `by` is the proof at the call's type arguments
    /// (`logic.decide.fn.proof`).
    fn stated_decider(
        &self,
        call: &t::Expr,
        by: &t::Callee,
        p: &c::TmTree,
        s: &Scope,
    ) -> R<c::TmTree> {
        let (t::ExprKind::Call { callee, .. }, Some((f, _, args))) =
            (&call.kind, super::trees::spine(p))
        else {
            return unsupported(call.node, "a decider of something other than a call");
        };
        let interface = s.interface.as_deref();
        let own = self.generic_args(call.node, self.d.path_of(callee.item), callee, interface)?;
        let proof = self.d.path_of(by.item);
        let evidence = self.generic_args(call.node, proof, by, interface)?;
        let Some(values) = args.get(own.len()..) else {
            return unsupported(call.node, "a call without its type arguments");
        };
        Ok(t_::apps(
            t_::c(&super::deciding::decider_name(f), &[]),
            evidence
                .into_iter()
                .chain(values.iter().map(|a| (*a).clone())),
        ))
    }

    fn lowered(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        use t::ExprKind as K;
        let goal = s.goal.take();
        match &e.kind {
            K::Lit(l) => self.lit(e, l),
            // the number it is, also where run-time code reads it as a
            // `usize`, whose model that is (`types.param.const.value`)
            K::ConstParam(n) => Ok(t_::var(n)),
            K::Local(x) if s.is_component(*x) && !self.logical_value(e.ty) => self.model(e, s),
            K::Local(x) => {
                if let Some(v) = s.local_at(*x) {
                    if let Some(due) = goal.as_ref().and_then(|g| self.declared(g))
                        && let Ok(known) = self.proof_type(e, &v, s)
                        && let Some(found) = self.declared(&known)
                        && found != due
                    {
                        return Err(self.other_proposition(e.node, found, due));
                    }
                    return Ok(v);
                }
                if s.logical.contains(x) {
                    return Ok(c::TmTree::Var {
                        x: s.names[x.0 as usize].clone(),
                    });
                }
                if matches!(self.d.ty(e.ty), t::Ty::Param(_)) {
                    return self.model(e, s);
                }
                // a run-time local of a logical type (a `Nat` a call
                // returned) holds its own snapshot and model
                if self.logical_value(e.ty) {
                    return self.snapshot(e, s);
                }
                // A run-time local read in logic is observed through its
                // model (`types.logical.model`, decision 4); the typed tree
                // does not wrap such a read.
                self.model(e, s)
            }
            K::Model(inner)
                if let t::Ty::Snap(word) = self.d.ty(inner.ty)
                    && matches!(self.d.ty(*word), t::Ty::Int(t::IntTy::Usize))
                    && matches!(self.d.ty(e.ty), t::Ty::Nat) =>
            {
                self.model_of(e.node, *word, self.term(inner, s)?)
            }
            K::Model(inner) => self.model(inner, s),
            K::Builtin { name, args } if name == "sequence.snapshot_index" => {
                let [base, index] = args.as_slice() else {
                    return unsupported(e.node, "a malformed snapshot index");
                };
                let t::Ty::Snap(ty) = self.d.ty(base.ty) else {
                    return unsupported(e.node, "an index into a non-snapshot");
                };
                let (elem, len) = match self.d.ty(*ty) {
                    t::Ty::Array { elem, len } => (*elem, Some(len_tm(len))),
                    t::Ty::Slice(elem) => (*elem, None),
                    _ => return unsupported(e.node, "a snapshot without elements"),
                };
                let value = self.term(base, s)?;
                let i = self.term(index, s)?;
                self.element(e.node, elem, len, value, i, s)
            }
            // Array snapshots are dependent pairs. Both projections
            // are ordinary terms checked by the proof kernel.
            K::Builtin { name, args }
                if matches!(name.as_str(), "array.snapshots" | "array.size") =>
            {
                let [base] = args.as_slice() else {
                    return unsupported(e.node, "a malformed array projection");
                };
                let place = match &base.kind {
                    K::Model(p) => &**p,
                    _ => base,
                };
                let t::Ty::Array { elem, len } = self.d.ty(place.ty) else {
                    return unsupported(e.node, "the snapshot of a non-array");
                };
                let elem = self.elements(e.node, *elem)?;
                let n = len_tm(len);
                let at = self.snapshot(place, s)?;
                Ok(if name == "array.size" {
                    t_::array_length(elem, n, at)
                } else {
                    t_::array_list(elem, n, at)
                })
            }
            K::ToInt(natural) => self.term(natural, s).map(t_::int_of_nat),
            K::Snap(inner) => self.snap(e, inner, s),
            K::Decide(p) => self.decide(p, s),
            // the kernel's constant at the proposition (`logic.classical`)
            K::Classical(p) => Ok(t_::app(t_::c("Prop.classical", &[]), self.term(p, s)?)),
            K::LogicOp { op, args } => self.logic_op(e, *op, args, s),
            K::Same { args, .. } => self.logic_op(e, t::LogicOp::StrictEq, args, s),
            K::Decided { call, .. } => self.term(call, s),
            K::Quant {
                quantifier: t::Quantifier::Forall,
                binders,
                body,
            } => self.forall(binders, body, s),
            K::Quant { binders, body, .. } => self.exists(e.node, binders, body, s),
            K::PropBuild {
                prop,
                arm,
                witnesses,
                proofs,
            } => self.build_proof(e, *prop, arm, witnesses, proofs, goal, s),
            K::FnItem(callee) if matches!(self.d.ty(e.ty), t::Ty::Arrow { .. }) => {
                let path = self.d.path_of(callee.item);
                self.only_called(e.node, path, s)?;
                let args = self.generic_args(e.node, path, callee, s.interface.as_deref())?;
                let args: Vec<_> = args
                    .into_iter()
                    .map(|a| self.at_binders(a, callee, s))
                    .collect();
                Ok(t_::apps(self.logical_constant(path, &args), args))
            }
            K::Size { member, of, args } => {
                Ok(self.size(e.node, *member, *of, args.as_deref(), s)?.0)
            }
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
                name,
            } => self.logic_if(e, cond, *name, then, els.as_deref(), goal, s),
            K::Block(b) => match &b.tail {
                Some(tail) => self.logic_stmts(&b.stmts, tail, goal.as_ref(), s),
                None => self.logic_block(b, s),
            },
            // a closure that proves the `forall` or implication due here
            // (`logic.prop.forall`)
            K::Lambda { params, body } if matches!(self.d.ty(e.ty), t::Ty::Proof(_)) => {
                let Some(goal) = goal else {
                    return unsupported(
                        e.node,
                        "a proof by closure whose proposition is not known here",
                    );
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
            K::PropApp {
                prop,
                types,
                impls,
                args,
            } => self.prop_app(e.node, *prop, types, impls, args, s),
            K::Final(x) => self.final_value(e, *x, s),
            // a struct at a snapshot type (`Grant { slot: .., _seal: .. }`
            // where a `Snap<Grant<..>>` is due): the snapshot's record, its
            // fields the logical values given, in declaration order
            // (`types.logical.snapshot`)
            K::Repeat { value, len } => Ok(t_::array_repeated(
                self.elems(self.logical_type(value.node, value.ty)?),
                len_tm(len),
                self.term(value, s)?,
            )),
            K::Struct { fields, base: None } if let t::Ty::Snap(u) = self.d.ty(e.ty) => {
                let shape = self.snapshot_shape(e.node, *u)?;
                let Some(decl) = self.env.fields_of(&shape) else {
                    return unsupported(e.node, "this logical form");
                };
                let mut values = vec![];
                for (f, _) in &decl {
                    let Some((_, v)) = fields.iter().find(|(g, _)| g == f) else {
                        return unsupported(e.node, "a logical struct missing a field");
                    };
                    values.push(self.term(v, s)?);
                }
                Ok(c::TmTree::Record {
                    s: Arc::new(shape),
                    values,
                })
            }
            // a value of a type seen by its snapshot is that snapshot
            K::Struct { base: None, .. } | K::Variant { .. } if self.holds_snapshots(e.ty) => {
                self.snapshot(e, s)
            }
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
                    values.push(v);
                }
                let values = self.ctor_fields(e, ctor, &values, s)?;
                self.construct(e, ctor, values)
            }
            K::Tuple(es) if es.is_empty() => Ok(t_::c("PUnit.unit", &[1])),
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
            // a variant whose type is a snapshot (`g.slot === Slot::Uninit`):
            // that variant of the shape, its payload's terms, which are
            // snapshots (`types.logical.snapshot`)
            K::Variant { variant, fields } if matches!(self.d.ty(e.ty), t::Ty::Snap(_)) => {
                let t::Ty::Snap(of) = self.d.ty(e.ty) else {
                    unreachable!()
                };
                let shape = self.snapshot_shape(e.node, *of)?;
                let values = fields
                    .iter()
                    .map(|v| self.term(v, s))
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TmTree::Variant {
                    s: Arc::new(shape),
                    v: variant.clone(),
                    values,
                })
            }
            K::Variant { variant, fields } => {
                let fields: Vec<&t::Expr> = fields.iter().collect();
                let values = self.ctor_fields(e, variant, &fields, s)?;
                self.construct(e, variant, values)
            }
            K::Match { scrutinee, arms } => self.logic_match(e, scrutinee, arms, goal, s),
            K::Matches {
                scrutinee,
                pat,
                guard,
            } => self.matches_prop(e, scrutinee, pat, guard.as_deref(), s),
            // a field of a snapshot is that field's snapshot: the shape's
            // field (`types.logical.snapshot`)
            K::Field { base, field } if matches!(self.d.ty(base.ty), t::Ty::Snap(_)) => {
                self.shape_field(base, field, s)
            }
            K::Field { base, field } if t::is_evidence(&self.d.tys, base.ty) => {
                let t::Ty::Tuple(parts) = self.d.ty(base.ty) else {
                    return unsupported(e.node, "a field of a single proof");
                };
                let Ok(index) = field.parse::<usize>() else {
                    return unsupported(e.node, "a named field of a proof tuple");
                };
                if parts.get(index) != Some(&e.ty) {
                    return unsupported(e.node, "a mismatched proof tuple projection");
                }
                let mut value = self.term(base, s)?;
                let props = self.evidence_parts(e.node, parts, s)?;
                for (i, left) in props.iter().enumerate().take(props.len() - 1) {
                    let project = if index == i { "And.left" } else { "And.right" };
                    value = t_::apps(
                        t_::c(project, &[]),
                        [left.clone(), conjunction(&props[i + 1..]), value],
                    );
                    if index == i {
                        break;
                    }
                }
                Ok(value)
            }
            // a component of a tuple in logic: that field of its model,
            // the positional record of its components' models
            // (`Kernel::model_of_ty`)
            K::Field { base, field } if matches!(self.d.ty(base.ty), t::Ty::Tuple(ts) if !ts.is_empty()) => {
                self.shape_field(base, field, s)
            }
            // a field of a value seen by its snapshot: that field's snapshot,
            // read as its model
            K::Field { base, field }
                if self.holds_snapshots(base.ty) && self.rooted_in_binder(base, s) =>
            {
                let at = self.shape_field(base, field, s)?;
                match self.logical_value(e.ty) || t::is_evidence(&self.d.tys, e.ty) {
                    true => Ok(at),
                    false => self.model_of(e.node, e.ty, at),
                }
            }
            // A logical field of a run-time place is read from the place's
            // snapshot, which holds it as it is. The model of the whole
            // struct holds it too, but names every field to build.
            K::Field { base, .. }
                if self.env.logical(self.d, e.ty)
                    && !self.env.logical(self.d, base.ty)
                    && let Some(t) = entry_field(e, s).or_else(|| self.held_field(e, s)) =>
            {
                Ok(t)
            }
            // Once the parameter is written or lent, or for another local,
            // the field of what the place holds now: a logical field is
            // its own snapshot (`types.logical.snapshot`).
            K::Field { base, .. }
                if self.env.logical(self.d, e.ty)
                    && !self.env.logical(self.d, base.ty)
                    && s.next_id.is_some()
                    && local_place(e)
                    && !self.rooted_in_binder(e, s)
                    && !logical_place(e, s) =>
            {
                self.snapshot(e, s)
            }
            // A field of a run-time place is read as the place it is: its own
            // model, which does not need the model of the value around it.
            // One of a logical type is its own snapshot and model, and a
            // proof is what the snapshot holds (`types.logical.snapshot`).
            K::Field { .. } if self.runtime_place(e, s) => {
                if self.logical_value(e.ty) || t::is_evidence(&self.d.tys, e.ty) {
                    self.snapshot(e, s)
                } else {
                    self.model(e, s)
                }
            }
            K::Field { base, field }
                if matches!(self.sort(base.node, base.ty), Ok(Sort::Other(_))) =>
            {
                self.project(e, base, field, s)
            }
            // A value of a type parameter is read as its model; a logic
            // fn's own parameter is its binder.
            K::Use { place, .. } if matches!(self.d.ty(e.ty), t::Ty::Param(_)) => {
                if self.logical_value(e.ty) {
                    self.model(place, s)
                } else if logical_place(place, s) {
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
            // A read of a proof field of a run-time place is the proof its
            // snapshot holds (`types.logical.snapshot`): logic moves nothing.
            K::Use { place, .. } if t::is_evidence(&self.d.tys, e.ty) => self.snapshot(place, s),
            K::ByProof(proof) => {
                let t::Ty::Proof(p) = self.d.ty(e.ty) else {
                    return unsupported(e.node, "an explicit proof without its proposition");
                };
                let expected = self.term(self.d.term(*p), s)?;
                s.goal = Some(expected.clone());
                let value = self.term(proof, s)?;
                s.stated_proof(proof, super::Written::Prove, &expected, &value);
                Ok(c::TmTree::LetE {
                    ty: Arc::new(expected),
                    value: Arc::new(value),
                    body: Arc::new(c::TmTree::Bound { i: 0 }),
                })
            }
            // A proof left to the search: `prove!(p)`, or `_` where a proof
            // of the expression's proposition is due (`elab.hole`).
            K::Prove(p) => {
                let goal = self.term(p, s)?;
                self.hole_from(e.node, goal, "", s, Some(p))
            }
            K::Component { depth, index } => Ok(c::TmTree::Var {
                x: component_name(*depth, *index),
            }),
            // A match refines its expected proposition at the chosen
            // constructor. The typed hole has no proposition of its own.
            K::Hole
                if matches!(self.d.ty(e.ty), t::Ty::Proof(p)
                if matches!(self.d.term(*p).kind, K::Hole))
                    && goal.is_some() =>
            {
                self.hole(e.node, goal.unwrap(), "", s)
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
                self.hole_at(id, e.node, s)
            }
            K::Names(names) => self.strategy_names(e, names, s),
            // An argument of a call whose signature is not lowered yet: a
            // later round has it.
            K::Hole
                if matches!(self.d.ty(e.ty), t::Ty::Proof(p)
                    if matches!(self.d.term(*p).kind, K::Hole)) =>
            {
                unsupported(e.node, "a proof of what is not known here")
            }
            K::Hole => {
                let goal = self.entry_type(e.node, e.ty, s)?;
                self.hole(e.node, goal, "", s)
            }
            K::ApplyProof { proof, args } => Ok(self.apply_proof(e, proof, args, s)?.0),
            K::SequenceWrite { .. } | K::IndexRange { proof: None, .. } => {
                let (elem, xs, _) = self.updated_list(e, s)?;
                let ty = self.elements(e.node, elem)?;
                self.element_models(e.node, elem, ty, xs)
            }
            // `p.len()`: the number of elements of an array or a slice, a
            // `Nat`, as Core states a slice's `len` (`core.check.len`)
            K::Len { base } => {
                // the typer reads the place as its model; its length is the
                // run-time value's
                let place = match &base.kind {
                    K::Model(inner) => &**inner,
                    _ => &**base,
                };
                // of an element, as `xs[i].len()`, the type is its snapshot's
                let element = self.element_snapshot(place, s)?;
                let mut ty = match (&element, &place.kind) {
                    (Some((ty, _)), _) => *ty,
                    (_, K::Final(x)) => self.final_snapshot(place, *x, s)?.0,
                    _ => place.ty,
                };
                // a handle is read as the value it leads to
                while let t::Ty::Static(target) = self.d.ty(ty) {
                    ty = *target;
                }
                match self.d.ty(ty) {
                    t::Ty::Array { len, .. } => Ok(len_tm(len)),
                    ty @ (t::Ty::Slice(_) | t::Ty::Str) => {
                        let at = match element {
                            Some((_, at)) => at,
                            None => self.snapshot(place, s)?,
                        };
                        let e_ty = if let t::Ty::Slice(elem) = ty {
                            self.elements(e.node, *elem)?
                        } else {
                            t_::Elems::ordinary(t_::int_ty(8, false))
                        };
                        Ok(t_::list_len(
                            e_ty.clone(),
                            if matches!(ty, t::Ty::Str) {
                                t_::text_list(self.env.pointer_width, at)
                            } else {
                                t_::slice_list(self.env.pointer_width, e_ty, at)
                            },
                        ))
                    }
                    _ => unsupported(e.node, "the length of a non-sequence in logic"),
                }
            }
            // A field of a logical local or binder read in logic is that
            // field: logic moves nothing.
            K::Use { place, .. } if self.rooted_in_binder(place, s) => self.term(place, s),
            // `&p` passed to a logic fn's `&T` parameter, which reads the
            // place (decision 4): its snapshot, or a binder's own value
            // (`types.logical.snapshot`)
            K::Borrow {
                mode: t::Mode::Shr,
                place,
            } if !matches!(self.d.ty(e.ty), t::Ty::Param(_)) => {
                if logical_place(place, s) || self.rooted_in_binder(place, s) {
                    self.term(place, s)
                } else {
                    self.snapshot(place, s)
                }
            }
            // a field of a run-time place, written as an index where a
            // sibling field's type names it (`types.param.index`): read
            // as a run-time local is, through its snapshot or model
            K::Field { .. } => match entry_field(e, s) {
                // as the checker types the place: the parameter's own
                // variable, projected (`core.check.place`)
                Some(t) if self.logical_value(e.ty) => Ok(t),
                Some(t) => self.model_of(e.node, e.ty, t),
                // a proof field: the proof the place's snapshot holds
                None if self.logical_value(e.ty) || t::is_evidence(&self.d.tys, e.ty) => {
                    self.snapshot(e, s)
                }
                // a field of a logical value (a `bind` binder's) is that
                // value's field; its model is no snapshot to take
                None if logical_place(e, s) => match &e.kind {
                    K::Field { base, field } => Ok(c::TmTree::Field {
                        t: Arc::new(self.term(base, s)?),
                        f: field.clone(),
                    }),
                    _ => unreachable!("the arm matched a field"),
                },
                None => self.model(e, s),
            },
            K::FreshField { .. } => unsupported(
                e.node,
                "a proof read straight off a value, except in a `let` or as the result; bind it with a `let` first",
            ),
            _ => unsupported(e.node, "this logical form"),
        }
    }

    /// `h(a..)`: the proof `h` of a universal statement applied to terms
    /// (`logic.forall`), with its proposition, `h`'s at the arguments. A
    /// `Nat` argument where the statement quantifies over `Int` is that
    /// `Int`.
    ///
    /// There is no proposition where only the fill pass knows what `h`
    /// proves ([`Self::open_proof`]): `_` is then a hole with no goal
    /// written, which the pass reads from the type of the proof it is an
    /// argument of ([`super::holes::premise`]).
    fn apply_proof(
        &self,
        e: &t::Expr,
        proof: &t::Expr,
        args: &[t::Expr],
        s: &mut Scope,
    ) -> R<(c::TmTree, Option<c::TmTree>)> {
        let mut value = self.term(proof, s)?;
        if self.open_proof(proof, s) {
            for a in args {
                let t = match a.kind {
                    t::ExprKind::Hole => {
                        let id = self.fresh_hole(a.node, "", s)?;
                        self.hole_at(id, a.node, s)?
                    }
                    _ => self.term(a, s)?,
                };
                value = t_::app(value, t);
            }
            return Ok((value, None));
        }
        let mut ty = self.proof_type(proof, &value, s)?;
        for a in args {
            let c::TmTree::Pi { domain, body } = ty else {
                return unsupported(e.node, "a proof applied to more arguments than it takes");
            };
            // `_` for a premise: a hole for the premise at the arguments
            // before it, which the statement's own domain states
            // (`logic.prop.forall`, `logic.hole`). A premise that reads a
            // place is read from the proof by the fill pass: the proof is
            // about the value the place had when it was made
            // (`logic.version`), and the statement read here about its
            // value now.
            let mut t = match &a.kind {
                t::ExprKind::Hole if s.holes.is_none() && super::reads_now(&domain) => {
                    let id = self.fresh_hole(a.node, "", s)?;
                    self.hole_at(id, a.node, s)?
                }
                t::ExprKind::Hole => self.hole(a.node, (*domain).clone(), "", s)?,
                _ => {
                    // a proof written as a function proves the premise
                    if matches!(self.d.ty(a.ty), t::Ty::Proof(_)) {
                        s.goal = Some(super::trees::beta_head((*domain).clone()));
                    }
                    self.term(a, s)?
                }
            };
            if *domain == t_::c("Int", &[]) && self.sort(a.node, a.ty)? == Sort::Nat {
                t = t_::int_of_nat(t);
            }
            ty = super::holes::instantiate(&body, &t);
            value = t_::app(value, t);
        }
        Ok((value, Some(ty)))
    }

    /// `e`, in a run-time body, names a proof whose proposition only the
    /// fill pass knows: one a run-time call returned (`let () # (h) =
    /// f(..)`), whose type Core reads from `f`'s contract where the call
    /// stands (`core.check.call`), such a proof applied, or another name
    /// of either.
    fn open_proof(&self, e: &t::Expr, s: &Scope) -> bool {
        match &e.kind {
            t::ExprKind::ApplyProof { proof, .. } => self.open_proof(proof, s),
            t::ExprKind::Local(_) | t::ExprKind::Use { .. } => {
                s.next_id.is_some()
                    && s.holes.is_none()
                    && self.inferred_type(e, s).is_none()
                    && matches!(self.d.ty(e.ty), t::Ty::Proof(p)
                    if matches!(self.d.term(*p).kind, t::ExprKind::Hole)
                        && s.stated.iter().find(|(q, _)| q == p).is_none_or(
                            |(_, prop)| matches!(prop, c::TmTree::Hole { .. }),
                        ))
            }
            _ => false,
        }
    }

    /// The proposition of the proof `e`, whose term is `value`: its type's
    /// when the typer states it, else read from the lemma or proof it
    /// applies.
    /// The type of a read of a proof closure's parameter that nothing
    /// types: its binder's, where the term stands.
    fn inferred_type(&self, e: &t::Expr, s: &Scope) -> Option<c::TmTree> {
        let l = match &e.kind {
            t::ExprKind::Local(l) => *l,
            t::ExprKind::Use { place, .. } => match place.kind {
                t::ExprKind::Local(l) => l,
                _ => return None,
            },
            _ => return None,
        };
        s.known_type(l)
    }

    /// The proposition `p` of a proof's type: the one its name was bound
    /// with where it was written, else `p` read where it stands.
    pub(super) fn stated_or_term(&self, p: t::TermId, s: &mut Scope) -> R<c::TmTree> {
        match s.stated.iter().find(|(q, _)| *q == p) {
            Some((_, prop)) => Ok(super::holes::shift(prop, s.binders.len() as u32)),
            None => self.term(self.d.term(p), s),
        }
    }

    pub(super) fn proof_type(&self, e: &t::Expr, value: &c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        let t::Ty::Proof(p) = self.d.ty(e.ty) else {
            return unsupported(e.node, "a proof of this type");
        };
        let at_impl = matches!(&e.kind, t::ExprKind::Call { callee, .. }
            if self.member_at_impl(self.d.path_of(callee.item), value));
        if !at_impl && !matches!(self.d.term(*p).kind, t::ExprKind::Hole) {
            return self.stated_or_term(*p, s);
        }
        // project_evidence annotates the read at this receiver. A let
        // binding of that read inherits the same proposition.
        if let t::ExprKind::Field { base, .. } = &e.kind
            && self.env.logical(self.d, base.ty)
            && let c::TmTree::LetE { ty, .. } = value
        {
            return Ok(ty.as_ref().clone());
        }
        // a proof field of a snapshot: the proposition its shape states,
        // at the snapshot's fields before it (`types.logical.snapshot`)
        if let t::ExprKind::Field { base, field } = &e.kind
            && let t::Ty::Snap(u) = self.d.ty(base.ty)
            && let c::TmTree::Field { t: at, .. } = value
            && let Some(fields) = self.env.fields_of(&self.snapshot_shape(e.node, *u)?)
            && let Some(j) = fields.iter().position(|(f, _)| f == field)
            && let c::ShapeTree::Proof { prop } = &fields[j].1
        {
            let j = j as u32;
            let before: Vec<String> = fields[..j as usize]
                .iter()
                .map(|(f, _)| f.clone())
                .collect();
            return Ok(super::holes::map_free(prop, 0, &|k, d| {
                if k < j {
                    c::TmTree::Field {
                        t: Arc::new(super::holes::shift(at, d)),
                        f: before[(j - 1 - k) as usize].clone(),
                    }
                } else {
                    c::TmTree::Bound { i: k - j + d }
                }
            }));
        }
        if let t::ExprKind::Size { member, of, args } = &e.kind {
            let (_, says) = self.size(e.node, *member, *of, args.as_deref(), s)?;
            return says.map_or_else(|| unsupported(e.node, "a proof of this form"), Ok);
        }
        if let Some(prop) = self.inferred_type(e, s) {
            return Ok(prop);
        }
        match &e.kind {
            // The recursion on a proof has no hypothesis to read the call
            // back from.
            t::ExprKind::Call {
                callee,
                args,
                needs,
            } if s.recursion().is_some()
                && s.this
                    .as_ref()
                    .is_some_and(|this| this.path == self.d.path_of(callee.item)) =>
            {
                let vals = self.recursion_values(e, args, needs, s)?;
                let this = s.this.as_ref().expect("in a logic fn");
                Ok(rebase(&this.ret, this.locals.len(), &vals))
            }
            t::ExprKind::Call { callee, .. } => {
                let path = self.d.path_of(callee.item);
                match &s.this {
                    Some(this) if this.path == path => this.result_of(value, s),
                    // a call of the recursion for that fn: its arguments, then
                    // the proof that the measure is smaller
                    Some(this) if this.cycle.iter().any(|f| f == path) => match value {
                        c::TmTree::App { f: call, .. } => self.call_result(path, call),
                        _ => None,
                    },
                    _ => self.call_result_at(path, value, s.width_predecessor.is_some()),
                }
                .map_or_else(
                    || unsupported(e.node, "a lemma whose result is not known"),
                    Ok,
                )
            }
            t::ExprKind::ApplyProof { proof, args } => {
                self.apply_proof(e, proof, args, s)?.1.map_or_else(
                    || unsupported(e.node, "a proof of a fact a call returned here"),
                    Ok,
                )
            }
            t::ExprKind::If {
                then,
                els: Some(els),
                ..
            } => self.if_proposition(e, then, els, s),
            _ => {
                let r#type = self.entry_type(e.node, e.ty, s)?;
                Ok(r#type)
            }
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

    pub(super) fn call_result(&self, path: &str, value: &c::TmTree) -> Option<c::TmTree> {
        self.call_result_at(path, value, false)
    }

    fn call_result_at(&self, path: &str, value: &c::TmTree, symbolic: bool) -> Option<c::TmTree> {
        let mut spine = vec![];
        let mut head = value;
        while let c::TmTree::App { f, a } = head {
            spine.push(&**a);
            head = f;
        }
        spine.reverse();
        let path = match head {
            c::TmTree::Const { name, .. } if self.env.logic_types.contains_key(name) => name,
            _ => path,
        };
        let (ty, args) = match (head, self.member_at_bound(path, value)) {
            // a definition opened where it is called says its type itself
            // (`specialized_lambda`)
            (c::TmTree::LetE { ty, body, .. }, _) if **body == (c::TmTree::Bound { i: 0 }) => {
                ((**ty).clone(), spine)
            }
            (_, Some(at_bound)) => at_bound,
            (c::TmTree::Const { levels, .. }, _) if !self.env.function_slots(path).is_empty() => (
                Self::signature_at(self.env.logic_types.get(path)?.at(symbolic), levels),
                spine,
            ),
            _ => (self.env.logic_types.get(path)?.at(symbolic).clone(), spine),
        };
        let mut ty = Telescope::new(Some(&ty));
        for i in 0..args.len() {
            ty.pass(&args[..i]);
        }
        ty.result(&args)
    }

    /// A trait member called through a bound projects its field from the
    /// bound's interface witness: `Tr.interface.rec params motive arm w
    /// args..`. The field's type is the motive at the witness, applied to
    /// the call's arguments (`core.check.trait`). Returns that type and the
    /// arguments.
    fn member_at_bound<'v>(
        &self,
        path: &str,
        value: &'v c::TmTree,
    ) -> Option<(c::TmTree, Vec<&'v c::TmTree>)> {
        let (owner, _) = path.rsplit_once("::")?;
        let interface = self.env.interfaces.get(owner)?;
        let (head, _, args) = super::trees::spine(value)?;
        if head.strip_suffix(".rec") != Some(interface.name.as_str()) {
            return None;
        }
        let n = interface.params.len();
        let (Some(c::TmTree::Lam { body, .. }), Some(witness)) = (args.get(n), args.get(n + 2))
        else {
            return None;
        };
        let ty = super::holes::instantiate(body, witness);
        Some((ty, args[n + 3..].to_vec()))
    }

    /// A proof of `goal` for the search to find where it stands, in a
    /// logic fn's body (`elab.hole`); `callee` names the fn whose `needs`
    /// it is, if any.
    pub(super) fn hole(
        &self,
        node: t::NodeId,
        goal: c::TmTree,
        callee: &str,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        self.hole_from(node, goal, callee, s, None)
    }

    fn hole_from(
        &self,
        node: t::NodeId,
        goal: c::TmTree,
        callee: &str,
        s: &mut Scope,
        source: Option<&t::Expr>,
    ) -> R<c::TmTree> {
        if self.d.strategy(node).is_none()
            && let Some(proof) = s.openings.iter().find_map(|o| o.equation(&goal))
        {
            return Ok(proof);
        }
        // A declaration has no body in which to leave a hole for
        // search. Reuse an earlier proof of this exact proposition.
        // Its free field names are bound by the snapshot constructor.
        if self.d.strategy(node).is_none()
            && let Some((name, _)) = s.field_proofs.iter().find(|(_, fact)| fact == &goal)
        {
            return Ok(t_::var(name));
        }
        s.asked += 1;
        // In a run-time body, a proof is a hole the checker's fill pass gives
        // the search, with the term it stands in; one under a binder of the
        // logic is solved with the binders around it as locals (`elab.hole`).
        // What a call needs is found once for each place.
        if s.holes.is_none()
            && !callee.is_empty()
            && s.binders.is_empty()
            && let Some(needs) = &s.prerequisites
        {
            let mut asked = needs.iter();
            let slot = match asked.find(|(.., prior)| super::opening::same_site(prior, &goal)) {
                Some((slot, ..)) => *slot,
                None => {
                    let id = self.fresh_hole(node, callee, s)?;
                    s.prerequisites
                        .get_or_insert_default()
                        .push((id, node, goal));
                    id
                }
            };
            return Ok(c::TmTree::Var { x: need(slot) });
        }
        let id = self.fresh_hole(node, callee, s)?;
        let hole = self.strategy_hole(id, node, s, Some(&goal), source)?;
        Ok(super::holes::written(goal, hole))
    }

    /// The id of a new hole at `node`; `callee` as [`Self::hole`] takes it.
    pub(super) fn fresh_hole(&self, node: t::NodeId, callee: &str, s: &mut Scope) -> R<u32> {
        let Some(holes) = &mut s.holes else {
            let Some(id) = s.next_id else {
                return unsupported(node, "a proof left to find here");
            };
            s.next_id = Some(id + 1);
            return Ok(id);
        };
        if holes.len() >= super::holes::LIMIT as usize {
            return unsupported(node, "too many proof slots in one declaration");
        }
        let id = holes.len() as u32;
        holes.push(super::holes::Hole {
            id,
            node,
            callee: callee.to_string(),
            below: None,
        });
        Ok(id)
    }

    /// The proof `p` written for `goal`, which a proof left to find is of.
    fn given_proof(&self, p: &t::Expr, goal: c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        match p.kind {
            t::ExprKind::Hole => self.hole(p.node, goal, "", s),
            _ => self.term(p, s),
        }
    }

    /// The hole `id`, left at `node`, with what the strategy written there
    /// reads (`logic.prove.strategy`).
    pub(super) fn hole_at(&self, id: u32, node: t::NodeId, s: &mut Scope) -> R<c::TmTree> {
        self.strategy_hole(id, node, s, None, None)
    }

    pub(super) fn strategy_hole(
        &self,
        id: u32,
        node: t::NodeId,
        s: &mut Scope,
        written: Option<&c::TmTree>,
        source: Option<&t::Expr>,
    ) -> R<c::TmTree> {
        use super::strategy::{COMPUTE, LINEAR, crate_of, request};
        // Keep the source spelling of the explicit universal prefix.
        // The underlying Pi terms deliberately carry no binder names.
        let quantified = || {
            let mut names = vec![];
            let mut expr = source;
            while let Some(t::ExprKind::Quant {
                quantifier: t::Quantifier::Forall,
                binders,
                body,
            }) = expr.map(|e| &e.kind)
            {
                for id in binders {
                    let Ok(local) = self.d_fn_local(body.node, *id) else {
                        return names;
                    };
                    if local.name.contains(['$', '%']) || local.name == "_" {
                        return names;
                    }
                    names.push(local.name);
                }
                expr = Some(body);
            }
            names
        };
        let within = crate_of(self.d.path_of(self.d.path));
        let strategy = match self.d.strategy(node) {
            None => {
                // Bare arguments of a constructor or a lemma can take
                // longer than a written strategy. Keep their own sites,
                // even when one request solves several holes together.
                if s.next_id.is_some() {
                    s.strategies.push((id, node));
                }
                return Ok(c::TmTree::Hole { id });
            }
            Some(t::Strategy::ReaderField) => t_::c(super::strategy::READER_FIELD, &[]),
            Some(t::Strategy::Compute) => t_::c(COMPUTE, &[]),
            Some(t::Strategy::Linear) => t_::c(LINEAR, &[]),
            Some(t::Strategy::Run(e)) => {
                // its body is no part of what is proved here
                let goal = s.goal.take();
                let outer = std::mem::take(&mut s.given);
                let strategy = self.term(e, s);
                let given = std::mem::replace(&mut s.given, outer);
                s.goal = goal;
                s.strategies.push((id, node));
                return Ok(request(
                    id,
                    strategy?,
                    within,
                    self.named_binders(s, written),
                    quantified(),
                    given,
                ));
            }
        };
        s.strategies.push((id, node));
        Ok(request(
            id,
            strategy,
            within,
            self.named_binders(s, written),
            quantified(),
            vec![],
        ))
    }

    /// The binders in scope and what the program calls them.
    fn named_binders(&self, s: &Scope, written: Option<&c::TmTree>) -> Vec<(String, c::TmTree)> {
        let binders = s.binders.iter().rev().enumerate();
        let mut names: Vec<_> = binders
            .filter_map(|(i, x)| {
                let name = s.names.get((*x)?.0 as usize)?;
                Some((name.clone(), c::TmTree::Bound { i: i as u32 }))
            })
            .collect();
        // The checker replaces each read by the place's value at this point.
        // Keep that exact association for diagnostics. Only include reads
        // already in the goal, never an unrelated or moved local.
        if let Some(goal) = written {
            let mut reads = Vec::new();
            super::collect_now(goal, &mut reads);
            // Deduplicate by source name, preferring the in-scope binder.
            // Looking through the growing output for every read is quadratic.
            if !reads.is_empty() {
                let mut seen: std::collections::HashSet<&str> =
                    names.iter().map(|(name, _)| name.as_str()).collect();
                let mut extra = Vec::new();
                for (id, x) in &reads {
                    if !x.contains(['$', '%']) && seen.insert(x) {
                        extra.push((
                            x.clone(),
                            c::TmTree::Now {
                                id: *id,
                                x: x.clone(),
                            },
                        ));
                    }
                }
                names.extend(extra);
            }
        }
        names
    }

    /// `names!(f, ..)` (`logic.strategy.names`): the numbers of what the
    /// strategy around it is given, a definition with how the kernel opens a
    /// call of it.
    fn strategy_names(
        &self,
        e: &t::Expr,
        names: &[t::StrategyName],
        s: &mut Scope,
    ) -> R<c::TmTree> {
        use super::strategy::{Opens, name};
        let (_, _, args) = self.adt_at(e.node, e.ty)?;
        let [c::TmTree::Const { name: of, .. }] = args.as_slice() else {
            return unsupported(e.node, "a list of names of this type");
        };
        let of = t_::c(&format!("{of}.mk"), &[]);
        let mut list = self.construct(e, "Nil", vec![])?;
        let first = s.given.len();
        for f in names {
            let path = self.d.path_of(f.path);
            self.only_called(e.node, path, s)?;
            if f.lemma {
                // A named lemma enters the strategy without type arguments.
                // Its ordinary instance has one level for each marked binder.
                let levels = vec![1; self.env.function_slots(path).len()];
                s.given.push(t_::c(path, &levels));
                continue;
            }
            let Some(def) = self.definition(path) else {
                return unsupported(e.node, "a logic fn here whose definition does not lower");
            };
            // as for `unfold!`: a fn with a measure has its equation once
            // its proofs are found
            let equation = if def.fuel.is_some() {
                Some(super::fuel::unfold_name(path))
            } else if def.elided {
                return unsupported(e.node, "a logic fn here without a body");
            } else if !def.holes.is_empty() {
                return unsupported(e.node, "a logic fn here whose body has proofs to find");
            } else {
                def.opaque
                    .then(|| proverb_core::proof_kernel::unfold::equation_name(path))
            };
            let opens = |equation, decider| Opens {
                equation,
                arity: def.parameters.len(),
                recursive: def.recursive,
                decider,
            };
            // a decider written from the body opens as the fn does
            let decider = self.env.decidable.contains(path).then(|| {
                let d = super::deciding::decider_name(path);
                let equation = equation.is_some().then(|| match def.fuel {
                    Some(_) => super::fuel::unfold_name(&d),
                    None => proverb_core::proof_kernel::unfold::equation_name(&d),
                });
                (d, Box::new(opens(equation, None)))
            });
            s.given.push(name(path, Some(opens(equation, decider))));
        }
        for i in (first..s.given.len()).rev() {
            let name = t_::app(of.clone(), t_::nat(i as u128));
            list = self.construct(e, "Cons", vec![name, list])?;
        }
        Ok(list)
    }

    fn lit(&self, e: &t::Expr, l: &t::Lit) -> R<c::TmTree> {
        self.lit_at(e.node, e.ty, l)
    }

    pub(super) fn lit_at(&self, node: t::NodeId, ty: t::TyId, l: &t::Lit) -> R<c::TmTree> {
        if let t::Lit::Offset { record, field } = l {
            let offset = self.with_layout_type(node, *record, |t, open| {
                c::layout::offset_of(&mut self.env.layout_declarations(open), t, field)
            })?;
            if let Some(n) = offset.bytes {
                return self.lit_at(node, ty, &t::Lit::Int(n.to_string()));
            }
            let w = self.env.pointer_width;
            if matches!(self.d.ty(ty), t::Ty::Snap(_)) {
                return Ok(c::layout::snapshot(w, offset.layout, true));
            }
            return Ok(t_::apps(
                t_::c("Layout.size", &[]),
                [t_::nat(c::layout::max_size(w)), offset.layout],
            ));
        }
        // a numeral of a bounded integer type: the value with the proof
        // that it is in range, by evaluating the numeral comparison
        // (`types.logical.snapshot.int`); the type checker checked the range
        if let (t::Lit::Int(digits), t::Ty::Snap(u)) = (l, self.d.ty(ty))
            && let t::Ty::Int(i) = self.d.ty(*u)
        {
            return self.int_snapshot(node, *i, digits);
        }
        let e = &t::Expr {
            node,
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Lit(l.clone()),
        };
        Ok(match (l, self.model_sort(e.node, e.ty)?) {
            (t::Lit::Char(n), Sort::Nat) => t_::nat(u128::from(*n)),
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

    /// A logical field of a run-time place, as the place's snapshot holds
    /// it, none for a path into a value that is a model already or that is
    /// no place. A run-time field is logical there too when the path starts
    /// at a model (`final!(x)`), but the snapshot holds its content.
    fn held_field(&self, e: &t::Expr, s: &mut Scope) -> Option<c::TmTree> {
        let t::ExprKind::Field { base, field } = &e.kind else {
            return None;
        };
        let t::Ty::Adt { path, .. } = self.d.ty(base.ty) else {
            return None;
        };
        let declared = &self.env.structs.get(self.d.path_of(*path))?.fields;
        let logical = declared.iter().any(|(f, logical)| f == field && *logical);
        if !logical || self.rooted_in_binder(e, s) || logical_place(e, s) {
            return None;
        }
        self.snapshot(e, s).ok()
    }

    /// The model of a run-time place.
    pub(super) fn model(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        // a binder of the logic (a `matches!` pattern's) is a model already
        let mut place = e;
        while let t::ExprKind::Use { place: p, .. } = &place.kind {
            place = p;
        }
        if let t::ExprKind::ConstParam(_) = &place.kind {
            return self.term(place, s);
        }
        // a constant's number or truth value is the literal it stands for
        // (`const.use`)
        if let t::ExprKind::Lit(l @ (t::Lit::Int(_) | t::Lit::Bool(_) | t::Lit::Char(_))) =
            &place.kind
        {
            return self.lit(place, l);
        }
        if let t::ExprKind::Local(x) = &place.kind
            && !s.is_component(*x)
            && let Some(v) = s.local_at(*x)
        {
            return Ok(v);
        }
        // a logical local (a generic, a logical parameter of a run-time
        // fn, a contract name) is a logical value, its own model
        // (`types.logical`): no snapshot to take the model of
        if logical_place(place, s) {
            return self.term(place, s);
        }
        // A logical field of a runtime record already holds the model.
        if matches!(self.d.ty(e.ty), t::Ty::Param(_))
            && self.logical_value(e.ty)
            && let Some(value) = self.held_field(place, s)
        {
            return Ok(value);
        }
        // a field of a model is the model's field: a logic fn's parameter
        // of a run-time struct type is that struct's model
        // A snapshot's field is a snapshot (`types.logical.snapshot`), not
        // a field of a model: the general path below takes its model.
        if let t::ExprKind::Field { base, field } = &place.kind
            && !matches!(self.d.ty(base.ty), t::Ty::Snap(_))
            && self.rooted_in_binder(base, s)
        {
            if self.holds_snapshots(base.ty) {
                return self.term(place, s);
            }
            // a tuple's model is the positional record of its components'
            // models (`Kernel::model_of_ty`)
            if matches!(self.d.ty(base.ty), t::Ty::Tuple(ts) if !ts.is_empty()) {
                let value = self.model(base, s)?;
                let ty = || self.model_type(base.node, base.ty);
                return Self::field_of_shape(value, field, ty);
            }
            let (path, adt, args) = self.adt_at(base.node, base.ty)?;
            let [(_, fields)] = &adt.ctors[..] else {
                return unsupported(e.node, "a field of a logical enum");
            };
            let Some(at) = fields.iter().position(|(f, _)| f == field) else {
                return unsupported(e.node, "this field in logic");
            };
            let b = self.model(base, s)?;
            return Ok(project_field(
                self.env,
                (path, &adt.params),
                fields,
                &[],
                &args,
                at,
                b,
            ));
        }
        // an element of a model is its list's (`logic.index.list`)
        if let t::ExprKind::Index {
            base,
            index,
            proof: None,
            ..
        } = &place.kind
            && self.rooted_in_binder(base, s)
        {
            return self.model_element(place, base, index, s);
        }
        let at = self.snapshot(e, s)?;
        self.model_of(e.node, e.ty, at)
    }

    /// `std`'s `get` of the list that `base`, an array or slice bound in
    /// logic, is there (`logic.index.list`).
    fn model_element(
        &self,
        e: &t::Expr,
        base: &t::Expr,
        index: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(path) = self.env.list_get.as_deref() else {
            return unsupported(e.node, "an index in logical code without std's `List`");
        };
        let args = vec![
            self.model_type(e.node, e.ty)?,
            self.model(base, s)?,
            self.term(index, s)?,
        ];
        let ty = self.env.logic_types.get(path).map(|ty| {
            Self::signature_at(
                ty.at(s.width_predecessor.is_some()),
                &[self.scoped_level(&args[0])],
            )
        });
        let get = self.logical_constant(path, &args);
        let proofs = self.needs_at(e, path, ty.as_ref(), &args, &[t::Entry::Hole], s)?;
        Ok(t_::apps(get, args.into_iter().chain(proofs)))
    }

    /// The snapshot type of a run-time type (`types.logical.snapshot`), as
    /// Core images it (`Kernel::image`): a bounded integer, `Bool`, the
    /// unit, a type parameter's snapshot type, which Core names by the
    /// parameter itself.
    pub(super) fn snapshot_type(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.d.ty(ty) {
            // a logical type is its own snapshot (`types.logical.snapshot`)
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop => self.logical_type(node, ty),
            t::Ty::Adt { .. } if self.env.logical(self.d, ty) => self.logical_type(node, ty),
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                Ok(t_::int_ty(width, signed))
            }
            t::Ty::Bool => Ok(t_::bool_ty()),
            t::Ty::Float { width } => Ok(t_::int_ty(*width, false)),
            // A character snapshot includes evidence of Unicode scalar validity.
            t::Ty::Char => Ok(t_::char_ty()),
            t::Ty::Tuple(ts) if ts.is_empty() => Ok(t_::unit_ty()),
            t::Ty::Param(a) => Ok(c::TmTree::Var { x: a.clone() }),
            // one type of pointers, whatever the target
            // (`core.check.snapshot.ptr`)
            t::Ty::Ptr(_) => Ok(t_::c("Ptr", &[])),
            // the address is no part of a handle's snapshot (`types.static`)
            t::Ty::Static(u) => self.snapshot_type(node, *u),
            // a snapshot is logical: its own snapshot (`types.logical.snapshot`)
            t::Ty::Snap(u) => self.snapshot_type(node, *u),
            // so is a model, whatever type it is the model of: a call may
            // find its type argument as the model `ModelOf<T>` of a value
            t::Ty::Assoc { r#trait, .. } if self.d.path_of(*r#trait) == super::MODEL => {
                self.model_type(node, ty)
            }
            // RFC 0031: the list of the elements' snapshots, with the proof
            // of an array's length or that a slice's fits `usize`
            // (`Kernel.shapeOfTy`)
            t::Ty::Array { elem, len } => {
                Ok(t_::array_ty(self.elements(node, *elem)?, len_tm(len)))
            }
            // `<a as I<..>>::N`: the snapshot variable Core gives the bound
            // `a: I` for it, at its indices, or the snapshot of the type the
            // bound fixes it to (`Kernel.shapeOfTy`); in logic a type
            // parameter stands for its model, as `ModelOf<a>` does
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                let tr = self.d.path_of(*r#trait);
                let Some(t::Ty::Param(a)) = args.first().map(|a| self.d.ty(*a)) else {
                    return unsupported(node, "the snapshot of this associated type");
                };
                if self.logic_generic(a) {
                    return self.logical_type(node, ty);
                }
                if let Some(u) = self.assoc_binding(a, tr, &args[1..], name) {
                    return self.snapshot_type(node, u);
                }
                let slot = k::slot_trait(tr, self.bound_index(node, a, tr, &args[1..])?);
                let family = t_::var(&k::assoc_name(a, &slot, name));
                Ok(t_::apps(family, self.index_tms(node, indices)?))
            }
            t::Ty::Str => Ok(t_::text_ty(self.env.pointer_width)),
            t::Ty::Slice(elem) => Ok(t_::slice_ty(
                self.env.pointer_width,
                self.elements(node, *elem)?,
            )),
            // a struct, enum or tuple: the shape of its parts' snapshots
            // (`Kernel.shapeOfTy`)
            t::Ty::Any { .. } => {
                let mut st = c::new_store();
                let u = self.ty(&mut st, node, ty)?;
                Ok(shape_type(self.core_shape(node, "", &u, &[], &[])?))
            }
            t::Ty::Adt { .. } | t::Ty::Tuple(_) => Ok(shape_type(self.snapshot_shape(node, ty)?)),
            _ => unsupported(node, "the snapshot type of this type"),
        }
    }

    /// The shape of the snapshot of a run-time type, as `Kernel.shapeOfTy`
    /// makes it: a struct, enum or union by its name, at the terms for its
    /// snapshot type's parameters; a tuple's components, each part's own
    /// shape; any other type a scalar of its snapshot type.
    pub(super) fn snapshot_shape(&self, node: t::NodeId, ty: t::TyId) -> R<c::ShapeTree> {
        match self.d.ty(ty) {
            // each component under the binders of those before it, which
            // an index inside it names as `$component0.j`, a tuple type
            // further out as `$component{d+1}.j` (`types.tuple.dependent`)
            t::Ty::Tuple(ts) if !ts.is_empty() => {
                let parts = ts
                    .iter()
                    .enumerate()
                    .map(|(k, u)| {
                        let shape = self.snapshot_shape(node, *u)?;
                        Ok(component_binders(shape, k))
                    })
                    .collect::<R<Vec<_>>>()?;
                Ok(t_::positional("()", parts))
            }
            // a logical type is its own snapshot (`types.logical.snapshot`),
            // as a run-time type's argument too (`Holding<HeapStake, ..>`)
            t::Ty::Adt { .. } if self.env.logical(self.d, ty) => Ok(c::ShapeTree::Scalar {
                r#type: Arc::new(self.snapshot_type(node, ty)?),
            }),
            t::Ty::Adt {
                path,
                args,
                indices,
            } => {
                // the index terms a logical field may mention; where one
                // does not lower, a field that mentions it is not shaped
                let indices = self.index_tms(node, indices).ok();
                let (shapes, models) = self.arguments(node, ty, args)?;
                self.named_shape_at(
                    node,
                    &self.path(*path),
                    &shapes,
                    &models,
                    indices.as_deref(),
                )
            }
            // a handle's is that of the value it leads to (`types.static`)
            t::Ty::Static(u) => self.snapshot_shape(node, *u),
            _ => Ok(c::ShapeTree::Scalar {
                r#type: Arc::new(self.snapshot_type(node, ty)?),
            }),
        }
    }

    /// The shapes of the arguments `args` of the struct or enum instance
    /// `ty`, and what its fields may name of each.
    fn arguments(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        args: &[t::TyId],
    ) -> R<(Vec<c::ShapeTree>, Vec<ArgTerms>)> {
        let shapes = args
            .iter()
            .map(|a| match self.d.ty(*a) {
                t::Ty::Const(n) => Ok(number_shape(len_tm(n))),
                _ => self.snapshot_shape(node, *a),
            })
            .collect::<R<Vec<_>>>()?;
        let t::Ty::Adt { path, .. } = self.d.ty(ty) else {
            return bug(node, "the arguments of a type that is not declared");
        };
        let path = self.d.path_of(*path);
        // each argument's model type, or its snapshot type where it has
        // none, for a field of a parameter's model type
        let models = args
            .iter()
            .zip(self.instance_dicts(node, ty))
            .enumerate()
            .map(|(i, (a, dicts))| {
                if let t::Ty::Const(n) = self.d.ty(*a) {
                    let [_, fits] = const_terms(self.env.pointer_width, &core_len(n));
                    return ArgTerms::Const { fits: Some(fits) };
                }
                let exact = self.env.of_type(path, i).named(|| {
                    (self.exact_types(node, *a)).map(|t| super::exact::known(node, t).ok())
                });
                ArgTerms::Type(Box::new(match self.type_arg_values(node, *a) {
                    Ok([_, model, reader, layout]) => TypeTerms {
                        model: Some(model),
                        reader: Some(reader),
                        layout: Some(layout),
                        exact,
                        dicts,
                    },
                    Err(_) => TypeTerms {
                        model: self.image(node, *a).ok(),
                        reader: None,
                        layout: self.layout(node, *a).ok(),
                        exact,
                        dicts,
                    },
                }))
            })
            .collect();
        Ok((shapes, models))
    }

    /// The types the declaration of the struct or enum `name` gives its
    /// fields, those of each variant of an enum.
    fn field_types(&self, name: &str) -> Vec<Vec<&c::Ty>> {
        let (structs, enums) = &self.env.adts;
        if let Some(d) = declared(structs, name) {
            return vec![d.fields.iter().map(|f| &f.1).collect()];
        }
        let d = declared(enums, name);
        let variants = d.into_iter().flat_map(|d| &d.variants);
        variants.map(|v| v.1.iter().collect()).collect()
    }

    /// What the parameters of the struct or enum `name` stand for at
    /// arguments of these shapes and terms.
    fn params_at(
        &self,
        name: &str,
        shapes: Vec<c::ShapeTree>,
        given: &[ArgTerms],
    ) -> Option<ParamsAt> {
        let (params, _) = self.env.core_params(name)?;
        let terms = self.parameter_terms(params, &shapes, given);
        let names = params.iter().map(|q| q.name.to_string());
        Some(ParamsAt {
            name: name.to_string(),
            shapes: names.zip(shapes).collect(),
            terms,
        })
    }

    /// How the model of a field of the type `u` is read, declared where the
    /// type parameters stand for `of`, where the field's shape does not say
    /// it: a type parameter's, a struct's own model and a tuple's, by a
    /// function of the field; any other type that holds such a value, by its
    /// fields.
    fn own_part(&self, node: t::NodeId, u: &c::Ty, of: &ParamsAt) -> Option<OwnPart> {
        let sub: Vec<_> = of.shapes.iter().map(|(x, s)| (x.as_str(), s)).collect();
        match u {
            c::Ty::Float { width } => Some(OwnPart::Reader(t_::lam(
                t_::int_ty(*width, false),
                t_::float_model(*width, t_::bound(0)),
            ))),
            c::Ty::Param { name } => {
                let reader = k::model_fn_name(name);
                let found = of.terms.iter().find(|(x, _)| *x == reader)?;
                Some(OwnPart::Reader(found.1.clone()))
            }
            c::Ty::Named { name, .. } if self.env.own_models.contains_key(name.as_str()) => {
                let f = self.own_reader(node, &of.name, u, &sub, &of.terms)?;
                Some(OwnPart::Reader(f))
            }
            c::Ty::Tuple { .. } if self.core_needs_conversion(u) => {
                let owner = &of.name;
                let model = self.core_model(node, owner, u, &sub, &of.terms);
                let model = model.ok()??;
                let read = self.core_model_of(node, owner, u, &model, &sub, &of.terms)?;
                let shape = self.core_shape(node, owner, u, &sub, &of.terms);
                Some(OwnPart::Reader(c::tree::lam(shape_type(shape.ok()?), read)))
            }
            c::Ty::Named { name, args, .. } if self.core_needs_conversion(u) => {
                let shapes = args
                    .iter()
                    .map(|a| self.core_shape(node, &of.name, a, &sub, &of.terms))
                    .collect::<R<Vec<_>>>()
                    .ok()?;
                let given =
                    self.field_arguments(node, &of.name, (name, args), &shapes, &sub, &of.terms);
                Some(OwnPart::Fields(self.params_at(name, shapes, &given)?))
            }
            _ => None,
        }
    }

    /// Whether a value of a field's Core type holds one of a struct with
    /// its own model (`Kernel::holds_own`).
    fn core_holds_own(&self, u: &c::Ty) -> bool {
        match u {
            c::Ty::Named { name, args, .. } => {
                self.env.declares_own(name) || args.iter().any(|a| self.core_holds_own(a))
            }
            c::Ty::Tuple { elems, .. } => elems.iter().any(|a| self.core_holds_own(a)),
            _ => false,
        }
    }

    /// Whether the kernel types the model of a whole value of type `ty`. It
    /// does not yet where a struct or an enum holds a tuple other than `()`,
    /// so nothing can be stated of such a value's model.
    pub(super) fn has_whole_model(&self, node: t::NodeId, ty: t::TyId) -> bool {
        // `read` has the types whose fields are being asked: a recursive one
        // asks again of itself
        fn holds_tuple(
            env: &super::Env,
            s: &c::ShapeTree,
            inside: bool,
            read: &mut Vec<c::ShapeTree>,
        ) -> bool {
            match s {
                c::ShapeTree::Scalar { .. } | c::ShapeTree::Proof { .. } => false,
                c::ShapeTree::Record { fields, .. } => {
                    inside || (fields.iter()).any(|(_, f)| holds_tuple(env, f, inside, read))
                }
                c::ShapeTree::Named { .. } => {
                    if read.contains(s) {
                        return false;
                    }
                    read.push(s.clone());
                    let fields = env.fields_of(s).into_iter();
                    let payloads = env.variants_of(s).into_iter().flatten().map(|(_, fs)| fs);
                    let found = (fields.chain(payloads).flatten())
                        .any(|(_, f)| holds_tuple(env, &f, true, read));
                    read.pop();
                    found
                }
            }
        }
        match self.d.ty(ty) {
            t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) => {
                self.has_whole_model(node, *u)
            }
            _ => self
                .snapshot_shape(node, ty)
                .is_ok_and(|s| !holds_tuple(self.env, &s, false, &mut vec![])),
        }
    }

    /// What the bounds of each type parameter of the struct or enum instance
    /// `ty` stand for: the dictionaries of what the type checker met them
    /// with (`TypedDecl.type_impls`), as a call's are (`Kernel.witnessOf`),
    /// with the model types of their associated types and the dictionaries of
    /// their supertraits ([`ArgTerms::Type`]). One with no term here is left
    /// out, and a field that uses it is refused.
    fn instance_dicts(&self, node: t::NodeId, ty: t::TyId) -> Vec<Vec<(String, c::TmTree)>> {
        let t::Ty::Adt { path, args, .. } = self.d.ty(ty) else {
            return vec![];
        };
        let mut met = (self.d.type_impls.iter())
            .find(|(t, _)| *t == ty)
            .map_or(&[][..], |(_, met)| met)
            .iter();
        let bounds = self.env.bound_traits.get(self.d.path_of(*path));
        args.iter()
            .enumerate()
            .map(|(i, a)| {
                let traits = bounds.and_then(|bs| bs.get(i)).into_iter().flatten();
                let mut out = vec![];
                for (tr, r) in traits.zip(&mut met) {
                    // all terms of its associated types, which the own model
                    // of a type in a field takes (`Self::bound_vars`)
                    for n in self.run_time_assocs(tr) {
                        if matches!(r, t::ImplRef::Bound(by, _) if self.d.path_of(by.r#trait) != tr)
                        {
                            continue;
                        }
                        if let Ok(terms) = self.assoc_terms_met(node, r, *a, None, n) {
                            let x = k::dict_name(&self.core_name(tr), n);
                            out.extend(type_vars(&x).into_iter().zip(terms));
                        }
                    }
                    let found = match r {
                        t::ImplRef::Impl {
                            path, args, impls, ..
                        } => {
                            let path = self.d.path_of(*path);
                            self.witness_selected(node, path, &[*a], args, impls, None)
                        }
                        t::ImplRef::Bound(by, ty) => (self.bound_witness(node, by, *ty, None))
                            .map(|(vals, w)| {
                                (vals[(1 + by.args.len()).min(vals.len())..].to_vec(), w)
                            })
                            .map(|(vals, w)| (w, vals)),
                        t::ImplRef::Builtin { .. } => continue,
                    };
                    let Ok((dict, assocs)) = found else { continue };
                    out.extend(self.env.bound_terms(tr, dict, assocs));
                    for s in self.env.supers_of(tr) {
                        if self.env.interfaces.contains_key(s)
                            && let Ok(w) = self.super_witness(node, r, *a, s)
                        {
                            out.push((self.core_name(s), w));
                        }
                    }
                }
                out
            })
            .collect()
    }

    /// What a declaration's type parameters `params` stand for in its
    /// fields' types at `args`: each one's snapshot type, its model type,
    /// model function and layout as far as `models` gives them, and the
    /// dictionaries of its bounds. A const parameter stands for its number,
    /// which `args` has in place of a snapshot type ([`number_shape`]).
    fn parameter_terms(
        &self,
        params: &[c::TyParam],
        args: &[c::ShapeTree],
        models: &[ArgTerms],
    ) -> Vec<(String, c::TmTree)> {
        let mut terms: Vec<(String, c::TmTree)> = params
            .iter()
            .zip(args)
            .map(|(q, a)| (q.name.to_string(), shape_type(a.clone())))
            .collect();
        for (q, arg) in params.iter().zip(models) {
            terms.extend(
                (arg.named(&q.name).into_iter()).filter_map(|(x, t)| Some((x, t?.clone()))),
            );
        }
        // Proof fields can depend on a bound's dictionary, e.g. the
        // allocator that issued a receipt. Match by nominal identity,
        // never by the layout or the model of the argument.
        for (i, (q, arg)) in params.iter().zip(args).enumerate() {
            let given = models.get(i).map_or(&[][..], ArgTerms::dicts);
            terms.extend((given.iter()).map(|(x, t)| (k::dict_name(&q.name, x), t.clone())));
            for bound in &q.bounds {
                let tr = &bound.r#trait;
                if !bound.args.is_empty()
                    || !bound.indices.is_empty()
                    || given.iter().any(|(x, _)| x == tr)
                {
                    continue;
                }
                match arg {
                    c::ShapeTree::Scalar { r#type } => {
                        let c::TmTree::Var { x } = r#type.as_ref() else {
                            continue;
                        };
                        let x = k::dict_name(x, tr);
                        terms.push((k::dict_name(&q.name, tr), t_::var(&x)));
                    }
                    c::ShapeTree::Named { name, .. } => {
                        let path = self.env.field_witnesses.get(&k::dict_name(name, tr));
                        let met = path.and_then(|path| self.env.witnesses.get(path));
                        let Some((w, assocs)) = met else {
                            continue;
                        };
                        let met = self.env.bound_terms(tr, w.clone(), assocs.clone());
                        terms.extend(met.map(|(x, t)| (k::dict_name(&q.name, &x), t)));
                    }
                    _ => {}
                }
            }
        }
        terms
    }

    /// The snapshot type of the struct, enum or union `name` at arguments of
    /// these shapes and terms: its own, at the terms for its parameters
    /// (`Program.snapTerms`). `indices` has a term for each logical parameter
    /// where they are known. A parameter without a term is refused.
    fn named_shape_at(
        &self,
        node: t::NodeId,
        name: &str,
        args: &[c::ShapeTree],
        models: &[ArgTerms],
        indices: Option<&[c::TmTree]>,
    ) -> R<c::ShapeTree> {
        let Some(snap) = self.env.snap_shapes.get(name) else {
            let what = match self.env.contains_itself(name) {
                true => "the snapshot type of a recursive type",
                false => "the snapshot type of this type",
            };
            return unsupported(node, what);
        };
        let (types, logical) = self.env.core_params(name).unwrap_or_default();
        let mut terms = self.parameter_terms(types, args, models);
        if let Some(is) = indices
            && is.len() == logical.len()
        {
            let names = logical.iter().map(|(x, _)| x.clone());
            terms.extend(names.zip(is.iter().cloned()));
        }
        let args = (snap.params.iter())
            .map(|x| match terms.iter().find(|(y, _)| y == x) {
                Some((_, t)) => Ok(t.clone()),
                None => unsupported(node, "the snapshot type of an indexed type"),
            })
            .collect::<R<Vec<_>>>()?;
        Ok(c::ShapeTree::Named {
            name: name.to_string(),
            args,
        })
    }

    /// The snapshot type of the struct, enum or union `name`, from the types
    /// its declaration gives its fields, over the logical variables of its
    /// parameters (`Program.snapTemplate`).
    pub(super) fn snapshot_template(
        &self,
        st: &proverb_store::terms::Store,
        name: &str,
    ) -> R<super::SnapShape> {
        let node = self.d.node;
        let (structs, enums) = &self.env.adts;
        let Some((types, logical)) = self.env.core_params(name) else {
            return unsupported(node, "the snapshot type of this type");
        };
        let scope = self.snapshot_scope(st, name, types, logical);
        let terms: Vec<(String, c::TmTree)> = (scope.iter())
            .map(|(x, _)| (x.clone(), t_::var(x)))
            .collect();
        let (is_struct, variants) = if let Some(d) = declared(structs, name) {
            let mut fields = vec![];
            for (j, (f, u)) in d.fields.iter().enumerate() {
                let shape = self.core_shape(node, name, u, &[], &terms)?;
                // a mention of a field before it is that field's bound
                // variable (`types.logical.snapshot`)
                let before: Vec<(String, u32)> = (d.fields[..j].iter().rev().enumerate())
                    .map(|(i, (g, _))| (g.clone(), i as u32))
                    .collect();
                let shape = match shape.bind_names(&before, 0) {
                    // a proof field's snapshot is the proof
                    // (`types.logical.snapshot`)
                    c::ShapeTree::Scalar { r#type } if d.proofs.contains(f) => {
                        c::ShapeTree::Proof { prop: r#type }
                    }
                    s => s,
                };
                fields.push((f.clone(), shape));
            }
            let name = "mk".to_string();
            let fields = c::ShapeTree::Record { name, fields };
            (true, vec![("mk".to_string(), fields)])
        } else {
            let d = declared(enums, name);
            let mut variants = vec![];
            for (v, us) in d.into_iter().flat_map(|d| &d.variants) {
                let parts = us
                    .iter()
                    .map(|u| self.core_shape(node, name, u, &[], &terms))
                    .collect::<R<Vec<_>>>()?;
                variants.push((v.clone(), t_::positional(v, parts)));
            }
            (false, variants)
        };
        let mut used = BTreeSet::new();
        for (_, s) in &variants {
            free_vars(s, &mut used);
        }
        // from the last: a parameter's type names those before it
        let mut params: Vec<String> = vec![];
        for (x, named) in scope.into_iter().rev() {
            if used.remove(&x) {
                used.extend(named);
                params.push(x);
            }
        }
        if !used.is_empty() {
            return unsupported(node, "the snapshot type of this type");
        }
        params.reverse();
        Ok(super::SnapShape {
            params,
            is_struct,
            variants,
        })
    }

    /// The logical variables of a declaration with the type parameters
    /// `types` and the logical parameters `logical`, each with those that its
    /// type names, in the order Core has them (`Kernel.scopeContext`).
    fn snapshot_scope(
        &self,
        st: &proverb_store::terms::Store,
        owner: &str,
        types: &[c::TyParam],
        logical: &[(String, c::LogicalTy)],
    ) -> Vec<(String, BTreeSet<String>)> {
        let named = |binders: Vec<(String, c::TmTree)>| {
            binders.into_iter().map(|(x, ty)| {
                let mut out = BTreeSet::new();
                free_vars(
                    &c::ShapeTree::Scalar {
                        r#type: Arc::new(ty),
                    },
                    &mut out,
                );
                (x, out)
            })
        };
        let w = self.env.pointer_width;
        let mut out = vec![];
        for q in types.iter().filter(|q| q.r#const) {
            out.extend(named(const_var_binders(w, &q.name).to_vec()));
        }
        let mut dicts = vec![];
        for q in types.iter().filter(|q| !q.r#const) {
            out.extend(named(type_var_binders(w, &q.name).to_vec()));
            for (slot, iface, bound) in self.env.slots(q) {
                // the type is the interface at the models of the receiver,
                // the bound's arguments and its associated types, and at the
                // supertraits' dictionaries (`TraitDecl.dictTy`)
                let mut uses = BTreeSet::from([k::model_name(&q.name)]);
                let mut fixed: Vec<&c::Ty> = bound.map_or(vec![], |b| b.args.iter().collect());
                for n in &iface.assocs {
                    let to = bound.and_then(|b| b.bindings.iter().find(|(m, _)| m == n));
                    if let Some((_, u)) = to {
                        fixed.push(u);
                        continue;
                    }
                    if n == super::RECEIVER_SNAPSHOT {
                        uses.insert(q.name.to_string());
                        continue;
                    }
                    let x = k::assoc_name(&q.name, &slot, n);
                    out.extend(named(type_var_binders(w, &x).to_vec()));
                    uses.insert(k::model_name(&x));
                }
                for u in fixed {
                    match u {
                        c::Ty::Param { name } => {
                            uses.insert(k::model_name(name));
                        }
                        // of a supertrait, for the same type
                        c::Ty::Assoc {
                            r#trait, name: n, ..
                        } => {
                            uses.insert(match n == super::RECEIVER_SNAPSHOT {
                                true => q.name.to_string(),
                                false => k::model_name(&k::assoc_name(&q.name, r#trait, n)),
                            });
                        }
                        c::Ty::Logical {
                            ty: c::LogicalTy::Ty { r#type },
                            ..
                        } => c::terms::variables(st, r#type.0, &mut uses),
                        u => {
                            if let Ok(ty) = self.core_seen_as(self.d.node, owner, u, &[], &[]) {
                                let ty = c::ShapeTree::Scalar {
                                    r#type: Arc::new(ty),
                                };
                                free_vars(&ty, &mut uses);
                            }
                        }
                    }
                }
                let supers = iface.supers.iter().map(|(s, _)| self.core_name(s));
                uses.extend(supers.map(|s| k::dict_name(&q.name, &s)));
                dicts.push((k::dict_name(&q.name, &slot), uses));
            }
        }
        out.extend(dicts);
        for (x, ty) in logical {
            let mut uses = BTreeSet::new();
            ty.variables(st, &mut uses);
            out.push((x.clone(), uses));
        }
        out
    }

    /// The shape of a field's Core type, its declaration's type parameters
    /// standing for the shapes in `sub`.
    pub(super) fn core_shape(
        &self,
        node: t::NodeId,
        owner: &str,
        u: &c::Ty,
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> R<c::ShapeTree> {
        let scalar = |t: c::TmTree| {
            Ok(c::ShapeTree::Scalar {
                r#type: Arc::new(t),
            })
        };
        let number = |n: &c::Len| match n {
            c::Len::Lit { n } => t_::nat(u128::from(*n)),
            c::Len::Param { name } => match sub.iter().find(|(p, _)| p == name) {
                Some((_, s)) => shape_type((*s).clone()),
                None => t_::var(name),
            },
        };
        match u {
            c::Ty::Bool => scalar(t_::bool_ty()),
            c::Ty::Tuple { elems, .. } if elems.is_empty() => scalar(t_::unit_ty()),
            c::Ty::Int { width, signed, .. } => scalar(t_::int_ty(*width, *signed)),
            c::Ty::Float { width } => scalar(t_::int_ty(*width, false)),
            c::Ty::Param { name } => match sub.iter().find(|(p, _)| p == name) {
                Some((_, s)) => Ok((*s).clone()),
                None => scalar(c::TmTree::Var {
                    x: name.to_string(),
                }),
            },
            // Match Kernel::any_shape even when this type is a field of
            // another snapshot. Only free arguments contribute images.
            c::Ty::Any { .. } if u.is_logical() => scalar(t_::unit_ty()),
            c::Ty::Any { .. } => {
                let Some((skeleton, holes)) = c::any::any_skeleton(u) else {
                    return unsupported(node, "the snapshot of this trait value");
                };
                let args = holes
                    .iter()
                    .map(|h| self.core_shape(node, owner, h, sub, terms).map(shape_type))
                    .collect::<R<Vec<_>>>()?;
                let levels: Vec<_> = args.iter().map(|a| self.env.level_of(a)).collect();
                scalar(t_::apps(
                    c::TmTree::Const {
                        name: c::any::any_const(&skeleton),
                        levels,
                    },
                    args,
                ))
            }
            c::Ty::Ptr { .. } => scalar(t_::c("Ptr", &[])),
            c::Ty::Static { target } => self.core_shape(node, owner, target, sub, terms),
            c::Ty::Tuple { elems, .. } => {
                let parts = elems
                    .iter()
                    .map(|e| self.core_shape(node, owner, e, sub, terms))
                    .collect::<R<Vec<_>>>()?;
                Ok(t_::positional("()", parts))
            }
            c::Ty::Named {
                name,
                args,
                indices,
                ..
            } => {
                let shapes = args
                    .iter()
                    .map(|a| self.core_shape(node, owner, a, sub, terms))
                    .collect::<R<Vec<_>>>()?;
                let indices: Option<Vec<c::TmTree>> = (indices.iter())
                    .map(|t| Some(self.env.written(owner, *t)?.subst(terms)))
                    .collect();
                self.named_shape_at(
                    node,
                    name,
                    &shapes,
                    &self.field_arguments(node, owner, (name, args), &shapes, sub, terms),
                    indices.as_deref(),
                )
            }
            // a logical type written in a field's type is its own snapshot
            // (`Kernel.shapeOfTy`), read where the declaration recorded it
            c::Ty::Logical {
                ty: c::LogicalTy::Ty { r#type },
                ..
            } => match self.env.written(owner, *r#type) {
                Some(ty) => scalar(ty.subst(terms)),
                None => unsupported(node, "the snapshot type of this type"),
            },
            c::Ty::Const { arg } => Ok(number_shape(number(arg))),
            c::Ty::Char => scalar(t_::char_ty()),
            c::Ty::Str => scalar(t_::text_ty(self.env.pointer_width)),
            c::Ty::Slice { elem } => {
                let elem = shape_type(self.core_shape(node, owner, elem, sub, terms)?);
                scalar(t_::slice_ty(self.env.pointer_width, self.elems(elem)))
            }
            c::Ty::Array { elem, len } => {
                let elem = shape_type(self.core_shape(node, owner, elem, sub, terms)?);
                scalar(t_::array_ty(self.elems(elem), number(len)))
            }
            _ => unsupported(node, "the snapshot type of this type"),
        }
    }

    /// The type logic sees the values of a field's Core type `u` by, which
    /// a pointer to `u` names and a type parameter's model variable stands
    /// for at `u`: its model type, or its snapshot type where it has none.
    fn core_seen_as(
        &self,
        node: t::NodeId,
        owner: &str,
        u: &c::Ty,
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> R<c::TmTree> {
        match self.core_model(node, owner, u, sub, terms)? {
            Some(m) => Ok(m),
            None => Ok(shape_type(self.core_shape(node, owner, u, sub, terms)?)),
        }
    }

    /// The model type of a field's Core type `u`, `None` where it has none
    /// (`Kernel.modelOfTy`). `terms` holds what the model variables of the
    /// type parameters in scope stand for.
    fn core_model(
        &self,
        node: t::NodeId,
        owner: &str,
        u: &c::Ty,
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> R<Option<c::TmTree>> {
        Ok(match u {
            c::Ty::Bool => Some(t_::bool_ty()),
            c::Ty::Char => Some(t_::c("Nat", &[])),
            c::Ty::Int { signed, .. } => Some(t_::c(if *signed { "Int" } else { "Nat" }, &[])),
            c::Ty::Param { name } => {
                let m = k::model_name(name);
                match terms.iter().find(|(x, _)| *x == m) {
                    Some((_, t)) => Some(t.clone()),
                    None => return unsupported(node, "the model type of this type"),
                }
            }
            c::Ty::Tuple { elems, .. } if elems.is_empty() => Some(t_::unit_ty()),
            c::Ty::Tuple { proofs, .. } if !proofs.is_empty() => {
                return unsupported(node, "a pointer in a field to a tuple with a proof");
            }
            c::Ty::Tuple { elems, .. } => {
                let models = elems
                    .iter()
                    .map(|e| self.core_model(node, owner, e, sub, terms))
                    .collect::<R<Vec<_>>>()?;
                if models.iter().all(Option::is_none) {
                    return Ok(None);
                }
                let parts = elems
                    .iter()
                    .zip(models)
                    .enumerate()
                    .map(|(i, (e, m))| {
                        let seen = match m {
                            Some(m) => m,
                            None => shape_type(self.core_shape(node, owner, e, sub, terms)?),
                        };
                        Ok(c::ShapeTree::Scalar {
                            r#type: Arc::new(super::holes::shift(&seen, i as u32)),
                        })
                    })
                    .collect::<R<Vec<_>>>()?;
                Some(shape_type(t_::positional("()", parts)))
            }
            c::Ty::Named { name, .. } if self.env.awaited.contains(name.as_str()) => {
                return unsupported(node, "a type before its model is made");
            }
            c::Ty::Named { name, args, .. } => {
                if let Some(own) = self.env.own_models.get(name.as_str()) {
                    let Some(d) = declared(&self.env.adts.0, name) else {
                        return unsupported(node, "a struct's own model before its declaration");
                    };
                    let mut sigma = vec![];
                    for (q, a) in d.type_params.iter().zip(args) {
                        let snapshot = self.core_shape(node, owner, a, sub, terms)?;
                        sigma.push((q.name.to_string(), shape_type(snapshot)));
                        if q.r#const {
                            continue;
                        }
                        let model = self.core_seen_as(node, owner, a, sub, terms)?;
                        sigma.push((k::model_name(&q.name), model));
                    }
                    return Ok(Some(own.ty.subst(&sigma)));
                }
                let Some(adt) = self.env.models.get(name.as_str()) else {
                    return Ok(None);
                };
                let mut params = vec![];
                for (i, a) in args.iter().enumerate() {
                    let number = matches!(a, c::Ty::Const { .. });
                    if number || adt.snapshots.contains(&i) {
                        let snapshot = self.core_shape(node, owner, a, sub, terms)?;
                        params.push(shape_type(snapshot));
                    }
                    if !number {
                        params.push(self.core_seen_as(node, owner, a, sub, terms)?);
                    }
                }
                let name = &adt.name;
                Some(t_::apps(
                    self.env.adt_const(name, name, &params, None),
                    params,
                ))
            }
            // its own model where it has one: a float, a logical type
            c::Ty::Float { .. } | c::Ty::Logical { .. } => {
                Some(shape_type(self.core_shape(node, owner, u, sub, terms)?))
            }
            _ => None,
        })
    }

    /// What a field's type gives the type parameters of the type `name` that it
    /// names, from its arguments `args` with their own `shapes`
    /// (`Self::parameter_terms`). What an argument has none of here is left
    /// out, and a field that uses it is refused.
    fn field_arguments(
        &self,
        node: t::NodeId,
        owner: &str,
        (name, args): (&str, &[c::Ty]),
        shapes: &[c::ShapeTree],
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> Vec<ArgTerms> {
        let lookup = |key: String| {
            terms
                .iter()
                .find(|(x, _)| *x == key)
                .map(|(_, t)| t.clone())
        };
        let of = name;
        args.iter()
            .zip(shapes)
            .enumerate()
            .map(|(i, (a, shape))| {
                if let c::Ty::Const { arg } = a {
                    let fits = match arg {
                        c::Len::Lit { n } => Some(t_::const_fits(self.env.pointer_width, *n)),
                        c::Len::Param { name } => lookup(k::fits_var(name)),
                    };
                    return ArgTerms::Const { fits };
                }
                let layout = self.env.layout(a, &|x| lookup(k::layout_name(x)));
                if let c::Ty::Param { name } = a {
                    // it meets the bounds it meets where the field's type
                    // is written, the owner's parameter's own
                    let own = type_vars(name);
                    let bounds = terms.iter().filter(|(x, _)| !own.contains(x));
                    return ArgTerms::Type(Box::new(TypeTerms {
                        model: lookup(k::model_name(name)),
                        reader: lookup(k::model_fn_name(name)),
                        layout,
                        exact: ExactAs::ALL.map(|x| lookup(x.name(name))),
                        dicts: bounds
                            .filter_map(|(x, t)| {
                                let of = x.strip_prefix(name.as_str())?.strip_prefix("::")?;
                                Some((of.to_string(), t.clone()))
                            })
                            .collect(),
                    }));
                }
                let snapshot = shape_type(shape.clone());
                let read = |domain, body| c::TmTree::Lam {
                    domain: Arc::new(domain),
                    body: Arc::new(body),
                };
                let (model, reader) = match self.core_model(node, owner, a, sub, terms) {
                    Err(_) => (None, None),
                    // its own model, as a pointer is
                    Ok(m) if m.as_ref().is_none_or(|m| *m == snapshot) => (
                        Some(snapshot.clone()),
                        Some(read(snapshot, c::TmTree::Bound { i: 0 })),
                    ),
                    Ok(m) => {
                        // a scalar's is written as `Self::type_arg_terms`
                        // writes it
                        let domain = match a {
                            c::Ty::Named { .. } => snapshot,
                            _ => c::TmTree::ShapeTy {
                                s: Arc::new(shape.clone()),
                            },
                        };
                        let value = m
                            .as_ref()
                            .and_then(|m| self.core_model_of(node, owner, a, m, sub, terms));
                        (m, value.map(|value| read(domain, value)))
                    }
                };
                ArgTerms::Type(Box::new(TypeTerms {
                    model,
                    reader,
                    layout,
                    exact: (self.env.of_type(of, i))
                        .named(|| self.exact_field(node, owner, a, terms)),
                    dicts: vec![],
                }))
            })
            .collect()
    }

    /// The function that reads a snapshot of a field's Core type `u`, a
    /// struct with its own model, into that model.
    fn own_reader(
        &self,
        node: t::NodeId,
        owner: &str,
        u: &c::Ty,
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> Option<c::TmTree> {
        let c::Ty::Named { name, args, .. } = u else {
            return None;
        };
        let own = self.env.own_models.get(name.as_str())?;
        let shapes = args
            .iter()
            .map(|a| self.core_shape(node, owner, a, sub, terms))
            .collect::<R<Vec<_>>>()
            .ok()?;
        let given = self.field_arguments(node, owner, (name, args), &shapes, sub, terms);
        let brought = self.own_bounds(node, name, &own.r#fn, &shapes, &given);
        let mut xs = vec![];
        for (shape, of) in shapes.into_iter().zip(given) {
            xs.push(shape_type(shape));
            match of {
                ArgTerms::Type(of) => {
                    xs.extend([of.model?, of.reader?, of.layout?]);
                    xs.extend(of.exact.into_iter().collect::<Option<Vec<_>>>()?);
                }
                ArgTerms::Const { fits } => xs.push(fits?),
            }
        }
        xs.extend(brought.ok()?);
        Some(t_::apps(t_::c(&own.r#fn, &[]), xs))
    }

    /// The terms for the variables of the parameters' bounds that the own
    /// model function `of` of the struct `name` takes after the parameters'
    /// own (`OwnModel::bounds`), at arguments of these shapes and terms.
    fn own_bounds(
        &self,
        node: t::NodeId,
        name: &str,
        of: &str,
        shapes: &[c::ShapeTree],
        given: &[ArgTerms],
    ) -> R<Vec<c::TmTree>> {
        let wanted = self.bound_vars(of);
        if wanted.is_empty() {
            return Ok(vec![]);
        }
        let (params, _) = self.env.core_params(name).unwrap_or_default();
        let terms = self.parameter_terms(params, shapes, given);
        (wanted.iter())
            .map(|x| match terms.iter().find(|(y, _)| y == x) {
                Some((_, t)) => Ok(t.clone()),
                None => unsupported(node, "a model over an associated type of a bound"),
            })
            .collect()
    }

    /// The model, of the type `model`, of a snapshot of a field's Core type
    /// `u` that is the innermost bound variable (`Self::model_of`), where it
    /// is known: an array or a slice with a type parameter's value inside
    /// takes a conversion that is not written yet.
    fn core_model_of(
        &self,
        node: t::NodeId,
        owner: &str,
        u: &c::Ty,
        model: &c::TmTree,
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> Option<c::TmTree> {
        let value = t_::var("$value");
        let read = self.core_model_at(node, owner, (u, model), value, sub, terms)?;
        let read = super::holes::shift(&read, 1);
        let at = c::TmTree::Bound { i: 0 };
        Some(super::holes::subst_under(&read, &[("$value".into(), at)]))
    }

    /// [`Self::core_model_of`] the snapshot `at` of a value of the type `u`,
    /// whose model has the type `model`.
    fn core_model_at(
        &self,
        node: t::NodeId,
        owner: &str,
        (u, model): (&c::Ty, &c::TmTree),
        at: c::TmTree,
        sub: &[(&str, &c::ShapeTree)],
        terms: &[(String, c::TmTree)],
    ) -> Option<c::TmTree> {
        if !self.core_needs_conversion(u) {
            return Some(c::TmTree::Model {
                t: Arc::new(at),
                r: Arc::new(model.clone()),
            });
        }
        match u {
            c::Ty::Float { width } => Some(t_::float_model(*width, at)),
            c::Ty::Param { name } => {
                let reader = k::model_fn_name(name);
                let (_, f) = terms.iter().find(|(x, _)| *x == reader)?;
                Some(super::trees::beta_head(t_::app(f.clone(), at)))
            }
            c::Ty::Tuple { elems, .. } => {
                let models = components(model).filter(|ms| ms.len() == elems.len())?;
                let c::TmTree::ShapeTy { s } = model else {
                    return None;
                };
                let part = |(i, of)| {
                    let at = component(&at, i);
                    self.core_model_at(node, owner, of, at, sub, terms)
                };
                let values = elems.iter().zip(&models).enumerate().map(part);
                Some(c::TmTree::Record {
                    values: values.collect::<Option<_>>()?,
                    s: s.clone(),
                })
            }
            c::Ty::Named { name, .. } if self.env.own_models.contains_key(name.as_str()) => {
                let f = self.own_reader(node, owner, u, sub, terms)?;
                Some(t_::app(f, at))
            }
            c::Ty::Named { name, args, .. } if self.core_holds_own(u) => {
                let shapes = args
                    .iter()
                    .map(|a| self.core_shape(node, owner, a, sub, terms))
                    .collect::<R<Vec<_>>>()
                    .ok()?;
                let given = self.field_arguments(node, owner, (name, args), &shapes, sub, terms);
                let shape = self
                    .named_shape_at(node, name, &shapes, &given, None)
                    .ok()?;
                let fields = self.params_at(name, shapes, &given);
                self.aggregate_model(node, &shape, model, at, (&[], &[]), fields.as_ref())
                    .ok()
            }
            // read from its snapshot, a type parameter's value inside it
            // too (`Kernel::find_model_fn`)
            c::Ty::Named { .. } => Some(c::TmTree::Model {
                t: Arc::new(at),
                r: Arc::new(model.clone()),
            }),
            _ => None,
        }
    }

    /// `Self::needs_conversion` of a field's Core type.
    fn core_needs_conversion(&self, u: &c::Ty) -> bool {
        match u {
            c::Ty::Param { .. } | c::Ty::Assoc { .. } | c::Ty::Float { .. } => true,
            c::Ty::Named { name, args, .. } => {
                self.env.declares_own(name) || args.iter().any(|a| self.core_needs_conversion(a))
            }
            c::Ty::Tuple { elems, .. } => elems.iter().any(|a| self.core_needs_conversion(a)),
            c::Ty::Array { elem: u, .. }
            | c::Ty::Slice { elem: u }
            | c::Ty::Static { target: u } => self.core_needs_conversion(u),
            _ => false,
        }
    }

    /// `snap!(x)` (`types.logical.snapshot`): the snapshot of a run-time
    /// place the contract names. A binder of the logic (a logic fn's
    /// parameter) holds a model: that is its snapshot where the typer has
    /// found the type its own snapshot (a logical type, a `Logical`
    /// parameter), which logic reads as that model, or where the two types
    /// are one.
    fn snap(&self, e: &t::Expr, inner: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        // The typer reduces Snap<T> to T for a Logical parameter. Logic
        // represents that T by its model type, even when the Core place
        // holds a value of the separate snapshot type.
        if matches!(self.d.ty(e.ty), t::Ty::Param(_)) && self.logical_value(e.ty) {
            return self.model(inner, s);
        }
        if self.rooted_in_binder(inner, s) {
            // A logical value is already its snapshot. In particular,
            // Snap<u8> is the bounded value, not its Nat model.
            if let t::Ty::Snap(u) = self.d.ty(e.ty)
                && !matches!(self.d.ty(inner.ty), t::Ty::Snap(_))
                && self.snapshot_type(e.node, *u)? != self.model_type(e.node, *u)?
            {
                return unsupported(e.node, "the snapshot of a logic fn's parameter");
            }
            return self.model(inner, s);
        }
        let value = self.snapshot(inner, s)?;
        // Keep an explicitly requested snapshot distinct from its model
        // even when the private reader is the identity. This ascription
        // specializes by ordinary let reduction in Core.
        if let Ok(i) = s.opaque.binary_search_by_key(&inner.node, |x| x.0)
            && let Some((public, _)) = &s.opaque[i].1.public
            && let Ok(ty) = self.snapshot_type(inner.node, *public)
        {
            return Ok(c::TmTree::LetE {
                ty: Arc::new(ty),
                value: Arc::new(value),
                body: Arc::new(c::TmTree::Bound { i: 0 }),
            });
        }
        Ok(value)
    }

    /// A value of `ty` is a logical value, its own snapshot and model, also
    /// where run-time code holds it (`types.logical.snapshot`).
    fn logical_value(&self, ty: t::TyId) -> bool {
        match self.d.ty(ty) {
            t::Ty::Adt { path, .. } => self.env.logical_adts.contains_key(self.d.path_of(*path)),
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop => true,
            // a value of a parameter bound `Logical` (`C: Charter`)
            t::Ty::Param(_) => self.env.logical(self.d, ty),
            // and of an associated type declared so (`type Key: Logical`),
            // or a model (`ModelOf<T>`), which is logical for every `T`
            t::Ty::Assoc { r#trait, name, .. } => {
                self.env.logical(self.d, ty)
                    || (self.env.logical_assocs)
                        .get(self.d.path_of(*r#trait))
                        .is_some_and(|names| names.contains(name))
            }
            _ => false,
        }
    }

    /// The snapshot of a value of `ty` is its model too, so `model_of`
    /// gives it unchanged.
    fn is_its_model(&self, ty: t::TyId) -> bool {
        match self.d.ty(ty) {
            t::Ty::Bool | t::Ty::Ptr(_) | t::Ty::Snap(_) => true,
            t::Ty::Adt { path, .. } => self.env.logical_adts.contains_key(self.d.path_of(*path)),
            t::Ty::Param(a) if self.logic_generic(a) => true,
            t::Ty::Tuple(ts) => ts.iter().all(|&u| self.is_its_model(u)),
            t::Ty::Static(u) => self.is_its_model(*u),
            _ => self.logical_value(ty),
        }
    }

    /// `e` is a path of fields and elements from a run-time local, whose value logic reads
    /// through its snapshot. A field of a logical struct the place holds is
    /// not: it is projected from that logical value.
    fn runtime_place(&self, e: &t::Expr, s: &Scope) -> bool {
        let declared_logical = |ty| {
            matches!(self.d.ty(ty), t::Ty::Adt { path, .. }
                if self.env.logical_adts.contains_key(self.d.path_of(*path)))
        };
        match &e.kind {
            t::ExprKind::Field { base, .. } => {
                !declared_logical(base.ty) && self.runtime_place(base, s)
            }
            t::ExprKind::Index {
                base, proof: None, ..
            } => self.runtime_place(base, s),
            t::ExprKind::Local(x) => {
                s.local_at(*x).is_none()
                    && !s.logical.contains(x)
                    && !s.is_component(*x)
                    && !self.logical_value(e.ty)
                    && !declared_logical(e.ty)
            }
            _ => false,
        }
    }

    /// The place `e` is a field path from a binder of the logic, whose
    /// value is a model already; a tuple's component bound here is a
    /// snapshot (`types.tuple.dependent`).
    fn rooted_in_binder(&self, e: &t::Expr, s: &Scope) -> bool {
        match &e.kind {
            t::ExprKind::Use { place, .. } => self.rooted_in_binder(place, s),
            t::ExprKind::Field { base, .. }
            | t::ExprKind::Index {
                base, proof: None, ..
            } => self.rooted_in_binder(base, s),
            t::ExprKind::Local(x) => s.binders.contains(&Some(*x)) && !s.is_component(*x),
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
            // A declared logical data type already denotes its model.
            // This includes a concrete charter in an erased signature.
            t::Ty::Adt { path, .. }
                if self.env.logical_adts.contains_key(self.d.path_of(*path)) =>
            {
                at
            }
            t::Ty::Bool => at,
            t::Ty::Float { width } => t_::float_model(*width, at),
            // a pointer has no model: proofs see it by its snapshot
            // (`Kernel::model_of_ty`, `mach.model`)
            t::Ty::Ptr(_) => at,
            // a handle's is that of the value it leads to (`types.static`)
            t::Ty::Static(u) => self.model_of(node, *u, at)?,
            // a snapshot is a logical value, its own model (`types.logical.snapshot`)
            t::Ty::Snap(_) => at,
            t::Ty::Char => t_::char_model(at),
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
            // so is a tuple of them, such as the key of a tuple of scopes
            // (`gen.scope.tuple`)
            t::Ty::Tuple(_) if self.is_its_model(ty) => at,
            // a tuple's model is its components' (`Kernel::model_of_ty`),
            // written out where one of them is not read from the snapshot
            // alone (`Kernel::composed_model`)
            t::Ty::Tuple(ts) if self.needs_conversion(ty) => {
                let c::TmTree::ShapeTy { s } = self.model_type(node, ty)? else {
                    return unsupported(node, "the model of a tuple that is not a tuple");
                };
                let part = |(i, u): (usize, &t::TyId)| self.model_of(node, *u, component(&at, i));
                let values = ts.iter().enumerate().map(part).collect::<R<_>>()?;
                c::TmTree::Record { s, values }
            }
            t::Ty::Tuple(_) => c::TmTree::Model {
                t: Arc::new(at),
                r: Arc::new(self.model_type(node, ty)?),
            },
            // a struct's own model: its definition at the type arguments'
            // snapshot types, model types and model functions, then what
            // their bounds bring, then the snapshot (`Kernel.modelFn`)
            t::Ty::Adt { path, args, .. }
                if self.env.own_models.contains_key(self.d.path_of(*path)) =>
            {
                let own = &self.env.own_models[self.d.path_of(*path)];
                let mut xs = vec![];
                for a in args {
                    xs.extend(self.arg_terms(node, *a, Used::All)?);
                }
                if !self.bound_vars(&own.r#fn).is_empty() {
                    let (shapes, given) = self.arguments(node, ty, args)?;
                    let name = self.d.path_of(*path);
                    xs.extend(self.own_bounds(node, name, &own.r#fn, &shapes, &given)?);
                }
                xs.push(at);
                t_::apps(t_::c(&own.r#fn, &[]), xs)
            }
            t::Ty::Adt { path, args, .. }
                if self.env.models.contains_key(self.d.path_of(*path)) =>
            {
                self.structural_model(node, ty, args, at)?
            }
            t::Ty::Adt { path, .. } if self.seen_by_snapshot(self.d.path_of(*path)) => at,
            t::Ty::Assoc { .. } if self.logical_value(ty) => at,
            // `<a as I>::N`: like a type parameter, the model function Core
            // gives the bound `a: I` for it (`Kernel.modelFn`)
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } if self.d.path_of(*r#trait) != super::MODEL => {
                match args.first().map(|a| self.d.ty(*a)) {
                    Some(t::Ty::Param(a)) if self.logic_generic(a) => at,
                    // an indexed member's model function is a family over
                    // its indices too (`gen.assoc`)
                    Some(t::Ty::Param(a)) => t_::app(
                        t_::apps(
                            c::TmTree::Var {
                                x: k::model_fn_name(&k::assoc_name(
                                    a,
                                    &k::slot_trait(
                                        self.d.path_of(*r#trait),
                                        self.bound_index(
                                            node,
                                            a,
                                            self.d.path_of(*r#trait),
                                            &args[1..],
                                        )?,
                                    ),
                                    name,
                                )),
                            },
                            self.index_tms(node, indices)?,
                        ),
                        at,
                    ),
                    _ => return unsupported(node, "the model of a value of this type"),
                }
            }
            // the list of the elements' models, each mapped where an
            // element is not its own model (`Kernel.modelFn`)
            t::Ty::Str => {
                let e = t_::int_ty(8, false);
                let bytes = t_::Elems::ordinary(e.clone());
                let xs = t_::text_list(self.env.pointer_width, at);
                let model = c::TmTree::Lam {
                    domain: Arc::new(e.clone()),
                    body: Arc::new(t_::int_model_of(8, false, c::TmTree::Bound { i: 0 })),
                };
                t_::list_map(bytes, t_::Elems::ordinary(t_::c("Nat", &[])), model, xs)
            }
            t::Ty::Array { elem, .. } | t::Ty::Slice(elem) => {
                let e = self.elements(node, *elem)?;
                let list = match self.d.ty(ty) {
                    t::Ty::Array { len, .. } => t_::array_list(e.clone(), len_tm(len), at),
                    _ => t_::slice_list(self.env.pointer_width, e.clone(), at),
                };
                self.element_models(node, *elem, e, list)?
            }
            _ => return unsupported(node, "the model of a value of this type"),
        })
    }

    /// Keep writes on snapshots until the whole chain is complete.
    /// Bound every write by the original length, preserved by both operations.
    fn updated_list(&self, e: &t::Expr, s: &mut Scope) -> R<(t::TyId, c::TmTree, c::TmTree)> {
        use t::ExprKind as K;
        // A range can itself supply the replacement of a splice. As in
        // Kernel::range, take and drop snapshots before mapping to models.
        if let K::IndexRange {
            base,
            start,
            end,
            proof: None,
        } = &e.kind
        {
            let (elem, xs, n) = self.updated_list(base, s)?;
            let ty = self.elements(e.node, elem)?;
            // `s[..]` of a slice is `s`, as the run-time place is. That of
            // an array is a slice, whose content Core reads off a range.
            if start.is_none() && end.is_none() && n == t_::list_len(ty.clone(), xs.clone()) {
                return Ok((elem, xs, n));
            }
            let lo = match start {
                Some(v) => self.term(v, s)?,
                None => t_::nat(0),
            };
            let hi = match end {
                Some(v) => self.term(v, s)?,
                None => n.clone(),
            };
            // the whole of an array: its list, as Core has it
            if n != t_::list_len(ty.clone(), xs.clone()) && t_::covers(&lo, &hi, &n) {
                let length = t_::list_len(ty, xs.clone());
                return Ok((elem, xs, length));
            }
            let goal = t_::and_prop(
                t_::nat_le(lo.clone(), hi.clone()),
                t_::nat_le(hi.clone(), n),
            );
            let proof = self.hole(e.node, goal.clone(), "slice bounds", s)?;
            let taken = t_::apps(ty.of("List.take"), [ty.ty.clone(), hi, xs]);
            let sub = t_::apps(ty.of("List.drop"), [ty.ty.clone(), lo, taken]);
            let checked = t_::apps(
                t_::lam(goal, t_::lam(t_::list_ty(ty.clone()), t_::bound(0))),
                [proof, sub],
            );
            let length = t_::list_len(ty, checked.clone());
            return Ok((elem, checked, length));
        }
        let K::SequenceWrite {
            base,
            start,
            end,
            value,
        } = &e.kind
        else {
            let (ty, at) = match &e.kind {
                K::Model(place) => (place.ty, self.snapshot(place, s)?),
                K::Final(id) => self.final_snapshot(e, *id, s)?,
                _ => return unsupported(e.node, "a write without a slice snapshot"),
            };
            let width = self.env.pointer_width;
            return match self.d.ty(ty) {
                t::Ty::Slice(elem) => {
                    let ty = self.elements(e.node, *elem)?;
                    let xs = t_::slice_list(width, ty.clone(), at);
                    Ok((*elem, xs.clone(), t_::list_len(ty, xs)))
                }
                t::Ty::Array { elem, len } => {
                    let ty = self.elements(e.node, *elem)?;
                    let n = len_tm(len);
                    Ok((*elem, t_::array_list(ty, n.clone(), at), n))
                }
                _ => unsupported(e.node, "a write to a non-sequence"),
            };
        };
        let (elem, xs, n) = self.updated_list(base, s)?;
        let ty = self.elements(e.node, elem)?;
        let lo = self.term(start, s)?;
        let (goal, ys) = if let Some(end) = end {
            let hi = self.term(end, s)?;
            let (_, part, _) = self.updated_list(value, s)?;
            let goal = t_::and_prop(
                t_::nat_le(lo.clone(), hi.clone()),
                t_::nat_le(hi.clone(), n.clone()),
            );
            (
                goal,
                t_::apps(ty.of("List.splice"), [ty.ty.clone(), xs, lo, hi, part]),
            )
        } else {
            let at = match &value.kind {
                K::Model(place) => self.snapshot(place, s)?,
                K::Final(id) => self.final_snapshot(value, *id, s)?.1,
                K::Call {
                    callee,
                    args,
                    needs,
                } => {
                    let path = self.d.path_of(callee.item);
                    let Some((_, at)) = self.index_snapshot(value, path, args, needs, s)? else {
                        return unsupported(value.node, "an update without an element snapshot");
                    };
                    at
                }
                _ => return unsupported(value.node, "an update without an element snapshot"),
            };
            let f = t_::lam(ty.ty.clone(), super::holes::shift(&at, 1));
            (
                t_::nat_lt(lo.clone(), n.clone()),
                t_::apps(ty.of("List.modify"), [ty.ty.clone(), xs, lo, f]),
            )
        };
        let proof = self.hole(e.node, goal.clone(), "slice bounds", s)?;
        let checked = t_::apps(
            t_::lam(goal, t_::lam(t_::list_ty(ty), t_::bound(0))),
            [proof, ys],
        );
        Ok((elem, checked, n))
    }

    fn element_models(
        &self,
        node: t::NodeId,
        elem: t::TyId,
        e: t_::Elems,
        list: c::TmTree,
    ) -> R<c::TmTree> {
        let m = self.model_type(node, elem)?;
        if m == e.ty && !self.models_itself(elem) {
            return Ok(list);
        }
        let f = t_::lam(e.ty.clone(), self.model_of(node, elem, t_::bound(0))?);
        Ok(t_::list_map(e, self.elems(m), f, list))
    }

    /// A run-time type that has a model of the same type as its snapshot,
    /// as `bool` has. Core maps each element of an array or a slice to its
    /// model there too; it takes the list as it is only where the element
    /// type has no model (`Kernel::model_of_ty`).
    fn models_itself(&self, ty: t::TyId) -> bool {
        match self.d.ty(ty) {
            t::Ty::Bool => true,
            t::Ty::Tuple(ts) => ts.is_empty() || ts.iter().any(|t| self.models_itself(*t)),
            t::Ty::Adt { path, .. } => self.env.own_models.contains_key(self.d.path_of(*path)),
            _ => false,
        }
    }

    /// `unfold!(f(args))` (`logic.unfold.application`, RFC 0046): the
    /// callee's body at the arguments, one layer (`opening::one_layer`).
    /// The type checker checked access at this site. Retain evidence
    /// for transporting proofs here, separately from the expanded term
    /// that can cross a declaration boundary (`logic.unfold.open`).
    pub(super) fn unfold(&self, call: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        let deciding = std::mem::take(&mut s.deciding);
        let t::ExprKind::Call { callee, needs, .. } = &call.kind else {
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
        self.only_called(call.node, path, s)?;
        let Some(
            def @ super::LogicDef {
                value,
                holes,
                fuel,
                elided,
                opaque,
                ..
            },
        ) = self.definition(path)
        else {
            return unsupported(
                call.node,
                "`unfold!` of a logic fn whose definition does not lower",
            );
        };
        // the body as a decider reads it, away from where it is written
        let marked = def
            .marked
            .as_deref()
            .filter(|_| deciding)
            .map(super::deciding::elsewhere);
        let value = marked.as_ref().unwrap_or(value);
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
            spine.extend(super::fuel::rec_values(shape, &spine));
            // a decider reads the body itself
            if deciding {
                return Ok(super::opening::one_layer(self.env, head, value, spine));
            }
            return Ok(t_::apps(t_::c(&super::fuel::body_name(path), &[]), spine));
        }
        if *elided {
            return unsupported(call.node, "`unfold!` of a logic fn without a body");
        }
        // A proof's body is one of its proposition, and any two proofs of
        // one proposition are the same (`logic.prop`): the proofs its body
        // leaves for the search are not known here, and the call itself
        // stands for that body.
        if !holes.is_empty() && matches!(self.d.ty(call.ty), t::Ty::Proof(_)) {
            return self.term(call, s);
        }
        // The proofs the body leaves to find are left to find here, each
        // at its own proposition, which the body states where it stands
        // (`holes::written`): the search meets them under the same
        // binders, and the kernel checks what it finds (`elab.hole`).
        let renamed = Self::fresh_proof_slots(call.node, s, holes)?;
        let filled;
        let value = if renamed.is_empty() {
            value
        } else {
            filled = value.renumber(&renamed);
            &filled
        };
        // A logical constant already stands for its value wherever it is
        // used (`const.use`), so opening it gives that value.
        if def.constant && holes.is_empty() {
            return Ok(value.clone());
        }
        let lhs = self.term(call, s)?;
        // The call's own spine, its generic arguments included.
        let mut spine = vec![];
        let mut head = &lhs;
        while let c::TmTree::App { f, a } = head {
            spine.push((**a).clone());
            head = f;
        }
        let levels = match head {
            c::TmTree::Const { levels, .. } => levels.as_slice(),
            _ => &[],
        };
        let at;
        let value = if levels.is_empty() {
            value
        } else {
            at = Self::signature_at(value, levels);
            &at
        };
        spine.reverse();
        if *opaque {
            let equation = t_::at_levels(
                &proverb_core::proof_kernel::unfold::equation_name(path),
                levels.to_vec(),
            );
            if deciding {
                return Ok(super::opening::one_layer(self.env, head, value, spine));
            }
            let recursion = super::opening::recursion();
            let f = if def.recursive { &recursion } else { head };
            let mut body = super::opening::one_layer(self.env, f, value, spine.clone());
            if !needs.is_empty() && (s.prerequisites.is_none() || !s.binders.is_empty()) {
                // Beta reduction can drop an unused proof parameter. Keep
                // the original application in a checked let so its needs
                // remain due under exactly the same binders.
                let Some(ty) = self.call_result(path, &lhs) else {
                    return unsupported(call.node, "the type of an opened call with needs");
                };
                body = c::TmTree::LetE {
                    ty: Arc::new(ty),
                    value: Arc::new(lhs.clone()),
                    body: Arc::new(super::holes::shift(&body, 1)),
                };
            }
            let (body, proof) = if def.recursive {
                let Some(result) = self.call_result(path, &lhs) else {
                    return unsupported(call.node, "the type of this recursive opening");
                };
                let level = self.scoped_level(&result);
                let ty = Self::signature_at(&def.ty, levels);
                let whole = if levels.is_empty() {
                    def.level.into()
                } else {
                    self.env.level_of(&ty)
                };
                let Some(opened) = super::opening::recursive_equation(
                    (&ty, value, whole),
                    equation,
                    head,
                    spine,
                    (result, level),
                    &body,
                ) else {
                    return unsupported(call.node, "this recursive opening");
                };
                opened
            } else {
                (body, t_::apps(equation, spine))
            };
            let ty = self.call_result(path, &lhs);
            s.openings.push(super::opening::Opening {
                level: ty.as_ref().map_or(1.into(), |t| self.scoped_level(t)),
                ty,
                call: lhs,
                body: body.clone(),
                proof,
            });
            return Ok(body);
        }
        Ok(super::opening::one_layer(self.env, head, value, spine))
    }

    /// `final!(x)` in a signature (`fn.final`): the model of what the
    /// `&mut` parameter `x` holds when the borrow ends, `final x`.
    fn final_value(&self, e: &t::Expr, x: t::LocalId, s: &mut Scope) -> R<c::TmTree> {
        let (ty, at) = self.final_snapshot(e, x, s)?;
        self.model_of(e.node, ty, at)
    }

    fn final_snapshot(&self, e: &t::Expr, x: t::LocalId, s: &Scope) -> R<(t::TyId, c::TmTree)> {
        // Core binds one final tuple for all yielded places. Project
        // exactly the same field as the entry result, only for &mut.
        if let t::DeclKind::Fn(f) = &self.d.kind
            && let Some(i) = f.result_parts.iter().position(|p| *p == x)
            && f.ret_places.get(i) == Some(&t::Mode::Mut)
            && let t::Ty::Tuple(parts) = self.d.ty(f.ret)
            && let Some((_, c::TmTree::Field { t, f })) = s.parts.iter().find(|(p, _)| *p == x)
            && let c::TmTree::Var { x: result } = &**t
        {
            return Ok((
                parts[i],
                c::TmTree::Field {
                    t: Arc::new(c::TmTree::Var {
                        x: k::final_name(result),
                    }),
                    f: f.clone(),
                },
            ));
        }
        // A named exclusive result is also a place whose final value
        // the caller supplies at release (fn.accessor.final). Its binder
        // denotes the whole result only for a single-place accessor.
        let borrowed = match &self.d.kind {
            t::DeclKind::Fn(f)
                if f.result == Some(x) && f.ret_mode == t::Mode::Mut && f.ret_places.is_empty() =>
            {
                Some(f.ret)
            }
            t::DeclKind::Fn(f) => f
                .params
                .iter()
                .find(|p| p.local == x && p.mode == t::Mode::Mut)
                .map(|p| p.ty),
            _ => None,
        };
        let Some(ty) = borrowed.filter(|_| s.modeled.contains(&x)) else {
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

    /// The value `digits` of the integer type `i`, with the proof that it is
    /// in range.
    fn int_snapshot(&self, node: t::NodeId, i: t::IntTy, digits: &str) -> R<c::TmTree> {
        let (width, signed) = self.int(i);
        let Ok(value) = digits.parse::<c::Integer>() else {
            return unsupported(node, "an integer literal beyond 128 bits");
        };
        Ok(t_::int_const(value, width, signed))
    }

    /// What the declaration of the static `x` says of it.
    pub(super) fn static_at(&self, x: t::PathId) -> Option<&super::Static> {
        self.static_decl(self.d.path_of(x))
    }

    /// The snapshot of a constant expression, evaluated (`const.expr`): what
    /// logic reads a static as that starts with it, since a static never
    /// changes.
    pub(super) fn static_value(&self, e: &t::Expr) -> R<c::TmTree> {
        self.value(e, &mut |part, _| self.static_value(part))
    }

    /// The snapshot of a value written out: a literal, or a tuple, struct,
    /// variant or array of the snapshots `part` gives for what it holds, told
    /// the shape of a field.
    fn value(
        &self,
        e: &t::Expr,
        part: &mut dyn FnMut(&t::Expr, Option<&c::ShapeTree>) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        use t::ExprKind as K;
        let shape = || self.snapshot_shape(e.node, e.ty);
        Ok(match &e.kind {
            K::Lit(t::Lit::Int(digits)) if let t::Ty::Int(i) = self.d.ty(e.ty) => {
                self.int_snapshot(e.node, *i, digits)?
            }
            K::Lit(t::Lit::Bool(b)) => t_::c(if *b { "Bool.true" } else { "Bool.false" }, &[]),
            K::Lit(t::Lit::Char(scalar)) => t_::char_const(u128::from(*scalar)),
            K::Lit(t::Lit::Unit) => t_::c("PUnit.unit", &[1]),
            K::Tuple(es) if es.is_empty() => t_::c("PUnit.unit", &[1]),
            K::Tuple(es) => c::TmTree::Record {
                s: Arc::new(shape()?),
                values: es.iter().map(|x| part(x, None)).collect::<R<_>>()?,
            },
            K::Struct { fields, base: None } => {
                let s = shape()?;
                let Some(parts) = self.env.fields_of(&s) else {
                    return unsupported(e.node, "a struct of this type");
                };
                let values = parts
                    .iter()
                    .map(|(f, at)| match fields.iter().find(|(g, _)| g == f) {
                        Some((_, x)) => part(x, Some(at)),
                        None => unsupported(e.node, "a struct with a field left out"),
                    })
                    .collect::<R<_>>()?;
                c::TmTree::Record {
                    s: Arc::new(s),
                    values,
                }
            }
            K::Variant { variant, fields } => {
                let s = shape()?;
                let parts = (self.env.variants_of(&s).into_iter().flatten())
                    .find_map(|(v, parts)| (v == *variant).then_some(parts));
                let Some(parts) = parts.filter(|parts| parts.len() == fields.len()) else {
                    return unsupported(e.node, "a variant of this type");
                };
                let values = (fields.iter().zip(&parts))
                    .map(|(x, (_, at))| part(x, Some(at)))
                    .collect::<R<_>>()?;
                c::TmTree::Variant {
                    s: Arc::new(s),
                    v: variant.clone(),
                    values,
                }
            }
            K::Array(es) if let t::Ty::Array { elem, .. } = self.d.ty(e.ty) => t_::array_of(
                self.elements(e.node, *elem)?,
                es.iter().map(|x| part(x, None)).collect::<R<_>>()?,
            ),
            K::Repeat { value, len } => t_::array_repeated(
                self.elements(e.node, value.ty)?,
                len_tm(len),
                part(value, None)?,
            ),
            K::Lit(t::Lit::Str(text)) => t_::text_const(self.env.pointer_width, text),
            // a handle is, to the logic, the value it leads to: an array as
            // the slice that covers it (`types.static`)
            K::Handle(to) => {
                let value = part(to, None)?;
                match (self.d.ty(to.ty), self.d.ty(e.ty)) {
                    (
                        t::Ty::Array {
                            elem,
                            len: len @ t::LenKey::Lit(n),
                        },
                        t::Ty::Static(target),
                    ) if matches!(self.d.ty(*target), t::Ty::Slice(_)) => {
                        let width = self.env.pointer_width;
                        let elem = self.elements(e.node, *elem)?;
                        let n = t_::int_const(u128::from(*n).into(), width, false);
                        t_::whole_range(width, elem, len_tm(len), value, n)
                    }
                    _ => value,
                }
            }
            K::Constant(value) => part(value, None)?,
            K::Static(x) => match self.static_at(*x).and_then(|s| s.value.clone()) {
                Some(value) => value,
                None => return unsupported(e.node, "a static of this type in logic"),
            },
            _ => return unsupported(e.node, "this value in logic"),
        })
    }

    /// The value of the `static mut` named `x`, of type `ty`
    /// ([`c::kernel::static_mut_value`]).
    pub(super) fn static_mut_value(
        &self,
        at: t::NodeId,
        ty: t::TyId,
        x: &str,
    ) -> Option<c::TmTree> {
        let s = self.snapshot_shape(at, ty).ok()?;
        let fields: Vec<_> = (self.env.fields_of(&s)?.into_iter())
            .map(|(_, field)| {
                let first =
                    (self.env.variants_of(&field)).and_then(|vs| Some(vs.first()?.0.clone()));
                (field, first)
            })
            .collect();
        Some(c::kernel::static_mut_value(s, fields, x))
    }

    /// The snapshot of a run-time place a signature names.
    fn snapshot(&self, e: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        use t::ExprKind as K;
        match &e.kind {
            K::Use { place, .. } => self.snapshot(place, s),
            K::ConstParam(n) => {
                let [number, fits] = const_vars(n).map(|x| t_::var(&x));
                Ok(t_::usize_snap(self.env.pointer_width, number, fits))
            }
            K::Cast { value, proof: None }
                if matches!(
                    (self.d.ty(value.ty), self.d.ty(e.ty)),
                    (t::Ty::Float { width: 32 }, t::Ty::Int(t::IntTy::U32))
                        | (t::Ty::Int(t::IntTy::U32), t::Ty::Float { width: 32 })
                        | (t::Ty::Float { width: 64 }, t::Ty::Int(t::IntTy::U64))
                        | (t::Ty::Int(t::IntTy::U64), t::Ty::Float { width: 64 })
                ) =>
            {
                self.snapshot(value, s)
            }
            K::Final(x) => self.final_snapshot(e, *x, s).map(|(_, at)| at),
            // a tuple's earlier component, bound where its later ones stand
            K::Local(x) if s.is_component(*x) => Ok(s.local_at(*x).expect("bound")),
            K::Local(x) if s.parts.iter().any(|(p, _)| p == x) => Ok(s
                .parts
                .iter()
                .find(|(p, _)| p == x)
                .map(|(_, t)| t.clone())
                .expect("a part")),
            // a bound snapshot, as a logic fn's `x: Snap<T>` parameter or
            // typed receiver, is its own snapshot (`logic.fn.signature`)
            K::Local(x)
                if matches!(self.d.ty(e.ty), t::Ty::Snap(_))
                    && let Some(v) = s.local_at(*x) =>
            {
                Ok(v)
            }
            // so is a binder of a type seen by its snapshot
            K::Local(x)
                if self.holds_snapshots(e.ty)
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
            K::Field { base, field } => Ok(c::TmTree::Field {
                t: Arc::new(self.snapshot(base, s)?),
                f: field.clone(),
            }),
            // A full slice keeps its base's current elements. An array
            // additionally supplies the length and its usize bound, as
            // in place_snapshot for a named loan of the whole array.
            K::IndexRange {
                base,
                start: None,
                end: None,
                proof: None,
            } => {
                let at = self.snapshot(base, s)?;
                match self.d.ty(base.ty) {
                    t::Ty::Slice(_) => Ok(at),
                    t::Ty::Array { elem, len } => {
                        let width = self.env.pointer_width;
                        let elements = self.elements(e.node, *elem)?;
                        let [n, fits] = const_terms(width, &core_len(len));
                        let hi = t_::usize_snap(width, n.clone(), fits);
                        Ok(t_::whole_range(width, elements, n, at, hi))
                    }
                    _ => unsupported(e.node, "a range of this type"),
                }
            }
            // an element of a run-time array or slice, as a condition reads
            // it: its index is run-time code there, or what logic makes of it
            K::Index {
                base,
                index,
                proof: None,
                ..
            } => {
                let i = match self.number(index, s) {
                    Some((Sort::Nat, i)) => i,
                    Some(_) => return unsupported(e.node, "an index of this type"),
                    None => self.term(index, s)?,
                };
                let (elem, len) = match self.d.ty(base.ty) {
                    t::Ty::Array { elem, len } => (*elem, Some(len_tm(len))),
                    t::Ty::Slice(elem) => (*elem, None),
                    _ => return unsupported(e.node, "an element of this type"),
                };
                let base = self.snapshot(base, s)?;
                self.element(e.node, elem, len, base, i, s)
            }
            // a value built where its snapshot is taken: a constant's
            // (`const.use`), or a variant as in `snap!(Slot::Uninit)`
            // (`types.logical.snapshot`)
            K::Lit(_)
            | K::Tuple(_)
            | K::Struct { .. }
            | K::Variant { .. }
            | K::Array(_)
            | K::Repeat { .. }
            | K::Handle(_)
            | K::Constant(_)
            | K::Static(_) => self.value(e, &mut |part, at| match at {
                Some(at) => self.part_snapshot(part, at, s),
                None => self.snapshot(part, s),
            }),
            // any other value of a type that logic sees by its snapshot
            _ if self.holds_snapshots(e.ty) || self.logical_value(e.ty) => self.term(e, s),
            _ => unsupported(e.node, "the model of this expression"),
        }
    }

    /// The snapshot of a value `e` written as a field of a run-time type's
    /// snapshot, whose shape is `at`. A name bound in logic is a model, so
    /// only one that is its own snapshot can stand there. A numeral that
    /// logic reads as a `Nat` or an `Int` is the field's integer.
    fn part_snapshot(&self, e: &t::Expr, at: &c::ShapeTree, s: &mut Scope) -> R<c::TmTree> {
        // the place itself, not its model
        if let t::ExprKind::Model(place) = &e.kind {
            return self.part_snapshot(place, at, s);
        }
        if let Some((width, signed)) = int_of_shape(at)
            && matches!(self.d.ty(e.ty), t::Ty::Nat | t::Ty::IntLogic)
        {
            return match &e.kind {
                t::ExprKind::Lit(t::Lit::Int(digits)) => match digits.parse::<c::Integer>() {
                    Ok(n) if int_holds(&n, width, signed) => Ok(t_::int_const(n, width, signed)),
                    _ => unsupported(e.node, "a number that its field cannot hold"),
                },
                _ => unsupported(e.node, "a number that nothing shows to fit its field"),
            };
        }
        if self.rooted_in_binder(e, s) {
            if !matches!(self.d.ty(e.ty), t::Ty::Snap(_))
                && self.snapshot_type(e.node, e.ty)? != self.model_type(e.node, e.ty)?
            {
                return unsupported(e.node, "the snapshot of a logic fn's parameter");
            }
            return self.model(e, s);
        }
        if t::is_evidence(&self.d.tys, e.ty) {
            return self.term(e, s);
        }
        self.snapshot(e, s)
    }

    /// `|x: A, ..| e` in logic: one abstraction per parameter.
    pub(super) fn lambda(
        &self,
        params: &[(t::LocalId, t::TyId)],
        body: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some(((x, ty), rest)) = params.split_first() else {
            return self.term(body, s);
        };
        // a parameter's type is reported at the parameter
        let at = self.d_fn_local(body.node, *x).map_or(body.node, |l| l.node);
        let domain = self.logical_type(at, *ty)?;
        // `|b| Box::measure_by(b, f)` is that function of `b`, as the equations of
        // sizes write it
        let sizes = matches!(body.kind, t::ExprKind::Size { .. });
        let body = s.under(Some(*x), |s| self.lambda(rest, body, s))?;
        Ok(match sizes {
            true => sizes::applied(domain, body),
            false => t_::lam(domain, body),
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
        let Some(((x, ty), rest)) = params.split_first() else {
            s.goal = Some(goal);
            return self.term(body, s);
        };
        let c::TmTree::Pi {
            mut domain,
            body: cod,
        } = super::trees::beta_head(goal)
        else {
            return unsupported(
                node,
                "a closure with more parameters than its proposition binds",
            );
        };
        // A proof hypothesis gets its proposition from the implication.
        // A quantified value already has a checked carrier, even when
        // the body ignores it. Never replace that type with the goal's.
        // A parameter nothing types has the binder's type.
        if matches!(self.d.ty(*ty), t::Ty::Infer | t::Ty::Proof(_)) {
            s.inferred.push((*x, s.binders.len(), (*domain).clone()));
            let inner = s.under(Some(*x), |s| {
                self.proof_lambda(node, rest, body, Arc::unwrap_or_clone(cod), s)
            });
            s.inferred.pop();
            return Ok(c::TmTree::Lam {
                domain,
                body: Arc::new(inner?),
            });
        }
        let at = self.d_fn_local(node, *x)?.node;
        let mut actual = self.logical_type(at, *ty)?;
        self.env
            .field_levels(Arc::make_mut(&mut domain), &self.level_binders());
        self.env.field_levels(&mut actual, &self.level_binders());
        if actual != *domain {
            let help = match (&*domain, &actual) {
                (c::TmTree::Const { name: expected, .. }, c::TmTree::Const { name: found, .. })
                    if expected != found =>
                {
                    let spelling = |name: &str| match name {
                        "Bool" => "bool".to_string(),
                        other => other.to_string(),
                    };
                    format!(
                        "The proposition binds a value of type `{}`, but this parameter has type `{}`. Use the type in the proposition.",
                        spelling(expected),
                        spelling(found)
                    )
                }
                _ => "Use the same parameter type as in the proposition being proved.".into(),
            };
            return Err(super::Unsupported {
                node: at,
                file: None,
                construct: "a mismatched proof parameter".into(),
                diagnostic: Some(super::SourceError {
                    file: self.d.file,
                    code: proverb_types::codes::MISMATCH.0,
                    message: super::SourceMessage::Plain(
                        "this parameter's type does not match the proposition",
                    ),
                    help,
                }),
                internal: false,
            });
        }
        let inner = s.under(Some(*x), |s| {
            self.proof_lambda(node, rest, body, Arc::unwrap_or_clone(cod), s)
        })?;
        Ok(c::TmTree::Lam {
            domain,
            body: Arc::new(inner),
        })
    }

    fn forall(&self, binders: &[t::LocalId], body: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        let Some((x, rest)) = binders.split_first() else {
            return self.term(body, s);
        };
        let l = &self.d_fn_local(body.node, *x)?;
        let domain = self.entry_type(l.node, l.ty, s)?;
        let deciding = s.deciding;
        let body = s.under(Some(*x), |s| self.forall(rest, body, s))?;
        // A genuinely dependent proof binder remains distinguishable
        // from an implication in Core. For a constant codomain we still
        // need source provenance to prevent implicit instantiation.
        if matches!(self.d.ty(l.ty), t::Ty::Proof(_)) && !mentions(&body, 0) {
            return unsupported(l.node, "a nondependent quantifier over proof values");
        }
        let body = match deciding {
            true => super::deciding::named(&l.name, body),
            false => body,
        };
        Ok(pi(domain, body))
    }

    /// The arguments of a call of a logic fn or logical member of type
    /// `ty` (when known), after `generic`: the logical arguments written,
    /// each one left out found from the types of the arguments after it by
    /// matching (`logic.fn`), then the arguments.
    /// The indices of each argument's type are those of its parameter's
    /// at this call (`perm.index-eq`): a snapshot has none, so nothing
    /// after this checks them. An index fixed by a logical argument left
    /// to find is that argument's own, found from the argument.
    fn call_indices(
        &self,
        node: t::NodeId,
        path: &str,
        callee: &t::Callee,
        args: &[t::Expr],
    ) -> R<()> {
        let Some(params) = self.env.param_indices.get(path) else {
            return Ok(());
        };
        for (fixed, a) in params.iter().zip(args) {
            let t::Ty::Adt { indices: have, .. } = self.d.ty(super::unsnap(self.d, a.ty)) else {
                continue;
            };
            let want: Vec<Option<&t::Expr>> = match fixed {
                None => continue,
                Some(super::ParamIndices::SelfType) => {
                    match callee.types.first().map(|&u| self.d.ty(u)) {
                        Some(t::Ty::Adt { indices, .. }) => {
                            indices.iter().map(|&id| Some(self.d.term(id))).collect()
                        }
                        _ => continue,
                    }
                }
                Some(super::ParamIndices::Logical(at)) => at
                    .iter()
                    .map(|g| g.and_then(|g| callee.logical.get(g)))
                    .collect(),
            };
            if want.len() != have.len() {
                return Err(self.mismatched_permission(a.node));
            }
            for (w, &h) in want.iter().zip(have) {
                let Some(w) = w else { continue };
                let h = self.d.term(h);
                let same = match (&w.kind, &h.kind) {
                    (t::ExprKind::Hole | t::ExprKind::Component { .. }, _)
                    | (_, t::ExprKind::Hole) => continue,
                    _ => match same_index(w, h) {
                        Some(same) => same,
                        None => {
                            return unsupported(
                                node,
                                "a call whose argument's indices are not compared here",
                            );
                        }
                    },
                };
                if !same {
                    return Err(self.mismatched_permission(a.node));
                }
            }
        }
        Ok(())
    }

    fn logical_args(
        &self,
        e: &t::Expr,
        callee_ty: Option<&c::TmTree>,
        generic: &[c::TmTree],
        callee: &t::Callee,
        args: &[t::Expr],
        s: &mut Scope,
    ) -> R<(Vec<c::TmTree>, Option<c::TmTree>)> {
        let mut lowered = generic.to_vec();
        // The callee's type at the arguments so far: each binder's domain
        // is in the caller's terms.
        let mut ty = Telescope::new(callee_ty);
        for i in 0..generic.len() {
            ty.pass(&generic[..i]);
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
        // A logical argument left out that an argument's type gives as an
        // index of its parameter's type (`b.origin()` of `b: Bytes<a, 0>`
        // at `impl<a: Loc, n: Nat> Bytes<a, n>`) is that index.
        let mut given: Vec<Option<c::TmTree>> = vec![None; callee.logical.len()];
        if let Some(params) = self.env.param_indices.get(self.d.path_of(callee.item)) {
            for (fixed, a) in params.iter().zip(args) {
                let Some(super::ParamIndices::Logical(at)) = fixed else {
                    continue;
                };
                let t::Ty::Adt { indices: have, .. } = self.d.ty(super::unsnap(self.d, a.ty))
                else {
                    continue;
                };
                if at.len() != have.len() {
                    continue;
                }
                // the typer keeps no term for one that a static's own
                // declaration writes
                let of = match &a.kind {
                    t::ExprKind::Use { place, .. } => &place.kind,
                    kind => kind,
                };
                let written = match of {
                    t::ExprKind::Static(x) => self.static_at(*x).map(|s| &s.indices),
                    _ => None,
                };
                for (i, (g, &h)) in at.iter().zip(have).enumerate() {
                    if let &Some(g) = g
                        && let Some(l) = callee.logical.get(g)
                        && matches!(l.kind, t::ExprKind::Hole)
                        && given[g].is_none()
                    {
                        given[g] = match self.d.term(h) {
                            h if !matches!(h.kind, t::ExprKind::Hole) => Some(self.term(h, s)?),
                            _ => written.and_then(|w| w.get(i).cloned()),
                        };
                    }
                }
            }
        }
        for (i, (l, given)) in callee.logical.iter().zip(given).enumerate() {
            let v = match (&l.kind, given) {
                (t::ExprKind::Hole, Some(v)) => v,
                (t::ExprKind::Hole, None) => {
                    let x = format!("?logical{i}");
                    solved.push((x.clone(), None));
                    c::TmTree::Var { x }
                }
                _ => self.term(l, s)?,
            };
            ty.pass(&lowered);
            lowered.push(v);
        }
        for (j, a) in args.iter().enumerate() {
            let left = matches!(a.kind, t::ExprKind::Hole);
            let goal = match left
                || matches!(self.d.ty(a.ty), t::Ty::Proof(p)
                    if matches!(self.d.term(*p).kind, t::ExprKind::Hole))
            {
                // at a parameter typed by a function argument, the
                // application reduced: `p(a)` at `|x| e` is `e` at `a`
                true => ty.domain(&lowered).map(super::trees::beta_head),
                false => None,
            };
            let mut t = match goal {
                // A proof left to find is due at the callee's parameter.
                Some(goal) if left => self.hole(a.node, goal, "", s)?,
                // a proof whose proposition is the one due here, as a
                // block: it proves the callee's parameter
                Some(goal) => {
                    s.goal = Some(goal);
                    self.term(a, s)?
                }
                // a run-time value at a parameter of run-time type: its
                // model, which the callee's binder holds (`logic.capture`)
                None if matches!(&a.kind, t::ExprKind::Use { place, .. }
                    if !self.rooted_in_binder(place, s)) =>
                {
                    self.model(a, s)?
                }
                None => self.term(a, s)?,
            };
            // a proof argument that found a logical parameter as another
            // term proves its parameter at that term: it is moved to the
            // value that stands along a proof the search finds
            // (`logic.call.infer.agree`)
            let mine: Vec<&t::Agreement> = callee
                .agree
                .iter()
                .filter(|g| g.param as usize == j)
                .collect();
            if !mine.is_empty() {
                t = self.agreed(a.node, t, &mine, callee_ty, &lowered, generic.len(), s)?;
            }
            // A `Nat` where the callee takes an `Int` is that `Int`.
            if ty.takes(&lowered, &t_::c("Int", &[])) && self.sort(a.node, a.ty)? == Sort::Nat {
                t = t_::int_of_nat(t);
            }
            if !solved.is_empty()
                && let Some(domain) = ty.domain(&lowered)
            {
                let given = self.arg_type(a, &t, s)?;
                first_order_match(&domain, &given, &mut solved);
            }
            ty.pass(&lowered);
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
                    && ty.is_known() =>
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
        let result = match open {
            true => ty.result(&lowered).map(at),
            false => None,
        };
        Ok((lowered.into_iter().map(at).collect(), result))
    }

    /// `value`, a proof of a call's parameter at the logical arguments
    /// `mine` found, moved to the parameter at the ones that stand
    /// (`logic.call.infer.agree`): for each, `Eq.rec` along a proof of
    /// `found === standing` that the search finds.
    #[allow(clippy::too_many_arguments)]
    fn agreed(
        &self,
        node: t::NodeId,
        mut value: c::TmTree,
        mine: &[&t::Agreement],
        callee_ty: Option<&c::TmTree>,
        args: &[c::TmTree],
        generic: usize,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        const AT: &str = "?agree";
        // the domain of the argument after `args`, and that of the one at
        // `i` among them
        let domains = |args: &[c::TmTree], i: usize| {
            let mut ty = Telescope::new(callee_ty);
            let mut own = None;
            for j in 0..args.len() {
                if i == j {
                    own = ty.domain(&args[..j]);
                }
                ty.pass(&args[..j]);
            }
            Some((super::trees::beta_head(ty.domain(args)?), own?))
        };
        let mut found = Vec::with_capacity(mine.len());
        for g in mine {
            found.push(self.term(&g.term, s)?);
        }
        let unsupported_form =
            || unsupported(node, "a proof argument that finds a parameter in this form");
        let n = s.binders.len() as u32;
        for (k, g) in mine.iter().enumerate() {
            let i = generic + g.logical as usize;
            // the ones before stand already, this one moves, the rest
            // are still the argument's own
            let mut at = args.to_vec();
            for (m, h) in mine.iter().enumerate() {
                if m > k {
                    at[generic + h.logical as usize] = found[m].clone();
                }
            }
            at[i] = c::TmTree::Var { x: AT.into() };
            let Some((motive, ty)) = domains(&at, i) else {
                return unsupported_form();
            };
            let standing = &args[i];
            let goal = self.equal(ty.clone(), found[k].clone(), standing.clone());
            let h = self.hole(node, goal, "", s)?;
            let close = |t: &c::TmTree| close_binders(t, n);
            let Some(body) =
                super::trees::abstract_term(&close(&motive), &c::TmTree::Var { x: AT.into() }, 1)
            else {
                return unsupported_form();
            };
            let moved = super::trees::forward(
                &close(&ty),
                &close(&found[k]),
                &close(standing),
                &close(&h),
                body,
                close(&value),
            );
            value = open_binders(&moved, n, 0).map_or_else(unsupported_form, Ok)?;
        }
        Ok(value)
    }

    /// A call of `f` at `args`; one with logical arguments left open is
    /// written at its type `result` (see [`Self::logical_args`]).
    fn call_at(f: c::TmTree, args: Vec<c::TmTree>, result: Option<c::TmTree>) -> c::TmTree {
        let call = t_::apps(f, args);
        match result {
            Some(ty) => c::TmTree::LetE {
                ty: Arc::new(ty),
                value: Arc::new(call),
                body: Arc::new(c::TmTree::Bound { i: 0 }),
            },
            None => call,
        }
    }

    /// A default cannot hand a helper a completed implementation of its
    /// own trait. Specialize a proof helper at its generic arguments and
    /// replace projections from that missing witness with the corresponding
    /// fields. The ordinary default check then abstracts the available
    /// fields, rejects circular uses and submits the proof to the kernel.
    /// Keep the helper's type as an annotation and all its value arguments
    /// as applications so even an ignored argument must check.
    fn partial_proof_helper(
        &self,
        node: t::NodeId,
        path: &str,
        tr: &str,
        generic: &[c::TmTree],
    ) -> R<Option<c::TmTree>> {
        use c::TmTree as T;
        let dict = k::dict_name("Self", &self.core_name(tr));
        if !generic
            .iter()
            .any(|g| matches!(g, T::Var { x } if *x == dict))
        {
            return Ok(None);
        }
        let iface = &self.env.interfaces[tr];
        let args: Vec<_> = iface
            .params
            .iter()
            .map(|x| T::Var { x: x.clone() })
            .collect();
        let fields: Vec<_> = iface
            .members
            .iter()
            .enumerate()
            .map(|(j, (n, _))| {
                let projection = iface.projection(self.env, &args, j, T::Var { x: dict.clone() });
                (projection, field_var(n))
            })
            .collect();
        let mut witness = PartialWitness {
            tys: self,
            node,
            dict,
            fields,
            active: vec![],
        };
        let generic: Vec<_> = generic.iter().collect();
        witness.specialize(path, &generic).map(Some)
    }

    // Each opening gets its own requests in the caller. Reusing callee
    // IDs can identify unrelated proofs at two different instantiations.
    fn fresh_proof_slots(
        node: t::NodeId,
        s: &mut Scope,
        holes: &[super::holes::Hole],
    ) -> R<Vec<(u32, u32)>> {
        let mut renamed = vec![];
        for h in holes {
            let index = match (&s.holes, s.next_id) {
                (Some(here), _) => here.len(),
                (None, Some(n)) => n as usize,
                (None, None) => {
                    return unsupported(
                        node,
                        "a logic fn whose proofs have no enclosing proof scope",
                    );
                }
            };
            if index >= super::holes::LIMIT as usize {
                return unsupported(node, "too many proof slots in one declaration");
            }
            let id = index as u32;
            if let Some(here) = &mut s.holes {
                here.push(super::holes::Hole {
                    id,
                    node,
                    callee: h.callee.clone(),
                    below: h.below.clone(),
                });
            } else {
                s.next_id = Some(index as u32 + 1);
            }
            s.strategies.push((id, node));
            renamed.push((h.id, id));
        }
        Ok(renamed)
    }

    /// Substitute the callee's universe arguments before substituting
    /// terms. Levels in the actual terms belong to the caller.
    pub(super) fn signature_at(
        ty: &c::TmTree,
        args: &[proverb_core::proof_kernel::Level],
    ) -> c::TmTree {
        use c::tree::Part;
        use proverb_core::proof_kernel::Level;
        fn at(u: &Level, args: &[Level]) -> Level {
            match u {
                Level::Param { index } => args.get(*index as usize).unwrap_or(u).clone(),
                Level::Num(_) => u.clone(),
                Level::Succ { u } => Level::Succ {
                    u: Box::new(at(u, args)),
                },
                Level::Max { a, b } => at(a, args).join(at(b, args)),
            }
        }
        ty.map(0, &mut |t, _| match t {
            c::TmTree::Sort { u } => Part::Is(Some(c::TmTree::Sort { u: at(u, args) })),
            c::TmTree::Const { name, levels } if !levels.is_empty() => Part::Is(Some(
                t_::at_levels(name, levels.iter().map(|u| at(u, args)).collect::<Vec<_>>()),
            )),
            _ => Part::Within,
        })
    }

    /// The elements of a list, whose type is `ty`, at its level.
    pub(super) fn elems(&self, ty: c::TmTree) -> t_::Elems {
        let level = self.env.level_under(&ty, &self.level_binders());
        t_::Elems { ty, level }
    }

    /// The elements of an array or a slice of `elem`: its snapshot type, at
    /// its level.
    pub(super) fn elements(&self, node: t::NodeId, elem: t::TyId) -> R<t_::Elems> {
        Ok(self.elems(self.snapshot_type(node, elem)?))
    }

    pub(super) fn level_binders(&self) -> Vec<(String, proverb_core::proof_kernel::Level)> {
        self.env
            .type_levels
            .get(self.d.path_of(self.d.path))
            .into_iter()
            .flat_map(|sig| &sig.level_binders)
            .enumerate()
            .map(|(j, n)| {
                (
                    n.clone(),
                    proverb_core::proof_kernel::Level::param(j as u32),
                )
            })
            .collect()
    }

    /// `a = b` at the type `ty`, in the universe of `ty`.
    fn equal(&self, ty: c::TmTree, a: c::TmTree, b: c::TmTree) -> c::TmTree {
        t_::apps(t_::at_levels("Eq", [self.scoped_level(&ty)]), [ty, a, b])
    }

    fn shape_arm(
        &self,
        shape: &c::ShapeTree,
        scrut: &c::TmTree,
        variant: &str,
        fields: &[(String, c::ShapeTree)],
        body: c::TmTree,
    ) -> c::TmTree {
        let n = fields.len() as u32;
        let at = c::TmTree::Variant {
            s: Arc::new(shape.clone()),
            v: variant.to_owned(),
            values: (0..n).rev().map(t_::bound).collect(),
        };
        let eq = self.equal(
            super::holes::shift(&shape_type(shape.clone()), n),
            super::holes::shift(scrut, n),
            at,
        );
        fields
            .iter()
            .rev()
            .fold(t_::lam(eq, body), |minor, (_, field)| {
                t_::lam(shape_type(field.clone()), minor)
            })
    }

    fn shape_cases(
        &self,
        shape: c::ShapeTree,
        scrut: c::TmTree,
        result: c::TmTree,
        level: proverb_core::proof_kernel::Level,
        arms: Vec<c::TmTree>,
    ) -> c::TmTree {
        let whole = shape_type(shape.clone());
        let motive = t_::lam(
            whole.clone(),
            t_::pi(
                self.equal(
                    super::holes::shift(&whole, 1),
                    super::holes::shift(&scrut, 1),
                    t_::bound(0),
                ),
                super::holes::shift(&result, 2),
            ),
        );
        t_::app(
            c::TmTree::Cases {
                t: Arc::new(scrut.clone()),
                r: Arc::new(motive),
                u: level,
                s: Arc::new(shape),
                arms,
            },
            self.refl(whole, scrut),
        )
    }

    /// The proof of `a = a` at the type `ty`.
    fn refl(&self, ty: c::TmTree, a: c::TmTree) -> c::TmTree {
        t_::apps(t_::at_levels("Eq.refl", [self.scoped_level(&ty)]), [ty, a])
    }

    pub(super) fn scoped_level(&self, ty: &c::TmTree) -> proverb_core::proof_kernel::Level {
        let vars = self.level_binders();
        if vars.is_empty() || !matches!(ty, c::TmTree::App { .. }) {
            return self.env.level_under(ty, &vars);
        }
        let mut ty = ty.clone();
        self.env.field_levels(&mut ty, &vars);
        self.env.level_under(&ty, &vars)
    }

    fn logical_constant(&self, path: &str, args: &[c::TmTree]) -> c::TmTree {
        let slots = self.env.function_slots(path);
        if !slots.is_empty() {
            let levels = slots
                .iter()
                .filter_map(|&i| args.get(i))
                .map(|a| self.scoped_level(a))
                .collect::<Vec<_>>();
            return t_::at_levels(
                self.env.prelude_fns.get(path).map_or(path, String::as_str),
                levels,
            );
        }
        // A language item std declares without a body is the prelude
        // definition it names (`logic_lang_item`): its calls name that
        // definition, so the search and the inference of logical arguments
        // meet one constant for it.
        if let Some(name) = self.env.prelude_fns.get(path) {
            return prelude_constant(name);
        }
        // A fn still to be written (`mod.std.pending`) is opaque: its value
        // is only some inhabitant of its type, which no proof may see.
        match self.env.logic_fns.get(path) {
            Some(super::LogicDef {
                value,
                elided: true,
                opaque: false,
                ..
            }) => (**value).clone(),
            // a logical constant is its value (`const.use`): evaluation,
            // and so the search, sees through it
            Some(super::LogicDef {
                value,
                constant: true,
                holes,
                ..
            }) if holes.is_empty() => (**value).clone(),
            _ => t_::c(path, &[]),
        }
    }

    fn index_snapshot(
        &self,
        e: &t::Expr,
        path: &str,
        args: &[t::Expr],
        needs: &[t::Entry],
        s: &mut Scope,
    ) -> R<Option<(t::TyId, c::TmTree)>> {
        // Indexing a runtime place in logic reads the model of its
        // element snapshot. Keep logical lists (including logic fn
        // binders) and calls with written evidence on the normal path.
        if self.env.list_get.as_deref() == Some(path)
            && let [list, index] = args
            && matches!(needs, [t::Entry::Hole])
            && let Some((ty, base)) = match &list.kind {
                t::ExprKind::Model(place) if !self.rooted_in_binder(place, s) => {
                    match self.d.ty(place.ty) {
                        t::Ty::Array { .. } | t::Ty::Slice(_) => {
                            Some((place.ty, self.snapshot(place, s)?))
                        }
                        _ => None,
                    }
                }
                t::ExprKind::Final(x) => Some(self.final_snapshot(list, *x, s)?),
                // an element of an element, as in `xs[i][j]`
                _ => self.element_snapshot(list, s)?,
            }
            && let Some((elem, len)) = match self.d.ty(ty) {
                t::Ty::Array { elem, len } => Some((*elem, Some(len_tm(len)))),
                t::Ty::Slice(elem) => Some((*elem, None)),
                _ => None,
            }
        {
            let i = self.term(index, s)?;
            let value = self.element(e.node, elem, len, base, i, s)?;
            return Ok(Some((elem, value)));
        }
        Ok(None)
    }

    /// The type and snapshot of `e` where it is an element of a run-time
    /// array or slice, as logic writes one ([`Self::index_snapshot`]).
    fn element_snapshot(&self, e: &t::Expr, s: &mut Scope) -> R<Option<(t::TyId, c::TmTree)>> {
        match &e.kind {
            t::ExprKind::Call {
                callee,
                args,
                needs,
            } => self.index_snapshot(e, self.d.path_of(callee.item), args, needs, s),
            t::ExprKind::Model(place) | t::ExprKind::Use { place, .. } => {
                self.element_snapshot(place, s)
            }
            _ => Ok(None),
        }
    }

    /// The snapshot of the element at `i`, of type `elem`, of an array or
    /// slice whose snapshot is `base`: `len` is an array's length.
    fn element(
        &self,
        node: t::NodeId,
        elem: t::TyId,
        len: Option<c::TmTree>,
        base: c::TmTree,
        i: c::TmTree,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let read = super::Element {
            snapshot: self.elements(node, elem)?,
            len,
            i,
        };
        let callee = self.env.list_get.as_deref().unwrap_or("");
        read.read(self.env.pointer_width, base, |bound| {
            // A parameter may already be the index bound. Keep that
            // evidence in the term: opening this predicate under a
            // later guard must not reintroduce a proof obligation.
            if self.d.strategy(node).is_none()
                && let Some(this) = &s.this
            {
                let mut args = Vec::new();
                for (&x, domain) in this.locals.iter().zip(&this.domains) {
                    let Some(value) = s.local_at(x) else { break };
                    if rebase(domain, args.len(), &args) == bound {
                        return Ok(value);
                    }
                    args.push(value);
                }
            }
            self.hole(node, bound, callee, s)
        })
    }

    /// The known rows of bytes.value. Size is a property of the source
    /// type; only a slice or text needs the snapshot to determine it.
    fn byte_extent(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        arg: &t::Expr,
        fits: bool,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        // Lower the argument even when its value will drop out. It may
        // have obligations of its own, for example an index bound.
        let input = self.term(arg, s)?;
        if let t::Ty::Param(p) = self.d.ty(ty)
            && let Some(query) = self.extent_binding(
                p,
                if fits {
                    super::RECEIVER_FITS
                } else {
                    super::RECEIVER_SIZE
                },
            )
        {
            return Ok(t_::app(query, input));
        }
        if s.interface.is_some() && matches!(self.d.ty(ty), t::Ty::Param(p) if p=="Self") {
            let query = if fits {
                super::RECEIVER_FITS
            } else {
                super::RECEIVER_SIZE
            };
            return Ok(t_::app(t_::var(query), input));
        }
        // ByteSequences.slice_value_fits: the count stored in a slice
        // is already bounded by usize::MAX, even at stride zero.
        let own_size = fits
            && matches!(&arg.kind, t::ExprKind::Call { callee, .. }
            if self.env.value_size.as_deref() == Some(self.d.path_of(callee.item))
                && callee.types.as_slice() == [ty]);
        self.measure_bytes(node, ty, input, fits, own_size)
    }

    fn measure_bytes(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        input: c::TmTree,
        fits: bool,
        own_size: bool,
    ) -> R<c::TmTree> {
        use c::tree as tr;
        let width = self.env.pointer_width;
        let limit = tr::nat((1u128 << width) - 1);
        let size = |t| -> R<_> {
            Ok(tr::apps(
                tr::c("Layout.size", &[]),
                [tr::nat(c::layout::max_size(width)), self.layout(node, t)?],
            ))
        };
        let length = |elem: tr::Elems| {
            tr::list_len(elem.clone(), tr::slice_list(width, elem, input.clone()))
        };
        let eq = |a, b| tr::eq(tr::c("Nat", &[]), a, b);
        Ok(match self.d.ty(ty) {
            t::Ty::Str if own_size => tr::c("True", &[]),
            t::Ty::Str if fits => tr::nat_le(input, limit),
            t::Ty::Str => tr::list_len(
                tr::Elems::ordinary(tr::int_ty(8, false)),
                tr::text_list(width, input.clone()),
            ),
            t::Ty::Slice(elem) if fits => {
                let stride = size(*elem)?;
                let positive = tr::nat_lt(tr::nat(0), stride.clone());
                if own_size {
                    return Ok(positive);
                }
                let op = |name| tr::apps(tr::c(name, &[]), [input.clone(), stride.clone()]);
                tr::and_prop(
                    positive,
                    tr::and_prop(
                        eq(op("Nat.mod"), tr::nat(0)),
                        tr::nat_le(op("Nat.div"), limit),
                    ),
                )
            }
            t::Ty::Slice(elem) => tr::apps(
                tr::c("Nat.mul", &[]),
                [length(self.elements(node, *elem)?), size(*elem)?],
            ),
            _ if fits => eq(input, size(ty)?),
            _ => size(ty)?,
        })
    }

    /// A loan supplies the actual element types. Retain the caller's
    /// model, layout and exact type parameters in both dictionaries.
    pub(super) fn slice_mapper(
        &self,
        node: t::NodeId,
        path: &str,
        args: [t::TyId; 2],
    ) -> Option<c::TmTree> {
        let params = self.env.logic_generics.get(path)?;
        let used = self.env.used_params.get(path);
        let mut prefix = Vec::new();
        for (id, param) in args.into_iter().zip(params.iter()) {
            let usage = super::used_params::of_param(used, &param.name);
            prefix.extend(usage.taken(self.type_arg_terms(node, id).ok()?));
        }
        Some(t_::apps(self.logical_constant(path, &prefix), prefix))
    }

    /// Specialize a logical function of two closed field types and a
    /// constant length. Use the same argument selection as a source call.
    pub(super) fn field_mapper(
        &self,
        node: t::NodeId,
        path: &str,
        args: [c::Ty; 2],
        len: &c::Len,
    ) -> Option<c::TmTree> {
        let params = self.env.logic_generics.get(path)?;
        let used = self.env.used_params.get(path);
        let shapes = args
            .iter()
            .map(|a| self.core_shape(node, "", a, &[], &[]).ok())
            .collect::<Option<Vec<_>>>()?;
        let terms = self.field_arguments(node, "", (path, &args), &shapes, &[], &[]);
        let mut prefix = Vec::new();
        for (((ty, shape), fields), param) in args.iter().zip(shapes).zip(terms).zip(params.iter())
        {
            let ArgTerms::Type(mut fields) = fields else {
                return None;
            };
            let usage = super::used_params::of_param(used, &param.name);
            if matches!(usage, Used::All | Used::Exact | Used::Storage) {
                fields.exact = self.exact_field(node, "", ty, &[]);
            }
            let vars = [
                Some(shape_type(shape)),
                fields.model,
                fields.reader,
                fields.layout,
            ]
            .into_iter()
            .chain(fields.exact);
            prefix.extend(usage.taken(vars).collect::<Option<Vec<_>>>()?);
        }
        prefix.extend(const_terms(self.env.pointer_width, len));
        Some(t_::apps(self.logical_constant(path, &prefix), prefix))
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
        if self.env.layout_align.as_deref() == Some(path)
            && let [ty] = callee.types.as_slice()
        {
            match self.d.ty(*ty) {
                t::Ty::Param(a) if self.byte_view() => {
                    return Ok(t_::var(&format!("{a}::place_align")));
                }
                t::Ty::Str => return Ok(t_::nat(1)),
                t::Ty::Slice(elem) => {
                    return Ok(t_::apps(
                        t_::c("Layout.align", &[]),
                        [
                            t_::nat(layout::max_size(self.env.pointer_width)),
                            self.layout(e.node, *elem)?,
                        ],
                    ));
                }
                _ => {}
            }
        }
        let fits = self.env.byte_fits.as_deref() == Some(path);
        if (fits || self.env.value_size.as_deref() == Some(path))
            && let ([ty], [arg], []) = (callee.types.as_slice(), args, needs)
        {
            return self.byte_extent(e.node, *ty, arg, fits, s);
        }
        // Model is carried by every runtime type parameter as its
        // snapshot type, model type and model function. A direct call
        // on a logical snapshot uses that same function.
        if path.strip_suffix("::model") == Some(super::MODEL)
            && let [arg] = args
            && let t::Ty::Snap(ty) = self.d.ty(arg.ty)
            && needs.is_empty()
        {
            return self.model_of(e.node, *ty, self.term(arg, s)?);
        }
        if let Some((elem, at)) = self.index_snapshot(e, path, args, needs, s)? {
            return self.model_of(e.node, elem, at);
        }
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
                t::Ty::Proof(_) => {
                    let r#type = self.entry_type(e.node, e.ty, s)?;
                    (r#type, 0)
                }
                // typed `!`, as in a run-time body's arm: what is due here
                t::Ty::Never if let Some(g) = goal => (g, if s.goal_is_type { 1 } else { 0 }),
                _ => (self.logical_type(e.node, e.ty)?, 1),
            };
            return Ok(t_::apps(t_::c("False.elim", &[level]), [ty, proof]));
        }
        self.call_indices(e.node, path, callee, args)?;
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
                .map(|(_, t)| t);
            let (args, result) = self.logical_args(e, ty, &[], callee, args, s)?;
            return Ok(Self::call_at(f, args, result));
        }
        if let Some(m) = self.env.members.get(path)
            && let Some(iface) = self.env.interfaces.get(&m.r#trait)
        {
            if !needs.is_empty() {
                return unsupported(e.node, "a logical member with `needs`");
            }
            // the member being defined, by its trait's name
            if let Some(this) = &s.this
                && self.own_member(&this.path, m, callee)
            {
                s.recursive = true;
                return self.recursive_call(e, args, needs, s);
            }
            let (f, ty) = self.member_at(e.node, m, iface, callee, s.interface.as_deref())?;
            let f = self.at_binders(f, callee, s);
            let ty = ty.map(|ty| self.at_binders(ty, callee, s));
            let (args, result) = self.logical_args(e, ty.as_ref(), &[], callee, args, s)?;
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
                if this.cycle.len() > 1 {
                    self.passes_own_types(e.node, path, callee)?;
                }
                return unsupported(
                    e.node,
                    "a recursive call of a generic logic fn at other type arguments",
                );
            }
            s.recursive = true;
            return self.recursive_call(e, args, needs, s);
        }
        let in_cycle = |this: &This| this.cycle.iter().position(|f| f == path);
        let member = s.this.as_ref().and_then(in_cycle);
        if member.is_some() {
            self.passes_own_types(e.node, path, callee)?;
        }
        // The source premise fits<[T]>(value_size<[T]>(x)) reduces to
        // a positive stride. A generic fits function sees only a number
        // and loses that reduction. Instantiate the checked slice proof
        // with the element dictionaries used to build the slice's.
        // Both directions inherit ByteRepresentation. Pass it once,
        // between the writer and reader as in the bound list.
        let element_call;
        let (path, callee) = if self.env.reads_bytes.as_deref() == Some(path)
            && let Some(slice) = self.env.slice_reads_bytes.as_deref()
            && let [ty] = callee.types.as_slice()
            && let t::Ty::Slice(elem) = self.d.ty(*ty)
            && let [
                t::ImplRef::Impl { impls: writer, .. },
                t::ImplRef::Impl { impls: shared, .. },
                t::ImplRef::Impl { impls: reader, .. },
            ] = callee.impls.as_slice()
            && let [write, _] = writer.as_slice()
            && let [representation] = shared.as_slice()
            && let [read, _] = reader.as_slice()
        {
            element_call = t::Callee {
                types: vec![*elem],
                impls: vec![write.clone(), representation.clone(), read.clone()],
                ..callee.clone()
            };
            (slice, &element_call)
        } else {
            (path, callee)
        };
        let generic: Vec<c::TmTree> = self
            .generic_args(e.node, path, callee, s.interface.as_deref())?
            .into_iter()
            .map(|a| self.at_binders(a, callee, s))
            .collect();
        let ty = self
            .env
            .logic_types
            .get(path)
            .map(|ty| ty.at(s.width_predecessor.is_some()));
        let slots = self.env.function_slots(path);
        let instantiated = ty.filter(|_| !slots.is_empty()).map(|ty| {
            let levels = slots
                .iter()
                .filter_map(|&i| generic.get(i))
                .map(|a| self.scoped_level(a))
                .collect::<Vec<_>>();
            Self::signature_at(ty, &levels)
        });
        let (args, result) =
            self.logical_args(e, instantiated.as_ref().or(ty), &generic, callee, args, s)?;
        let f = if self.env.funext_fn.as_deref() == Some(path)
            && let [a, b, ..] = args.as_slice()
        {
            t_::at_levels("funext", [self.scoped_level(a), self.scoped_level(b)])
        } else {
            self.logical_constant(path, &args)
        };
        if let Some(member) = member {
            if result.is_some() {
                return unsupported(e.node, "a logical argument its arguments do not determine");
            }
            let mut vals = args;
            if !needs.is_empty() {
                let proofs =
                    self.needs_at(e, path, instantiated.as_ref().or(ty), &vals, needs, s)?;
                vals.extend(proofs);
            }
            let signature = self.env.logic_types.get(path);
            let shape = signature.and_then(|ty| ty.measured.as_deref());
            let Some(shape) = shape.filter(|shape| shape.domains.len() == vals.len()) else {
                return Err(self.not_called(e.node, path));
            };
            let at_call = rebase(&shape.measure, vals.len(), &vals);
            let name = path.rsplit("::").next().unwrap_or(path);
            return self.call_recursion(e.node, (member, name), vals, at_call, s);
        }
        if needs.is_empty()
            && let Some(tr) = s.interface.as_deref()
            && matches!(self.d.ty(e.ty), t::Ty::Proof(_))
            && let Some(helper) = self.partial_proof_helper(e.node, path, tr, &generic)?
        {
            return Ok(Self::call_at(
                helper,
                args.into_iter().skip(generic.len()).collect(),
                result,
            ));
        }
        if needs.is_empty() {
            let mut call = Self::call_at(f, args, result);
            if self.env.funext_fn.as_deref() == Some(path) {
                self.env.field_levels(&mut call, &self.level_binders());
            }
            return Ok(call);
        }
        if result.is_some() {
            return unsupported(e.node, "a logical argument its arguments do not determine");
        }
        // The symbolic width is positive. Supply the same nonnegativity
        // evidence as the symbolic obligation, under the width binder.
        if f == t_::c("Int.toNat", &[]) && matches!(needs, [t::Entry::Hole]) {
            let (width, pred) = match &s.width_predecessor {
                Some(e) => {
                    let (width, _, _, pred) = super::predecessor(e.clone());
                    (width, pred)
                }
                None => {
                    let n = u128::from(self.env.pointer_width);
                    (t_::nat(n), t_::nat(n - 1))
                }
            };
            if args == [t_::nat_op("Int.subNatNat", width, t_::nat(1))] {
                return Ok(pred);
            }
        }
        let proofs = self.needs_at(e, path, instantiated.as_ref().or(ty), &args, needs, s)?;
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
        signature: Option<&c::TmTree>,
        args: &[c::TmTree],
        needs: &[t::Entry],
        s: &mut Scope,
    ) -> R<Vec<c::TmTree>> {
        let Some(ty) = signature else {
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
                t::Entry::Given(p) => self.given_proof(p, Arc::unwrap_or_clone(domain), s)?,
                t::Entry::Hole => {
                    let callee = path.rsplit("::").next().unwrap_or(path);
                    self.hole(e.node, Arc::unwrap_or_clone(domain), callee, s)?
                }
                t::Entry::Perm { .. } | t::Entry::Passed(_) => {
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
                .all(|(g, u)| match self.d.ty(*u) {
                    t::Ty::Param(n) | t::Ty::Const(t::LenKey::Param(n)) => *n == g.name,
                    _ => false,
                });
        let mut impls = callee.impls.iter();
        let bounds = generics.iter().zip(&callee.types).all(|(g, u)| {
            g.bounds.iter().all(|(tr, _)| {
                matches!(impls.next(), Some(t::ImplRef::Bound(r, at))
                    if at == u && self.d.path_of(r.r#trait) == tr)
            })
        });
        let wheres = self.env.logic_wheres.get(path).into_iter().flatten();
        let bounds = bounds
            && wheres.into_iter().all(|(a, tr)| {
                matches!(impls.next(), Some(t::ImplRef::Bound(r, at))
                    if super::model_param(self.d, *at) == Some(a)
                        && self.d.path_of(r.r#trait) == tr)
            });
        types && bounds && impls.next().is_none()
    }

    /// Whether a call of the trait member `m` selects `path`, the member of
    /// an implementation, at that implementation's own parameters.
    pub(super) fn own_member(&self, path: &str, m: &super::Member, callee: &t::Callee) -> bool {
        let Some(t::ImplRef::Impl {
            path: by,
            args,
            impls,
            ..
        }) = callee.impls.first()
        else {
            return false;
        };
        let by = self.d.path_of(*by);
        let selected = self.env.impl_members.get(by).and_then(|ms| ms.get(&m.name));
        selected.is_some_and(|f| f == path)
            && (args.is_empty()
                || self.at_own_generics(
                    by,
                    &t::Callee {
                        outputs: vec![],
                        item: callee.item,
                        types: args.clone(),
                        logical: vec![],
                        impls: impls.clone(),
                        agree: Vec::new(),
                    },
                ))
    }

    // An open logical output may be larger than Type. It cannot be
    // packed as a value in ExactType.Value, and a logic fn cannot use it
    // where a stored type is required. Keep the same telescope when
    // constructing the definition, naming its variables and calling it.
    fn assoc_vars<T>(&self, tr: &str, n: &str, vars: [T; 8]) -> impl Iterator<Item = T> {
        let logical = self
            .env
            .type_levels
            .get(tr)
            .is_some_and(|s| s.assocs.contains(n));
        vars.into_iter().take(type_var_count(logical))
    }

    pub(super) fn generic_args(
        &self,
        node: t::NodeId,
        path: &str,
        callee: &t::Callee,
        interface: Option<&str>,
    ) -> R<Vec<c::TmTree>> {
        self.generic_values(node, path, &callee.types, &callee.impls, interface)
    }

    /// The type and interface arguments of a logic function or proposition.
    pub(super) fn generic_values(
        &self,
        node: t::NodeId,
        path: &str,
        types: &[t::TyId],
        evidence: &[t::ImplRef],
        interface: Option<&str>,
    ) -> R<Vec<c::TmTree>> {
        let Some(generics) = self.env.logic_generics.get(path) else {
            return match types.is_empty() && evidence.is_empty() {
                true => Ok(vec![]),
                false => unsupported(node, "a call of a generic logic fn"),
            };
        };
        if generics.len() != types.len() {
            return unsupported(node, "a call of a generic logic fn");
        }
        // a type argument only proofs fix is found with the logical
        // arguments (`logical_args`)
        // an implementation's run-time parameter takes the argument's
        // snapshot type, model type, model function and layout
        // (`Env::runtime_params`)
        let runtime = self.env.runtime_params.get(path);
        let used = self.env.used_params.get(path);
        let passes_extent = self.env.byte_views.contains(path);
        let mut out = vec![];
        for (i, (u, g)) in types.iter().zip(generics.iter()).enumerate() {
            if g.r#const || runtime.is_some_and(|r| r.contains(&g.name)) {
                if matches!(self.d.ty(*u), t::Ty::Infer) {
                    return unsupported(
                        node,
                        "a call that leaves an implementation's parameter to be found",
                    );
                }
                self.stored(node, *u, path)?;
                let used = super::used_params::of_param(used, &g.name);
                for term in used.taken(self.arg_terms(node, *u, used)?) {
                    out.push(super::exact::known(node, term)?);
                }
                continue;
            }
            out.push(match self.d.ty(*u) {
                t::Ty::Infer => c::TmTree::Var {
                    x: format!("{OPEN_TYPE}{i}"),
                },
                _ => self.image(node, *u)?,
            });
        }
        let mut impls = evidence.iter();
        for (g, u) in generics.iter().zip(types) {
            let (name, bounds) = (&g.name, &g.bounds);
            // each bound's arguments, then in the binders' order
            let mut chunks: Vec<Vec<c::TmTree>> = vec![];
            for (tr, fixed) in bounds {
                let mut out = vec![];
                let Some(r) = impls.next() else {
                    return unsupported(node, "a call of a generic logic fn");
                };
                let runtime_name = runtime.is_some_and(|r| r.contains(name));
                let Some(iface) = self.env.interfaces.get(tr) else {
                    for n in self.open_assocs(tr, fixed) {
                        let terms = self.assoc_terms_met(node, r, *u, interface, n)?;
                        match runtime_name {
                            true => out.extend(self.assoc_vars(tr, n, terms)),
                            false => out.push(terms[1].clone()),
                        }
                    }
                    chunks.push(out);
                    continue;
                };
                // An associated type the callee's bound fixes is no binder
                // of the callee (`generic_binders`): the call passes none.
                let free = |assocs: Vec<c::TmTree>| {
                    iface
                        .assocs
                        .iter()
                        .zip(assocs)
                        .filter(|(n, _)| {
                            !fixed.contains(n)
                                && super::argument_snapshot(n).is_none()
                                && super::super_assoc(n).is_none()
                        })
                        .map(|(_, u)| u)
                        .collect::<Vec<_>>()
                };
                // a run-time parameter's open associated types: their
                // terms, with no binder for a hidden snapshot type
                let open: Vec<&String> = iface
                    .assocs
                    .iter()
                    .filter(|n| !fixed.contains(n) && !n.starts_with('$'))
                    .collect();
                match r {
                    t::ImplRef::Impl {
                        path, args, impls, ..
                    } => {
                        let p = self.d.path_of(*path);
                        let (w, assocs) =
                            self.witness_selected(node, p, &[*u], args, impls, interface)?;
                        if runtime_name {
                            if passes_extent {
                                for (n, u) in iface.assocs.iter().zip(&assocs) {
                                    if n == super::RECEIVER_SIZE || n == super::RECEIVER_FITS {
                                        out.push(u.clone());
                                    }
                                }
                            }
                            for n in &open {
                                out.extend(self.assoc_vars(
                                    tr,
                                    n,
                                    self.assoc_terms_selected(
                                        node, p, *u, args, impls, interface, n,
                                    )?,
                                ));
                            }
                        } else {
                            out.extend(free(assocs));
                        }
                        out.push(w);
                    }
                    t::ImplRef::Bound(by, ty) if self.d.path_of(by.r#trait) == tr.as_str() => {
                        let (mut args, dict) = self.bound_witness(node, by, *ty, interface)?;
                        let assocs = args.split_off(1 + by.args.len());
                        if runtime_name {
                            for (n, u) in iface.assocs.iter().zip(assocs) {
                                if passes_extent
                                    && (n == super::RECEIVER_SIZE || n == super::RECEIVER_FITS)
                                {
                                    out.push(u);
                                    continue;
                                }
                                if !open.contains(&n) {
                                    continue;
                                }
                                out.extend(self.assoc_vars(
                                    tr,
                                    n,
                                    self.assoc_terms_of_bound(node, u)?,
                                ));
                            }
                        } else {
                            out.extend(free(assocs));
                        }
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
                chunks.push(out);
            }
            let trs: Vec<&str> = bounds.iter().map(|(tr, _)| tr.as_str()).collect();
            for j in self.dict_order(&trs) {
                out.append(&mut chunks[j]);
            }
        }
        // the witnesses its proof parameters for bounds on models take
        for (_, var) in self.where_vars(path) {
            let Some(r) = impls.next() else {
                return unsupported(node, "a call of a generic logic fn");
            };
            if var.is_none() {
                continue;
            }
            out.push(match r {
                t::ImplRef::Impl {
                    path, args, impls, ..
                } => {
                    let path = self.d.path_of(*path);
                    self.witness_selected(node, path, &[], args, impls, interface)?
                        .0
                }
                t::ImplRef::Bound(by, ty) => self.bound_witness(node, by, *ty, interface)?.1,
                t::ImplRef::Builtin { .. } => {
                    return unsupported(node, "a logical member met by a built-in implementation");
                }
            });
        }
        Ok(out)
    }

    /// The binders a generic logic fn's definition takes before its
    /// parameters: each type parameter in `Type`, then for each bound
    /// whose trait has logical members its associated types in `Type` and
    /// its witness, at the trait's interface.
    pub(super) fn generic_binders(
        &self,
        node: t::NodeId,
        params: &[t::TyParam],
    ) -> R<Vec<(String, c::TmTree)>> {
        let path = self.d.path_of(self.d.path);
        let is_runtime = |q: &t::TyParam| self.takes_type_vars(path, &q.name);
        let var = |x: String| c::TmTree::Var { x };
        let mut out: Vec<(String, c::TmTree)> = vec![];
        let slots = self.env.function_slots(self.d.path_of(self.d.path));
        for (i, q) in params.iter().enumerate() {
            if q.r#const {
                out.extend(const_var_binders(self.env.pointer_width, &q.name));
            } else if is_runtime(q) {
                let vars = type_var_binders(self.env.pointer_width, &q.name);
                let at = out.len();
                let uses = self.used_of(path, &q.name);
                out.extend(uses.taken(vars));
                // An implementation is only for types that memory can
                // store, which are ordinary. A proposition is for any.
                if matches!(self.d.kind, t::DeclKind::Prop(_)) {
                    for (j, &slot) in slots.iter().enumerate() {
                        if slot >= at
                            && let Some((_, c::TmTree::Sort { u })) = out.get_mut(slot)
                        {
                            *u = proverb_core::proof_kernel::Level::param(j as u32);
                        }
                    }
                }
                if uses == Used::Storage {
                    out.push((k::storage_name(&q.name), k::storage_type(t_::var(&q.name))));
                }
            } else {
                let u = slots.iter().position(|&j| j == i).map_or(1.into(), |j| {
                    proverb_core::proof_kernel::Level::param(j as u32)
                });
                out.push((q.name.clone(), c::TmTree::Sort { u }));
            }
        }
        for q in params {
            let trs: Vec<&str> = q.bounds.iter().map(|b| self.d.path_of(b.r#trait)).collect();
            for j in self.dict_order(&trs) {
                let b = &q.bounds[j];
                let tr = trs[j];
                let index = trs[..j].iter().filter(|other| **other == tr).count();
                let runtime_q = is_runtime(q);
                let Some(iface) = self.env.interfaces.get(tr) else {
                    let fixed: Vec<String> = b.bindings.iter().map(|(n, _)| n.clone()).collect();
                    for n in self.open_assocs(tr, &fixed) {
                        if self
                            .env
                            .indexed_assocs
                            .get(tr)
                            .is_some_and(|x| x.contains(n))
                        {
                            return unsupported(
                                node,
                                "an associated type with logical parameters, of a logic fn's type parameter",
                            );
                        }
                        let x = k::assoc_name(&q.name, &k::slot_trait(tr, index), n);
                        match runtime_q {
                            true => out.extend(self.assoc_vars(
                                tr,
                                n,
                                type_var_binders(self.env.pointer_width, &x),
                            )),
                            false => out.push((x, c::TmTree::Sort { u: 1.into() })),
                        }
                    }
                    continue;
                };
                // a run-time parameter's dictionary is over its model
                // variable, as Core's scope gives it (`Kernel.scopeContext`)
                let me = match runtime_q {
                    true => k::model_name(&q.name),
                    false => q.name.clone(),
                };
                let mut args = vec![c::TmTree::Var { x: me }];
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
                    if let Some(extent) = self.extent_binding(&q.name, n) {
                        // A logic function has no run-time parameter scope.
                        // Bind both measures before the byte dictionary,
                        // in the same order as the caller supplies them.
                        if matches!(self.d.kind, t::DeclKind::LogicFn(_)) {
                            let nat = t_::c("Nat", &[]);
                            let (name, ty) = if n == super::RECEIVER_SIZE {
                                ("value_size", t_::pi(t_::var(&q.name), nat))
                            } else {
                                ("fits_bytes", t_::pi(nat, c::TmTree::Sort { u: 0.into() }))
                            };
                            out.push((format!("{}::{name}", q.name), ty));
                        }
                        args.push(extent);
                        continue;
                    }
                    if n == super::RECEIVER_LAYOUT {
                        args.push(t_::var(&k::layout_name(&q.name)));
                        continue;
                    }
                    if n == super::RECEIVER_SIZE {
                        let snap =
                            self.assoc_term(node, &q.name, tr, &b.args, super::RECEIVER_SNAPSHOT)?;
                        args.push(t_::lam(
                            snap,
                            super::receiver_layout_size(self.env.pointer_width, &q.name),
                        ));
                        continue;
                    }
                    if n == super::RECEIVER_FITS {
                        args.push(super::sized_fits(self.env.pointer_width, &q.name));
                        continue;
                    }
                    // nor for a logical parameter's snapshot type, which is
                    // the parameter (`types.logical.snapshot`), or a run-time
                    // one's, its snapshot variable
                    if n == super::RECEIVER_SNAPSHOT && (q.logical || runtime_q) {
                        args.push(c::TmTree::Var { x: q.name.clone() });
                        continue;
                    }
                    // nor for a type argument's snapshot type, which the
                    // bound's argument fixes
                    if let Some(i) = super::argument_snapshot(n) {
                        let Some(&u) = b.args.get(i) else {
                            return unsupported(node, "a bound without its trait's arguments");
                        };
                        args.push(self.snapshot_type(node, u)?);
                        continue;
                    }
                    // a supertrait's associated type, which that bound's own
                    // binding or binder gives
                    if super::super_assoc(n).is_some() {
                        args.push(self.assoc_term(node, &q.name, tr, &b.args, n)?);
                        continue;
                    }
                    // an associated type's snapshot type: the bound's
                    // binding fixes it, else it is the variable Core names
                    // for it (`Kernel.shapeOfTy`); a logic fn's type
                    // parameter's is its model, the parameter being its
                    // own snapshot (`types.logical.snapshot`)
                    if let Some(m) = super::assoc_snapshot(n) {
                        if let Some((_, u)) = b.bindings.iter().find(|(a, _)| a == m) {
                            args.push(self.snapshot_type(node, *u)?);
                        } else {
                            let x = k::assoc_name(&q.name, &k::slot_trait(tr, index), m);
                            // bound with the associated type's model below
                            // (a run-time parameter's), or the model itself
                            args.push(c::TmTree::Var { x });
                        }
                        continue;
                    }
                    if iface.families.contains_key(&super::assoc_model(tr, n)) {
                        return unsupported(
                            node,
                            "an associated type with logical parameters, of a logic fn's type parameter",
                        );
                    }
                    let x = k::assoc_name(&q.name, &k::slot_trait(tr, index), n);
                    // a run-time parameter's associated type: its five
                    // variables, as Core's scope gives them
                    if runtime_q {
                        out.extend(self.assoc_vars(
                            tr,
                            n,
                            type_var_binders(self.env.pointer_width, &x),
                        ));
                        args.push(var(k::model_name(&x)));
                        continue;
                    }
                    args.push(c::TmTree::Var { x: x.clone() });
                    out.push((x, c::TmTree::Sort { u: 1.into() }));
                }
                args.extend(iface.super_dicts_at(self.env, &q.name));
                out.push((
                    k::dict_name(&q.name, &k::slot_trait(&self.core_name(tr), index)),
                    t_::apps(
                        self.env.adt_const(&iface.name, &iface.name, &args, None),
                        args,
                    ),
                ));
            }
        }
        out.extend(self.where_binders(node)?);
        let vars = self.level_binders();
        if !vars.is_empty() {
            for (x, ty) in &mut out {
                if let Some((_, u)) = vars.iter().find(|(n, _)| n == x) {
                    *ty = c::TmTree::Sort { u: u.clone() };
                } else {
                    self.env.field_levels(ty, &vars);
                }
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
        if let Some(r) = s.recursion() {
            let (locals, logical) = (this.locals.clone(), this.logical);
            let smaller = r.param() - logical;
            let vals = self.recursion_values(e, args, needs, s)?;
            return match self.call_on_smaller(&args[smaller], &vals, &locals, s) {
                Some(result) => result,
                None => {
                    s.not_smaller.get_or_insert(e.node);
                    unsupported(e.node, "a recursive call that is not structural")
                }
            };
        }
        let same = |j: usize| named_local(&args[j]) == Some(params[j]);
        // A hypothesis is the fn at its field and at the binders it takes:
        // every other parameter is passed as itself.
        let logical = this.logical;
        let at_field = |h: &&Hypothesis| {
            let takes = |j| {
                h.general
                    .as_ref()
                    .is_some_and(|g| g.contains(&(logical + j)))
            };
            named_local(&args[h.param]) == Some(h.field)
                && (0..args.len()).all(|j| j == h.param || takes(j) || same(j))
        };
        let means_the_call = |h: &&Hypothesis| {
            h.kept
                .as_ref()
                .is_some_and(|kept| kept.iter().all(|&j| same(j)))
        };
        let mut at_fields = s.ih.iter().rev().filter(at_field).peekable();
        let otherwise = match at_fields.peek() {
            None => "a recursive call that is not structural",
            Some(h) if h.kept.is_none() => {
                "a recursive call in a `match` that is only part of the body"
            }
            Some(_) => "a recursive call that changes a parameter of an outer `match`",
        };
        let Some(Hypothesis { at, general, .. }) = at_fields.find(means_the_call) else {
            s.not_smaller.get_or_insert(e.node);
            return unsupported(e.node, otherwise);
        };
        let (at, general) = (*at, general.clone());
        let ih = c::TmTree::Bound {
            i: (s.binders.len() - 1 - at) as u32,
        };
        let Some(g) = general else {
            return Ok(ih);
        };
        let vals = self.recursion_values(e, args, needs, s)?;
        // The hypothesis takes the generalized binders in order.
        let taken = g.iter().map(|&j| vals[j].clone());
        Ok(t_::apps(ih, taken))
    }

    /// Each of the fn's binders at a recursive call of it.
    fn recursion_values(
        &self,
        e: &t::Expr,
        args: &[t::Expr],
        needs: &[t::Entry],
        s: &mut Scope,
    ) -> R<Vec<c::TmTree>> {
        let (locals, logical) = {
            let this = s.this.as_ref().expect("in a logic fn");
            (this.locals.clone(), this.logical)
        };
        let mut vals: Vec<c::TmTree> = vec![];
        for x in &locals[..logical] {
            match s.local_at(*x) {
                Some(v) => vals.push(v),
                None => return unsupported(e.node, "a logical parameter out of scope"),
            }
        }
        self.recursive_args(e, args, needs, vals, s)
    }

    /// Each of the fn's binders at a recursive call of it: the logical ones
    /// `vals`, the arguments, then the proofs, each due at its binder's type
    /// over those before it.
    fn recursive_args(
        &self,
        e: &t::Expr,
        args: &[t::Expr],
        needs: &[t::Entry],
        mut vals: Vec<c::TmTree>,
        s: &mut Scope,
    ) -> R<Vec<c::TmTree>> {
        let domains = {
            let this = s.this.as_ref().expect("in a logic fn");
            this.domains.clone()
        };
        for a in args {
            let j = vals.len();
            let t = self.recursive_arg(a, &rebase(&domains[j], j, &vals), s)?;
            vals.push(t);
        }
        let callee = this_name(&s.this);
        for need in needs {
            let j = vals.len();
            if j >= domains.len() {
                return unsupported(e.node, "a recursive call with this many proofs");
            }
            let goal = rebase(&domains[j], j, &vals);
            let proof = match need {
                t::Entry::Given(p) => self.given_proof(p, goal, s)?,
                t::Entry::Hole => self.hole(e.node, goal, &callee, s)?,
                t::Entry::Perm { .. } | t::Entry::Passed(_) => {
                    return unsupported(e.node, "a permission passed to a logic fn");
                }
            };
            vals.push(proof);
        }
        if vals.len() != domains.len() {
            return unsupported(e.node, "a recursive call with this many proofs");
        }
        Ok(vals)
    }

    /// An argument of a recursive call, due at the fn's binder of type
    /// `domain`, stated at the arguments before it. A proof left to find,
    /// or written as a block, proves that binder's proposition, as at any
    /// call (`logic.fn`); a `Nat` where the binder is an `Int` is that
    /// `Int`.
    fn recursive_arg(&self, a: &t::Expr, domain: &c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        if matches!(a.kind, t::ExprKind::Hole) {
            return self.hole(a.node, super::trees::beta_head(domain.clone()), "", s);
        }
        if matches!(self.d.ty(a.ty), t::Ty::Proof(p)
            if matches!(self.d.term(*p).kind, t::ExprKind::Hole))
        {
            s.goal = Some(super::trees::beta_head(domain.clone()));
            return self.term(a, s);
        }
        let t = self.term(a, s)?;
        if *domain == t_::c("Int", &[]) && self.sort(a.node, a.ty)? == Sort::Nat {
            return Ok(t_::int_of_nat(t));
        }
        Ok(t)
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
        let (locals, logical, generics, me) = {
            let this = s.this.as_ref().expect("in a logic fn");
            let me = this.cycle.iter().position(|f| *f == this.path);
            (
                this.locals.clone(),
                this.logical,
                this.generics.clone(),
                me.unwrap_or(0),
            )
        };
        let mut own = vec![];
        for x in &locals {
            match s.local_at(*x) {
                Some(v) => own.push(v),
                None => return unsupported(e.node, "a recursive call where a parameter is hidden"),
            }
        }
        let vals = self.recursive_args(e, args, needs, own[..logical].to_vec(), s)?;
        let at_call = rebase(&measure, locals.len(), &vals);
        let callee = this_name(&s.this);
        let vals = generics.iter().map(|x| t_::var(x)).chain(vals).collect();
        self.call_recursion(e.node, (me, &callee), vals, at_call, s)
    }

    /// The recursion of the fn being defined for the fn at `callee.0` of its
    /// cycle, applied to `vals`, all that a call of that fn takes, and to a
    /// proof, left to the search, that the measure there, `at_call`, is below
    /// the fn's own.
    fn call_recursion(
        &self,
        node: t::NodeId,
        callee: (usize, &str),
        vals: Vec<c::TmTree>,
        at_call: c::TmTree,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let (n, measure) = {
            let this = s.this.as_ref().expect("in a logic fn");
            let measure = this.fuel.clone();
            (this.locals.len(), measure.expect("a fn with a measure"))
        };
        // The recursions are the binders after the fn's own.
        let rec = c::TmTree::Bound {
            i: (s.binders.len() - 1 - n - callee.0) as u32,
        };
        let here = self.measure_here(&measure, n, s);
        let smaller = t_::nat_lt(at_call.clone(), here.clone());
        let asked = s.holes.as_ref().map_or(0, Vec::len);
        let mut proof = self.hole(node, smaller, callee.1, s)?;
        let me = this_name(&s.this);
        if me != callee.1
            && let Some(hole) = s.holes.iter_mut().flatten().nth(asked)
        {
            hole.below = Some(me);
        }
        // below the measure as this arm reads it, so below the fn's own
        if let Some(b) = &s.bound {
            let depth = s.binders.len();
            let at_most = c::TmTree::Bound {
                i: (depth - 1 - b.proof) as u32,
            };
            let whole = rebase(&measure, n, &fn_binders(n, depth));
            let next = t_::app(t_::c("Nat.succ", &[]), at_call);
            proof = t_::apps(
                t_::c("Nat.le_trans", &[]),
                [next, here, whole, proof, at_most],
            );
        }
        Ok(t_::apps(rec, vals.into_iter().chain([proof])))
    }

    /// Refuses `path`, named at `node` without a call, where it is in one
    /// cycle with the fn being defined (`logic.fn.total.group`).
    fn only_called(&self, node: t::NodeId, path: &str, s: &Scope) -> R<()> {
        match &s.this {
            Some(this) if this.cycle.iter().any(|f| f == path) => Err(self.not_called(node, path)),
            _ => Ok(()),
        }
    }

    /// Why the fn being defined cannot name `path`, of its cycle, as it does
    /// at `node`: that fn is in what the fn's own signature says, or it is not
    /// called here.
    fn not_called(&self, node: t::NodeId, path: &str) -> super::Unsupported {
        let me = self.d.path_of(self.d.path);
        let cycle = self.env.logic_cycles.get(me).map_or(&[][..], |c| &c[..]);
        match cycles::in_signature(self.env, me, cycle) {
            Some(other) => {
                let at = (self.d.file, self.d.node);
                cycles::signature_names(self.env, at, me, &other, cycle.len())
            }
            None => cycles::not_called(self.env, (self.d.file, node), me, path, cycle),
        }
    }

    /// Refuses a call of `path`, in one cycle with the fn being defined, at
    /// other type arguments than that fn's own type parameters.
    fn passes_own_types(&self, node: t::NodeId, path: &str, callee: &t::Callee) -> R<()> {
        let me = self.d.path_of(self.d.path);
        let own = self.env.logic_generics.get(me);
        let own: Vec<&str> = own.into_iter().flatten().map(|g| &*g.name).collect();
        let same = |(x, u): (&&str, &t::TyId)| match self.d.ty(*u) {
            t::Ty::Param(n) | t::Ty::Const(t::LenKey::Param(n)) => n == x,
            _ => false,
        };
        if own.len() == callee.types.len() && own.iter().zip(&callee.types).all(same) {
            return Ok(());
        }
        let at = (self.d.file, node);
        Err(cycles::other_types(at, me, path, &own))
    }

    /// `if c { a } else { b }` in logic, on a `bool` condition: `Bool.rec`
    /// at the result's type. A condition that is a proposition does not
    /// compute, and is not supported yet.
    #[allow(clippy::too_many_arguments)]
    fn logic_if(
        &self,
        e: &t::Expr,
        cond: &t::Expr,
        name: Option<t::LocalId>,
        then: &t::Block,
        els: Option<&t::Expr>,
        goal: Option<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let deciding = std::mem::take(&mut s.deciding);
        let Some(els) = els else {
            return unsupported(e.node, "an `if` without `else` in logic");
        };
        // Each branch is under the fact of what the condition's decider
        // returned (`logic.if`): `Bool.rec` into `c = b -> T` at `c`, then
        // `Eq.refl c`. Branches that are values have a type, and the
        // motive is into `Type` (`Prop` itself is a type in `Sort 1`);
        // branches that are proofs prove the proposition due here, each
        // with its branch's fact, and the motive is into `Prop`.
        let proves = matches!(self.d.ty(e.ty), t::Ty::Proof(_));
        let ty = match (goal, self.d.ty(e.ty)) {
            (Some(g), _) if proves => g,
            (None, t::Ty::Proof(p)) if matches!(self.d.term(*p).kind, t::ExprKind::Hole) => {
                self.if_proposition(e, then, els, s)?
            }
            _ if proves => self.entry_type(e.node, e.ty, s)?,
            _ => self.logical_type(e.node, e.ty)?,
        };
        let level = if proves {
            0.into()
        } else {
            self.scoped_level(&ty)
        };
        // the condition is a `bool`; a proposition is decided where it is
        // written, with `decide!` (`logic.decide`)
        let c = self.term(cond, s)?;
        let due = proves.then(|| super::holes::shift(&ty, 1));
        let a = s.under(None, |s| {
            self.named_branch(name, cond, &c, true, due.as_ref(), s, |s, due| {
                s.deciding = deciding;
                match (&then.tail, due) {
                    (Some(tail), Some(g)) => self.logic_stmts(&then.stmts, tail, Some(g), s),
                    _ => self.logic_block(then, s),
                }
            })
        })?;
        let b = s.under(None, |s| {
            self.named_branch(name, cond, &c, false, due.as_ref(), s, |s, due| {
                s.goal = due.cloned();
                s.deciding = deciding;
                self.term(els, s)
            })
        })?;
        Ok(branch(&ty, c, level, a, b))
    }

    /// The proposition of a proof by `if` that the typer left open
    /// (`let h = if b { prove(p) } else { prove(p) };`): the one a branch
    /// states.
    fn if_proposition(
        &self,
        e: &t::Expr,
        then: &t::Block,
        els: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let stated = |x: &t::Expr| match self.d.ty(x.ty) {
            t::Ty::Proof(p) if !matches!(self.d.term(*p).kind, t::ExprKind::Hole) => Some(*p),
            _ => None,
        };
        let Some(p) = then
            .tail
            .as_deref()
            .and_then(stated)
            .or_else(|| stated(els))
        else {
            return unsupported(
                e.node,
                "a proof by `if` whose proposition is not known here",
            );
        };
        self.term(self.d.term(p), s)
    }

    /// `decide!(p)` (`logic.decide`): the `bool` that decides `p`. A
    /// proposition with no decider is the user's error (P0325), not a form
    /// left for later.
    fn decide(&self, p: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        if self.sort(p.node, p.ty)? == Sort::Bool {
            return self.term(p, s);
        }
        let undecided = |node: t::NodeId, why: super::deciding::Why| super::Unsupported {
            node,
            construct: "a proposition with no decider".into(),
            internal: false,
            file: None,
            diagnostic: Some(why.error(self.d.file)),
        };
        s.deciding = true;
        let marked = self.term(p, s).map_err(|e| {
            if e.diagnostic.is_some() || e.internal {
                return e;
            }
            undecided(e.node, super::deciding::Why::Form)
        })?;
        super::deciding::decide(self.env, &marked)
            .map(|d| d.bool)
            .map_err(|e| undecided(e.node.unwrap_or(p.node), e.why))
    }

    /// A branch of `if h: c` (`ops.match.named`, `logic.decide.facts`),
    /// where the nearest binder is the fact that `c` is `holds`: `branch`
    /// under `let h : P = ..`, or `!P` where `c` is `false`, for the
    /// proposition `P` that `c` states. `due` is what the branch is to
    /// prove. Without a name it is `branch` alone.
    #[allow(clippy::too_many_arguments)]
    fn named_branch(
        &self,
        name: Option<t::LocalId>,
        cond: &t::Expr,
        c: &c::TmTree,
        holds: bool,
        due: Option<&c::TmTree>,
        s: &mut Scope,
        branch: impl FnOnce(&mut Scope, Option<&c::TmTree>) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        let Some(h) = name else {
            return branch(s, due);
        };
        let t::Ty::Proof(p) = self.d.ty(self.d_fn_local(cond.node, h)?.ty) else {
            return unsupported(cond.node, "a named branch of this type");
        };
        let prop = self.term(self.d.term(*p), s)?;
        let c = super::holes::shift(c, 1);
        let fact = c::TmTree::Bound { i: 0 };
        let is_true = t_::eq(
            t_::c("Bool", &[]),
            c.clone(),
            super::trees::bool_const(true),
        );
        let by = |lemma: &str, args: Vec<c::TmTree>| t_::apps(t_::c(lemma, &[]), args);
        let decision = match &cond.kind {
            t::ExprKind::Decide(p) => self.decision(p, s)?,
            _ => None,
        };
        let said = if holds {
            prop.clone()
        } else {
            t_::not_prop(prop.clone())
        };
        let proof = match (decision, super::trees::Decider::call(&c)) {
            (Some(d), _) => {
                let lemma = ["Bool.decides.refute", "Bool.decides.sound"][usize::from(holds)];
                by(lemma, vec![d.bool, d.prop, d.proof, fact])
            }
            (_, Some(d)) if matches!(cond.kind, t::ExprKind::Classical(_)) => match holds {
                true => d.sound(fact),
                false => d.refute(fact),
            },
            _ if prop == is_true && holds => fact,
            _ => self.hole(cond.node, said.clone(), "", s)?,
        };
        let due = due.map(|g| super::holes::shift(g, 1));
        let body = s.under(Some(h), |s| branch(s, due.as_ref()));
        Ok(c::TmTree::LetE {
            ty: Arc::new(said),
            value: Arc::new(proof),
            body: Arc::new(body?),
        })
    }

    /// The decision of the proposition `p`; `None` where it has no decider.
    fn decision(
        &self,
        p: &t::Expr,
        s: &mut Scope,
    ) -> R<Option<super::decision::Decision<c::TmTree>>> {
        s.deciding = true;
        let marked = self.term(p, s)?;
        Ok(super::deciding::decide(self.env, &marked).ok())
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
        let deciding = std::mem::take(&mut s.deciding);
        let Some((first, rest)) = stmts.split_first() else {
            return match (&tail.kind, expect) {
                (t::ExprKind::Hole, Some(goal)) => self.hole(tail.node, goal.clone(), "", s),
                _ => {
                    s.goal = expect.cloned();
                    s.deciding = deciding;
                    let value = self.term(tail, s)?;
                    if let Some(goal) = expect {
                        let value = self.transport(tail, value, goal, s);
                        return Ok(value);
                    }
                    Ok(value)
                }
            };
        };
        // `prove(P) by e;` or another proof as a statement: a fact for the
        // rest, unnamed, as `let _ = e;` binds it (`logic.let`)
        if let t::Stmt::Expr(e) = first
            && e.role == t::Role::Proof
        {
            s.goal = None;
            let value = self.term(e, s)?;
            let ty = self.proof_type(e, &value, s)?;
            let expect = expect.map(|g| super::holes::shift(g, 1));
            let body = s.under(None, |s| {
                s.deciding = deciding;
                self.logic_stmts(rest, tail, expect.as_ref(), s)
            })?;
            return Ok(c::TmTree::LetE {
                ty: Arc::new(ty),
                value: Arc::new(value),
                body: Arc::new(body),
            });
        }
        // `let P::Arm(w) @ h = e;`: the rest under that arm
        // (`logic.prop.match`)
        if let t::Stmt::Let {
            pat,
            init: Some(e),
            els: None,
            ..
        } = first
            && matches!(pat.kind, t::PatKind::Proof { .. })
        {
            s.goal = None;
            let Some(goal) = expect else {
                let apart = self.parts_apart(pat, e, s)?;
                return self.with_parts(apart, rest, tail, s);
            };
            let proof = self.term(e, s)?;
            let Some(prop) = self.taken_apart(e, &proof, s)? else {
                return unsupported(pat.node, "a `let` on a proof of this proposition");
            };
            return self.match_proof(
                pat.node,
                e,
                proof,
                &prop,
                goal,
                &mut |name| {
                    matches!(&pat.kind, t::PatKind::Proof { arm, .. } if arm == name).then_some(pat)
                },
                &mut |_, due, s| self.logic_stmts(rest, tail, Some(&due), s),
                s,
            );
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
        // A proof annotation supplies the initializer's goal before
        // elaboration.
        let annotation = match (self.d.ty(e.ty), self.d.ty(*written)) {
            (t::Ty::Proof(_), t::Ty::Proof(p))
                if !matches!(self.d.term(*p).kind, t::ExprKind::Hole) =>
            {
                Some(self.term(self.d.term(*p), s)?)
            }
            _ => None,
        };
        s.goal = annotation.clone();
        let inferred = annotation.is_none() && matches!(self.d.ty(e.ty), t::Ty::Proof(_));
        let mut value = self.term(e, s)?;
        let ty = match (annotation, self.d.ty(e.ty)) {
            (Some(goal), _) => {
                value = self.transport(e, value, &goal, s);
                s.stated_proof(e, super::Written::Let, &goal, &value);
                goal
            }
            (None, t::Ty::Proof(_)) => self.proof_type(e, &value, s)?,
            _ => self.entry_type(e.node, e.ty, s)?,
        };
        let expect = expect.map(|g| super::holes::shift(g, 1));
        // What a name without a written type proves is what its value proves.
        let known = s.inferred.len();
        if inferred {
            s.inferred.push((*local, s.binders.len(), ty.clone()));
        }
        let body = s.under(Some(*local), |s| {
            s.deciding = deciding;
            self.logic_stmts(rest, tail, expect.as_ref(), s)
        });
        s.inferred.truncate(known);
        let body = body?;
        Ok(c::TmTree::LetE {
            ty: Arc::new(ty),
            value: Arc::new(value),
            body: Arc::new(body),
        })
    }

    /// `rest` and `tail`, a value, after a `let` that took a proof apart.
    fn with_parts(
        &self,
        apart: super::props::PartsApart,
        rest: &[t::Stmt],
        tail: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let mut lets = vec![(None, apart.prop, apart.value)];
        for (i, (x, prop, value)) in apart.named.into_iter().enumerate() {
            lets.push((
                Some(x),
                super::holes::shift(&prop, i as u32),
                super::holes::shift(&value, i as u32),
            ));
        }
        let outer = s.binder_count();
        let marks = s.marks();
        for (x, prop, _) in &lets {
            s.push_named(*x, prop);
        }
        let body = self.logic_stmts(rest, tail, None, s);
        s.reset(outer, marks);
        let mut body = body?;
        for (_, ty, value) in lets.into_iter().rev() {
            body = c::TmTree::LetE {
                ty: Arc::new(ty),
                value: Arc::new(value),
                body: Arc::new(body),
            };
        }
        Ok(body)
    }

    /// Keep a proof unchanged unless its own source or its expected type
    /// explicitly opens the required application. Core still checks the
    /// resulting term against the expected type.
    fn transport(
        &self,
        e: &t::Expr,
        value: c::TmTree,
        goal: &c::TmTree,
        s: &mut Scope,
    ) -> c::TmTree {
        let n = s.openings.len();
        if n == 0 {
            return value;
        }
        let actual = self.proof_type(e, &value, s);
        // Inferring the actual proposition grants no new openings.
        s.openings.truncate(n);
        if let Ok(actual) = actual
            && let Some(term) = s
                .openings
                .iter()
                .find_map(|o| o.cast(&actual, goal, &value))
        {
            return term;
        }
        value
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
    pub(super) fn logic_fn_type(
        &self,
        f: &t::FnDecl,
        names: &[String],
    ) -> R<super::LogicSignature> {
        let def = self.logic_fn_parts(f, names, false, None)?;
        let ty = (*def.ty).clone();
        let mut measured = def.fuel.and_then(|mut fuel| fuel.group.pop());
        let (concrete, symbolic) =
            if matches!(self.d.ty(f.ret), t::Ty::Proof(_)) && ty.any_var(&|x| x == super::PRED) {
                let pred = t_::nat(u128::from(self.env.pointer_width - 1));
                let at = [(super::PRED.into(), pred)];
                if let Some(shape) = &mut measured {
                    shape.ret = shape.ret.subst(&at);
                }
                (ty.subst(&at), Some(Box::new(ty)))
            } else {
                (ty, None)
            };
        Ok(super::LogicSignature {
            concrete,
            symbolic,
            measured: measured.map(Box::new),
        })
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
        // A default is one ordinary definition abstracted over precisely
        // the interface prefix preceding its field, then the variables of
        // the trait's types the interface leaves out (`default_vars`). In
        // particular it cannot use its own law as evidence, even when every
        // impl overrides it.
        let default = self
            .env
            .members
            .get(self.d.path_of(self.d.path))
            .filter(|_| member.is_none() && f.body.is_some());
        let binders = if let Some(m) = default {
            let Some(iface) = self.env.interfaces.get(&m.r#trait) else {
                return unsupported(node, "a default without a logical interface");
            };
            let Some(at) = iface.members.iter().position(|(n, _)| *n == m.name) else {
                return unsupported(node, "a default without a logical field");
            };
            let domains = iface.param_domains();
            let mut domains: Vec<_> = domains
                .into_iter()
                .chain(
                    iface.members[..at]
                        .iter()
                        .map(|(n, ty)| (field_var(n), ty.clone())),
                )
                .chain(
                    default_vars(self.env, iface)
                        .into_iter()
                        .map(|(_, _, x, ty)| (x, ty)),
                )
                .collect();
            for (n, (slot, _)) in default_slots(self.env, iface, &m.name)
                .into_iter()
                .enumerate()
            {
                domains[slot].1 = c::TmTree::Sort {
                    u: proverb_core::proof_kernel::Level::param(n as u32),
                };
            }
            domains
        } else if member.is_some() {
            vec![]
        } else {
            self.generic_binders(node, &f.type_params)?
        };
        let member = member.or_else(|| default.map(|m| m.r#trait.as_str()));
        let new_scope = || {
            let mut s = Scope::new(&[], &[], names);
            s.interface = member.map(str::to_string);
            s
        };
        if !f.gives.is_empty() {
            return unsupported(node, "a logic fn with `gives`");
        }
        // the signature's proofs to find: a trait's member has none, its
        // type being over the trait's variables
        let mut proofs = super::holes::SignatureProofs {
            path: self.d.path_of(self.d.path),
            generic: &binders,
            found: vec![],
        };
        let signature_scope = || {
            let mut s = new_scope();
            s.holes = member.is_none().then(Vec::new);
            s
        };
        // The logical parameters first, then the parameters, each a binder
        // over those before it (`logic.fn`).
        let mut domains = vec![];
        let mut opened = vec![];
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
            let l = self.d_fn_local(node, x)?;
            let mut scope = signature_scope();
            // a proof parameter's type is its proposition
            let d = self.under_all(&locals, &mut scope, |s| {
                let result = match self.d.ty(l.ty) {
                    t::Ty::Proof(_) | t::Ty::Arrow { .. } => {
                        let r#type = self.entry_type(node, l.ty, s)?;
                        Ok(r#type)
                    }
                    // a run-time type's binder holds its model (`logic.capture`)
                    _ => self.model_type(node, l.ty),
                };
                opened.push(std::mem::take(&mut s.openings));
                result
            })?;
            let d = self.bind_index_names(f, &locals, d, 0);
            let (holes, openings) = (scope.holes.unwrap_or_default(), opened.last_mut());
            let openings = openings.expect("those of this binder");
            domains.push(proofs.name(d, &domains, &holes, openings));
            locals.push(x);
        }
        // Each `needs` a proof binder after the parameters, its
        // proposition over them and the proofs before it (`fn.contract`).
        for n in &f.needs {
            let mut scope = signature_scope();
            let r#type = self.under_all(&locals, &mut scope, |s| {
                let result = self.entry_type(node, n.ty, s);
                opened.push(std::mem::take(&mut s.openings));
                result
            })?;
            let r#type = self.bind_index_names(f, &locals, r#type, 0);
            let (holes, openings) = (scope.holes.unwrap_or_default(), opened.last_mut());
            let openings = openings.expect("those of this binder");
            domains.push(proofs.name(r#type, &domains, &holes, openings));
            locals.push(n.local);
        }
        // The result's type, over the parameters and proofs: a proof's
        // proposition (a lemma), or a logical type.
        let mut return_openings = vec![];
        let ret = match self.d.ty(f.ret) {
            t::Ty::Proof(_) | t::Ty::Arrow { .. } => {
                let mut scope = signature_scope();
                if !with_body && member.is_none() {
                    scope.width_predecessor = Some(t_::var(super::PRED));
                }

                let ty = self.under_all(&locals, &mut scope, |s| {
                    let ty = self.entry_type(node, f.ret, s)?;
                    return_openings = std::mem::take(&mut s.openings);
                    Ok(ty)
                })?;
                let holes = scope.holes.unwrap_or_default();
                proofs.name(ty, &domains, &holes, &mut return_openings)
            }
            _ => self.logical_type(node, f.ret)?,
        };
        // Like a parameter's type, the result's may read the binders before
        // it: an indexed member does (`ModelOf<Self::Inside<{k}>>`), and so
        // do a snapshot's proof fields.
        let ret = self.bind_index_names(f, &locals, ret, 0);
        let path = self.d.path_of(self.d.path);
        if with_body && let Some((imp, tr, calls)) = self.env.law_calls.get(path) {
            let inst = self.law_instance(node, imp, tr)?;
            let props = domains.iter().chain([&ret]);
            let sites = opened.iter_mut().chain([&mut return_openings]);
            // A result that is itself an implication (`!P` is one too) or a
            // `forall` calls no member: what its type goes on with after the
            // parameters is a part of the result.
            let whole = calls.len() == domains.len() + 1;
            let calls = calls.iter().take(domains.len() + usize::from(whole));
            for ((prop, sites), call) in props.zip(sites).zip(calls) {
                if let Some((pred, args)) = call
                    && let args = args
                        .iter()
                        .map(|a| super::holes::subst_under(a, &inst))
                        .collect::<Vec<_>>()
                    && let Some(site) = super::restate::written(self, node, pred, &args, prop)?
                {
                    sites.push(site);
                }
            }
        }
        let cycle = self.env.logic_cycles.get(path).filter(|_| member.is_none());
        // The measure, over the parameters; what a call of a fn in a cycle is
        // to be below is a part of its signature (`logic.fn.total.group`).
        let measure = match &f.decreases {
            Some(m) if member.is_none() && f.body.is_some() && (with_body || cycle.is_some()) => {
                if self.sort(m.node, m.ty)? != Sort::Nat {
                    return unsupported(m.node, "a measure that is not a `Nat`");
                }
                let mut s = new_scope();
                let m = self.under_all(&locals, &mut s, |s| self.term(m, s))?;
                Some(self.bind_index_names(f, &locals, m, 0))
            }
            _ => None,
        };
        let mut fuel = None;
        if let Some(measure) = &measure {
            let level = u32::from(!matches!(self.d.ty(f.ret), t::Ty::Proof(_)));
            let shape = Shape::new(path, &binders, &domains, &ret, measure, level);
            let Some(own) = shape else {
                return unsupported(node, "a generic logic fn with this measure");
            };
            let group = match cycle {
                Some(cycle) if with_body => {
                    if f.decidable.is_some() {
                        return unsupported(
                            node,
                            "a `#[decidable]` logic fn that calls another one that calls it",
                        );
                    }
                    let shape = |g: &String| {
                        let signature = self.env.logic_types.get(g)?;
                        signature.measured.as_deref().cloned()
                    };
                    let Some(shapes) = cycle.iter().map(shape).collect() else {
                        return unsupported(
                            node,
                            "a logic fn that calls one whose signature does not lower",
                        );
                    };
                    Fuel {
                        group: shapes,
                        me: cycle.iter().position(|g| g == path).expect("in its cycle"),
                    }
                }
                _ => Fuel::alone(own),
            };
            fuel = Some(group);
        }
        let mut adapter = (with_body && self.env.restated.contains(path)).then(|| {
            Box::new(super::restate::logical(
                self.env,
                path,
                &binders,
                &domains,
                &opened,
                &ret,
                &return_openings,
            ))
        });
        let ty = domains
            .iter()
            .rev()
            .fold(ret.clone(), |r, d| pi(d.clone(), r));
        let mut holes = vec![];
        let mut proof_sites = None;
        let mut recursive = false;
        let mut pending = false;
        let mut opaque_primitive = false;
        // a proposition is lowered with the marks that a decider reads, which
        // its value is without
        let states = self.sort(node, f.ret).ok() == Some(Sort::Prop);
        let mut marked = None;
        let derived = match with_body {
            true => self.derived_member(f, &binders)?,
            false => None,
        };
        // a step of `std::proof` that the compiler runs
        let mut step = false;
        let value = match (&f.body, &f.attrs.lang) {
            _ if !with_body => t_::c("True", &[]),
            _ if let Some(d) = &derived => d.value.clone(),
            // the prelude's definition at this fn's own generic binders
            (None, Some(item)) if item == "typed.record.mk" => {
                // The constructor takes the type's exact type and its snapshot
                // type, followed by a snapshot, the copy flag, the byte width
                // and whether the place is one for atomic steps. The kernel checks the application against the
                // declared dependent telescope.
                let (c::TmTree::Const { name, .. }, [(snapshot, _), .., (exact, _)]) =
                    (&ret, binders.as_slice())
                else {
                    return unsupported(node, "the typed record constructor signature");
                };
                let exact = t_::app(t_::var(exact), t_::unit_ty());
                t_::apps(
                    t_::c(&format!("{name}.mk"), &[]),
                    [exact, t_::var(snapshot)],
                )
            }
            // Expose the same checked List.rec term used by element_models.
            // Under xs and f, the cons step binds x, tail and the result.
            (None, Some(item)) if item == "list.map" => {
                let ([(e, _), (m, _)], [xs, f]) = (binders.as_slice(), domains.as_slice()) else {
                    return unsupported(node, "a list map without its element types and function");
                };
                let [e, m] = [e, m].map(|x| self.elems(t_::var(x)));
                let body = t_::list_map(e, m, t_::bound(3), t_::bound(1));
                t_::lam(xs.clone(), t_::lam(f.clone(), body))
            }
            (None, Some(item)) if item == "bytes.scalar" => {
                t_::lam(t_::char_ty(), t_::char_model(t_::bound(0)))
            }
            (None, Some(item)) if item == "bytes.scalar_range" => t_::lam(
                t_::char_ty(),
                t_::apps(
                    t_::c("PSigma.snd", &[1, 0]),
                    [t_::c("Nat", &[]), t_::char_range(), t_::bound(0)],
                ),
            ),
            (None, Some(item)) if item == "bytes.text" => {
                let width = self.env.pointer_width;
                t_::lam(t_::text_ty(width), t_::text_list(width, t_::bound(0)))
            }
            (None, Some(item)) if item == "bytes.remaining" => t_::c("Bytes.remaining", &[]),
            // The two equations of the prelude's validator. Both
            // implications are the identity. Type checking them requires
            // the library's transition to agree with the one in Core.
            (None, Some(item)) if matches!(item.as_str(), "bytes.text_cons" | "bytes.text_nil") => {
                let byte = t_::int_ty(8, false);
                let xs = if item == "bytes.text_cons" {
                    t_::apps(t_::c("List.Cons", &[1]), [byte, t_::bound(2), t_::bound(1)])
                } else {
                    t_::app(t_::c("List.Nil", &[1]), byte)
                };
                let p = t_::apps(t_::c("Bytes.remaining", &[]), [xs, t_::bound(0)]);
                let implies = pi(p.clone(), super::holes::shift(&p, 1));
                let id = t_::lam(p, t_::bound(0));
                let proof = t_::apps(
                    t_::c("And.intro", &[]),
                    [implies.clone(), implies, id.clone(), id],
                );
                domains
                    .iter()
                    .rev()
                    .fold(proof, |body, ty| t_::lam(ty.clone(), body))
            }
            (None, Some(item)) if item == "bytes.text_valid" => {
                let width = self.env.pointer_width;
                let xs = t_::text_list(width, t_::bound(0));
                let facts = t_::apps(
                    t_::c("PSigma.snd", &[1, 0]),
                    [
                        t_::list_ty(t_::Elems::ordinary(t_::int_ty(8, false))),
                        t_::text_range(width),
                        t_::bound(0),
                    ],
                );
                let valid = t_::apps(
                    t_::c("And.right", &[]),
                    [t_::text_fits(width, xs.clone()), t_::text_valid(xs), facts],
                );
                t_::lam(t_::text_ty(width), valid)
            }
            // A range proof carries no information beyond the stored
            // value. The prelude proves this once for all such pairs.
            (None, Some(item))
                if matches!(
                    item.as_str(),
                    "bytes.same_u8"
                        | "bytes.same_u16"
                        | "bytes.same_u32"
                        | "bytes.same_u64"
                        | "bytes.same_u128"
                        | "bytes.same_usize"
                        | "bytes.same_i8"
                        | "bytes.same_i16"
                        | "bytes.same_i32"
                        | "bytes.same_i64"
                        | "bytes.same_i128"
                        | "bytes.same_isize"
                        | "bytes.same_f32"
                        | "bytes.same_f64"
                        | "bytes.same_char"
                        | "bytes.same_array"
                        | "bytes.same_slice"
                        | "bytes.same_text"
                ) =>
            {
                let Some(("PSigma", _, args)) = domains.first().and_then(super::trees::spine)
                else {
                    return unsupported(node, "a snapshot equality without its range");
                };
                t_::apps(t_::c("Bytes.same_snapshot", &[]), args.into_iter().cloned())
            }
            (None, Some(item))
                if matches!(item.as_str(), "bytes.elements" | "bytes.element_count") =>
            {
                let [p] = f.params.as_slice() else {
                    return unsupported(node, "an array projection without its parameter");
                };
                let t::Ty::Snap(a) = self.d.ty(self.d_fn_local(node, p.local)?.ty) else {
                    return unsupported(node, "an array projection without a snapshot");
                };
                let t::Ty::Array { elem, len } = self.d.ty(*a) else {
                    return unsupported(node, "an array projection without an array");
                };
                let ty = self.elements(node, *elem)?;
                let n = len_tm(len);
                t_::lam(
                    t_::array_ty(ty.clone(), n.clone()),
                    if item == "bytes.elements" {
                        t_::array_list(ty, n, t_::bound(0))
                    } else {
                        t_::array_length(ty, n, t_::bound(0))
                    },
                )
            }
            // Array, slice, scalar and text snapshots are dependent
            // pairs. Use their declared result type, so the kernel
            // requires the exact length, bound or range at this value.
            (None, Some(item))
                if matches!(
                    item.as_str(),
                    "array.of_snapshots"
                        | "slice.of_snapshots"
                        | "u16.of_nat"
                        | "u32.of_nat"
                        | "u64.of_nat"
                        | "u128.of_nat"
                        | "usize.of_nat"
                        | "char.of_scalar"
                        | "str.of_utf8"
                        | "f32.of_bits"
                        | "f64.of_bits"
                ) =>
            {
                let (Some(("PSigma", _, args)), [value, proof]) =
                    (super::trees::spine(&ret), domains.as_slice())
                else {
                    return unsupported(node, "a snapshot without its value and range proof");
                };
                let contents = t_::apps(
                    t_::c("PSigma.mk", &[1, 0]),
                    args.into_iter()
                        .cloned()
                        .chain([t_::bound(1), t_::bound(0)]),
                );
                t_::lam(value.clone(), t_::lam(proof.clone(), contents))
            }
            // A signed snapshot stores Int.ofBits, with the magnitude
            // bound proved by Int.ofBits_fits. The inverse law used by
            // the reader separately checks that the input code fits.
            (None, Some(item))
                if let Some(width) = signed_snapshot_width(item, self.env.pointer_width) =>
            {
                let (Some(("PSigma", _, args)), [code]) =
                    (super::trees::spine(&ret), domains.as_slice())
                else {
                    return unsupported(node, "a signed snapshot without its code");
                };
                let half = t_::nat(1u128 << (width - 1));
                let value = t_::apps(t_::c("Int.ofBits", &[]), [half.clone(), t_::bound(0)]);
                let proof = t_::apps(t_::c("Int.ofBits_fits", &[]), [half, t_::bound(0)]);
                let contents = t_::apps(
                    t_::c("PSigma.mk", &[1, 0]),
                    args.into_iter().cloned().chain([value, proof]),
                );
                t_::lam(code.clone(), contents)
            }
            (None, Some(item)) if item == "slice.snapshots" => {
                // the element type's snapshot type, before its model
                let [(x, _), ..] = binders.as_slice() else {
                    return unsupported(node, "a slice projection without its element type");
                };
                let e = self.elems(t_::var(x));
                let width = self.env.pointer_width;
                t_::lam(
                    t_::slice_ty(width, e.clone()),
                    t_::slice_list(width, e, t_::bound(0)),
                )
            }
            // The observed representation is opaque. No client gets to
            // unfold the storage of a pointer or the contents of padding.
            (None, Some(item)) if item == "parts.common_storage" => {
                opaque_primitive = true;
                let empty = t_::app(t_::c("List.Nil", &[1]), t_::int_ty(8, false));
                domains
                    .iter()
                    .rev()
                    .fold(empty, |r, a| t_::lam(a.clone(), r))
            }
            // Like layout_size, this is instantiated at the source type.
            // The kernel checks the observation against the union snapshot.
            (None, Some(item)) if item == "parts.common_observe" => {
                let [q] = f.type_params.as_slice() else {
                    return unsupported(node, "a common observation without its source type");
                };
                t_::var(&k::storage_name(&q.name))
            }
            // A primitive relation has no equation and cannot be
            // unfolded. Give the kernel an opaque proposition, never
            // evidence of it. The kernel checks the corresponding call conditions.
            (None, Some(item))
                if matches!(
                    item.as_str(),
                    "parts.common_at"
                        | "parts.coerces"
                        | "parts.takes"
                        | "parts.returns"
                        | "parts.same"
                        | "parts.reinterprets"
                ) =>
            {
                if !states || f.type_params.len() != 2 {
                    return unsupported(node, "a malformed parts relation");
                }
                opaque_primitive = true;
                super::opaque_proposition(&domains)
            }
            (None, Some(item)) => match logic_lang_item(item) {
                Some(name @ "Layout.same_array") => {
                    let [left, right, count] = f.type_params.as_slice() else {
                        return unsupported(node, "two element layouts and a count");
                    };
                    let max = layout::max_size(self.env.pointer_width);
                    t_::apps(
                        t_::c(name, &[]),
                        [
                            c::TmTree::Nat { n: max.to_string() },
                            t_::var(&k::layout_name(&left.name)),
                            t_::var(&k::layout_name(&right.name)),
                            t_::var(&count.name),
                        ],
                    )
                }
                // The checked array law takes the element layout, the count
                // and a proof of representability. Its remaining argument
                // is supplied at the source call.
                Some(name @ ("Layout.array_size" | "Layout.nonempty_array")) => {
                    let [elem, count] = f.type_params.as_slice() else {
                        return unsupported(node, "the array size lemma's type and count");
                    };
                    let max = layout::max_size(self.env.pointer_width);
                    t_::apps(
                        t_::c(name, &[]),
                        [
                            c::TmTree::Nat { n: max.to_string() },
                            t_::var(&k::layout_name(&elem.name)),
                            t_::var(&count.name),
                        ],
                    )
                }
                // a layout at the target's largest size of a value,
                // `isize::MAX` (`mach.value`, layout-bound-by-target)
                Some(
                    name @ ("Layout.size" | "Layout.align" | "Layout.log" | "Layout.count"
                    | "Layout.in_range"),
                ) => {
                    let w = self.env.pointer_width;
                    let max = layout::max_size(w);
                    // of the type's own layout (`mach.value`), not of its
                    // snapshot type
                    let layouts = f.type_params.iter().map(|q| match q.logical {
                        true => layout::logical(w),
                        false => c::TmTree::Var {
                            x: k::layout_name(&q.name),
                        },
                    });
                    t_::apps(
                        t_::app(t_::c(name, &[]), c::TmTree::Nat { n: max.to_string() }),
                        layouts,
                    )
                }
                Some(name) => t_::apps(
                    prelude_constant(name),
                    binders.iter().map(|(x, _)| c::TmTree::Var { x: x.clone() }),
                ),
                None => match super::strategy::declared(item, path, &domains, &ret) {
                    Some(value) => {
                        step = true;
                        value
                    }
                    None => return unsupported(node, "this language item in logic"),
                },
            },
            // Declared in a standard crate with its body still to be
            // written (`mod.std.pending`): an opaque definition, so that a
            // proof sees its type and nothing else. Its value is any value
            // of the type, which no proof can observe.
            (None, None) if !self.env.source_logic.contains_key(path) => {
                pending = true;
                // over the parameters, as a body is: the value is closed
                match self.inhabitant(&ret, 8) {
                    Some(v) => domains.iter().rev().fold(v, |b, d| c::TmTree::Lam {
                        domain: Arc::new(d.clone()),
                        body: Arc::new(b),
                    }),
                    None => {
                        return unsupported(
                            node,
                            "a logic fn still to be written whose result type has no plain value",
                        );
                    }
                }
            }
            (None, None) => return unsupported(node, "a logic fn without a body"),
            (Some(b), _) => {
                let mut scope = new_scope();
                let params: Vec<_> = f.params.iter().map(|q| q.local).collect();
                let lemma = matches!(self.d.ty(f.ret), t::Ty::Proof(_));
                let whole = (!lemma).then(|| whole_matches(self.d, b, &params));
                scope.this = Some(This {
                    path: self.d.path_of(self.d.path).to_string(),
                    params,
                    ret: ret.clone(),
                    locals: locals.clone(),
                    domains: domains.clone(),
                    logical: f.generic.len(),
                    fuel: measure.clone(),
                    generics: binders.iter().map(|(x, _)| x.clone()).collect(),
                    cycle: cycle.cloned().unwrap_or_default(),
                    whole,
                });
                scope.holes = Some(vec![]);
                // A lemma's proof is due at its proposition.
                let proof = matches!(self.d.ty(f.ret), t::Ty::Proof(_));
                // A body that cannot finish is due at the result type too.
                let never = b
                    .tail
                    .as_ref()
                    .is_some_and(|t| matches!(self.d.ty(t.ty), t::Ty::Never));
                // It and the result's openings are stated over the fn's
                // binders. With a measure the body is the functional, under
                // one more for each recursion (`logic.fn.total`).
                let recursions = fuel.as_ref().map_or(0, |fuel| fuel.group.len());
                let under = recursions as u32;
                let expect = (proof || never).then(|| super::holes::shift(&ret, under));
                scope.goal_is_type = never && !proof;
                let lower_body = |expect: Option<&c::TmTree>, s: &mut Scope| {
                    s.openings
                        .extend(return_openings.iter().map(|o| o.shift(under)));
                    s.deciding = states;
                    match &b.tail {
                        Some(tail) => self.logic_stmts(&b.stmts, tail, expect, s),
                        None => self.logic_block(b, s),
                    }
                };
                let lowered = self.under_all(&locals, &mut scope, |s| match recursions {
                    0 => lower_body(expect.as_ref(), s),
                    n => s.under_each(&vec![None; n], |s| lower_body(expect.as_ref(), s)),
                });
                // A lemma whose recursive call is on nothing smaller among
                // its values may recurse on a proof it takes
                // (`logic.fn.total.prop`).
                let mut body = match (lowered, scope.not_smaller) {
                    (Err(_), Some(call)) if proof && measure.is_none() => {
                        let on = self.proof_parameters(&domains);
                        let again = |p: usize| {
                            let mut s = new_scope();
                            s.this = scope.this.take();
                            s.holes = Some(vec![]);
                            let body = self.recurse_on_proof(
                                p,
                                &locals,
                                &domains,
                                &ret,
                                &mut s,
                                &mut |due, s| lower_body(Some(&due), s),
                            );
                            let not_smaller = s.not_smaller;
                            scope = s;
                            Ok((body, not_smaller))
                        };
                        self.first_recursion(call, &on, &locals, again)?
                    }
                    (lowered, _) => lowered?,
                };
                // Record literals and typed lets also carry snapshot shapes.
                // A recursive body's extra binders are inside the parameters.
                body = self.bind_index_names(f, &locals, body, under);
                // A `Nat` body of a fn returning `Int` is that `Int`.
                let body_ty = b.tail.as_ref().map(|t| t.ty).unwrap_or(b.ty);
                if self.sort(node, f.ret).ok() == Some(Sort::Int)
                    && self.sort(node, body_ty).ok() == Some(Sort::Nat)
                {
                    body = t_::int_of_nat(body);
                }
                recursive = scope.recursive;
                holes = scope.holes.take().unwrap_or_default();
                if !scope.proof_sites.is_empty() {
                    proof_sites = Some(scope.proof_sites.into());
                }
                if let Some(fuel) = &fuel {
                    let names: Vec<String> = binders.iter().map(|(x, _)| x.clone()).collect();
                    let taken = super::fuel::rec_domains(fuel, &names);
                    body = taken.into_iter().rfold(body, |b, d| t_::lam(d, b));
                }
                let over = |body: c::TmTree| {
                    domains
                        .iter()
                        .rev()
                        .fold(body, |b, d| t_::lam(d.clone(), b))
                };
                if states {
                    let value = super::deciding::plain(&body);
                    if f.decidable == Some(t::Decidable::Body)
                        || super::deciding::has_evidence(&body)
                    {
                        marked = Some(over(body));
                    }
                    over(value)
                } else {
                    over(body)
                }
            }
        };
        // Over the generic binders: each part closed over all of them at
        // once, and a binder's domain over those before it.
        let mut names: Vec<String> = binders.iter().map(|(x, _)| x.clone()).collect();
        let vars = self.level_binders();
        let close = |mut t: c::TmTree, names: &[String], construct| {
            if !vars.is_empty() {
                self.env.field_levels(&mut t, &vars);
            }
            super::binding::under(t, names)
                .ok_or(())
                .or_else(|_| unsupported(node, construct))
        };
        const BODY: &str = "a generic logic fn with this body";
        let mut ty = close(ty, &names, BODY)?;
        let mut value = close(value, &names, BODY)?;
        let mut marked = match marked {
            Some(m) => Some(close(m, &names, BODY)?),
            None => None,
        };
        if let Some(pair) = &mut adapter {
            const CONTRACT: &str = "a generic restated contract";
            let (t, v) = std::mem::replace(&mut **pair, (t_::c("True", &[]), t_::c("True", &[])));
            **pair = (close(t, &names, CONTRACT)?, close(v, &names, CONTRACT)?);
        }
        let mut found = vec![];
        for p in proofs.found {
            const SIGNATURE: &str = "a generic logic fn with this signature";
            found.push(super::holes::SignatureProof {
                ty: close(p.ty, &names, SIGNATURE)?,
                value: close(p.value, &names, SIGNATURE)?,
                ..p
            });
        }
        for (_, domain) in binders.iter().rev() {
            names.pop();
            let domain = close(domain.clone(), &names, BODY)?;
            let lam = |body| c::TmTree::Lam {
                domain: Arc::new(domain.clone()),
                body: Arc::new(body),
            };
            if let Some(pair) = &mut adapter {
                let (t, v) =
                    std::mem::replace(&mut **pair, (t_::c("True", &[]), t_::c("True", &[])));
                **pair = (pi(domain.clone(), t), lam(v));
            }
            if let Some(m) = &mut marked {
                let body = std::mem::replace(m, t_::c("True", &[]));
                *m = lam(body);
            }
            let over = |p: super::holes::SignatureProof| super::holes::SignatureProof {
                ty: pi(domain.clone(), p.ty),
                value: lam(p.value),
                ..p
            };
            found = found.into_iter().map(over).collect();
            value = lam(value);
            ty = pi(domain, ty);
        }
        // All usable fields are bound by this point. A remaining
        // reference to a field of Self would require the very witness
        // being constructed (possibly through another default).
        if let Some(m) = default
            && self.env.interfaces[&m.r#trait]
                .members
                .iter()
                .any(|(name, _)| {
                    let field = field_var(name);
                    value.any_var(&|x| x == field)
                })
        {
            return Err(super::Unsupported {
                node,
                file: None,
                construct: "a circular logical default".into(),
                diagnostic: Some(super::SourceError {
                    file: self.d.file,
                    code: crate::codes::PROOF_NOT_FOUND.0,
                    message: super::SourceMessage::Plain(
                        "this logical default depends on its own witness",
                    ),
                    help: "Establish the law independently of the default being defined.".into(),
                }),
                internal: false,
            });
        }
        let large = self.env.large(&ty);
        let mut parameters: Vec<String> = binders.iter().map(|(x, _)| x.clone()).collect();
        for x in &locals {
            parameters.push(self.d_fn_local(node, *x)?.name);
        }
        let opaque = step
            || opaque_primitive
            || pending
            || !own
                && self
                    .env
                    .source_logic
                    .contains_key(self.d.path_of(self.d.path));
        let proof = |p: super::holes::SignatureProof| {
            let over = binders.len() + p.arity;
            let def = super::LogicDef {
                proof_sites: None,
                adapter: None,
                derived: None,
                marked: None,
                ty: SharedTm::packed(p.ty),
                value: SharedTm::packed(p.value),
                holes: vec![p.hole],
                signature: vec![],
                fuel: None,
                elided: false,
                constant: false,
                opaque,
                parameters: parameters.iter().take(over).cloned().collect(),
                recursive: false,
                level: 0,
            };
            (p.name, def)
        };
        Ok(super::LogicDef {
            proof_sites,
            adapter,
            derived: derived.map(Box::new),
            marked: marked.map(Box::new),
            ty: SharedTm::packed(ty),
            value: SharedTm::packed(value),
            holes,
            signature: found.into_iter().map(proof).collect(),
            fuel,
            elided: with_body && f.body.is_none() && !step,
            constant: f.attrs.constant,
            opaque,
            parameters,
            recursive,
            level: if matches!(self.d.ty(f.ret), t::Ty::Proof(_)) {
                0
            } else if f.type_params.iter().all(|q| q.r#const) && !large {
                1
            } else {
                2
            },
        })
    }

    /// A closed value of the logical type `ty`, for the opaque body of a
    /// logic fn still to be written (`mod.std.pending`): `True` for a
    /// proposition, `0`, `false`, a constant function, or the first
    /// constructor of a logical struct or enum without parameters whose
    /// fields all have one. `None` for a proof's type or anything else.
    fn inhabitant(&self, ty: &c::TmTree, depth: u32) -> Option<c::TmTree> {
        use c::TmTree as T;
        let depth = depth.checked_sub(1)?;
        match ty {
            T::Sort {
                u: proverb_core::proof_kernel::Level::Num(0),
            } => Some(t_::c("True", &[])),
            T::Pi { domain, body } => Some(T::Lam {
                domain: domain.clone(),
                body: Arc::new(self.inhabitant(body, depth)?),
            }),
            T::Const { name, .. } => match name.as_str() {
                "Nat" => Some(T::Nat { n: "0".into() }),
                "Bool" => Some(t_::c("Bool.false", &[])),
                "Int" => Some(t_::app(t_::c("Int.ofNat", &[]), T::Nat { n: "0".into() })),
                _ => {
                    let adt = self
                        .env
                        .logical_adts
                        .values()
                        .find(|a| a.name == *name && a.params.is_empty())?;
                    adt.ctors.iter().find_map(|(ctor, fields)| {
                        let values = fields
                            .iter()
                            .map(|(_, f)| self.inhabitant(f, depth))
                            .collect::<Option<Vec<_>>>()?;
                        Some(t_::apps(t_::c(&format!("{name}.{ctor}"), &[]), values))
                    })
                }
            },
            _ => None,
        }
    }

    /// `t`, a term under the binders of `locals` and `depth` more, with
    /// each of `locals` that a term still names, as the index terms of a
    /// snapshot's proof fields do (`Self::snapshot_shape`), read as its
    /// binder.
    fn bind_index_names(
        &self,
        f: &t::FnDecl,
        locals: &[t::LocalId],
        t: c::TmTree,
        depth: u32,
    ) -> c::TmTree {
        if locals.is_empty() {
            return t;
        }
        let names: Vec<(String, u32)> = locals
            .iter()
            .rev()
            .zip(0..)
            .map(|(x, i)| (super::local_name(f, x.0 as usize), i))
            .collect();
        if t.any_var(&|x| names.iter().any(|(y, _)| y == x)) {
            t.bind_names(&names, depth)
        } else {
            t
        }
    }

    /// The body of a lemma that recurses on a proof, by the first of its
    /// parameters `on` that every recursive call is smaller at, each tried
    /// by `lower`.
    fn first_recursion(
        &self,
        call: t::NodeId,
        on: &[usize],
        locals: &[t::LocalId],
        mut lower: impl FnMut(usize) -> R<(R<c::TmTree>, Option<t::NodeId>)>,
    ) -> R<c::TmTree> {
        let mut not_smaller = None;
        for &p in on {
            match lower(p)? {
                (Err(_), Some(node)) => {
                    not_smaller.get_or_insert((p, node));
                }
                (body, _) => return body,
            }
        }
        let Some((p, node)) = not_smaller else {
            return unsupported(call, "a recursive call that is not structural");
        };
        let name = self.d_fn_local(node, locals[p])?.name;
        Err(super::Unsupported {
            node,
            file: None,
            construct: "a recursive call that is not structural".into(),
            diagnostic: Some(super::SourceError {
                file: self.d.file,
                code: crate::codes::PROOF_NOT_FOUND.0,
                message: super::SourceMessage::Text(
                    format!("this recursive call is not on a smaller part of `{name}`").into(),
                ),
                help: format!(
                    "Take `{name}` apart with a `match`, name the proof of the part that states the same proposition, and pass that name."
                ),
            }),
            internal: false,
        })
    }

    pub(super) fn under_all<T>(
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

    pub(super) fn d_fn_local(&self, node: t::NodeId, x: t::LocalId) -> R<t::LocalDecl> {
        match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => match f.locals.get(x.0 as usize) {
                Some(l) => Ok(l.clone()),
                None => unsupported(node, "a binder this declaration does not declare"),
            },
            t::DeclKind::Prop(p) => match p.locals.get(x.0 as usize) {
                Some(l) => Ok(l.clone()),
                None => unsupported(node, "a binder this declaration does not declare"),
            },
            t::DeclKind::Struct(s) => match s.locals.get(x.0 as usize) {
                Some(l) => Ok(l.clone()),
                None => unsupported(node, "a binder this declaration does not declare"),
            },
            _ => unsupported(node, "a quantifier outside a function"),
        }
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
        let deciding = std::mem::take(&mut s.deciding);
        // Proofs inhabit a proposition (Sort 0). Retain that proposition
        // as the domain of Eq so Core checks both operands against it.
        // In particular, two proofs need not prove the same proposition.
        if matches!(op, O::Eq | O::StrictEq | O::Ne | O::StrictNe)
            && let [left, right] = args
            && matches!(self.d.ty(left.ty), t::Ty::Proof(_))
            && matches!(self.d.ty(right.ty), t::Ty::Proof(_))
        {
            let a = self.term(left, s)?;
            let prop = self.proof_type(left, &a, s)?;
            let b = self.term(right, s)?;
            let eq = t_::apps(t_::c("Eq", &[0]), [prop, a, b]);
            return Ok(if matches!(op, O::Ne | O::StrictNe) {
                t_::not_prop(eq)
            } else {
                eq
            });
        }
        // A constructor inferred from logical fields alone may have
        // lost the carrier: Some(x) at Nat, beside ModelOf<Option<u32>>.
        // Instantiate it at the other operand's structural model so its
        // snapshot parameters agree too. Core still checks every field.
        let instantiate = |value: &t::Expr, ctor: &t::Expr| {
            let carrier = self.concrete_model(value.ty)?;
            let t::Ty::Adt { path, .. } = self.d.ty(carrier) else {
                return None;
            };
            let t::Ty::Adt { path: other, .. } = self.d.ty(ctor.ty) else {
                return None;
            };
            let name = self.d.path_of(*path);
            (path == other
                && matches!(ctor.kind, t::ExprKind::Variant { .. })
                && self.env.models.contains_key(name)
                && !self.env.own_models.contains_key(name))
            .then(|| t::Expr {
                ty: value.ty,
                ..ctor.clone()
            })
        };
        let pair = match args {
            [a, b] if matches!(op, O::Eq | O::StrictEq | O::Ne | O::StrictNe) => instantiate(a, b)
                .map(|rhs| [a.clone(), rhs])
                .or_else(|| instantiate(b, a).map(|lhs| [lhs, b.clone()])),
            _ => None,
        };
        let args = pair.as_ref().map_or(args, |pair| &pair[..]);
        let sorts = args
            .iter()
            .map(|a| self.model_sort(a.node, a.ty))
            .collect::<R<Vec<_>>>()?;
        // The sort the operands meet at: `Int` when one of them is.
        let common = if sorts.contains(&Sort::Int) {
            Sort::Int
        } else {
            *sorts.first().unwrap_or(&Sort::Prop)
        };
        let at = |s: &mut Scope, i: usize, to: Sort| -> R<c::TmTree> {
            s.deciding = deciding && sorts[i] == Sort::Prop;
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
                c::TmTree::App { f, a: n } => match Arc::unwrap_or_clone(f) {
                    c::TmTree::App { a: p, .. } => {
                        (Arc::unwrap_or_clone(p), Arc::unwrap_or_clone(n))
                    }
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
            O::SnapshotValue => {
                let [arg] = args else {
                    return unsupported(node, "a malformed snapshot projection");
                };
                let t::Ty::Snap(inner) = self.d.ty(arg.ty) else {
                    return unsupported(node, "a projection on a non-snapshot");
                };
                if let t::Ty::Float { width } = self.d.ty(*inner) {
                    if let t::Ty::Snap(bits) = self.d.ty(e.ty)
                        && matches!(
                            (width, self.d.ty(*bits)),
                            (32, t::Ty::Int(t::IntTy::U32)) | (64, t::Ty::Int(t::IntTy::U64))
                        )
                    {
                        return self.term(arg, s);
                    }
                    return unsupported(
                        node,
                        "a floating snapshot requires its matching unsigned word",
                    );
                }
                let t::Ty::Int(i) = self.d.ty(*inner) else {
                    return unsupported(node, "a projection on a non-integer snapshot");
                };
                let (width, signed) = self.int(*i);
                if result != (if signed { Sort::Int } else { Sort::Nat }) {
                    return unsupported(node, "a snapshot projection with the wrong signedness");
                }
                t_::int_model_of(width, signed, self.term(arg, s)?)
            }
            O::PointerWidth => {
                if !args.is_empty() || result != Sort::Nat {
                    return unsupported(node, "a malformed pointer width");
                }
                if let Some(e) = &s.width_predecessor {
                    t_::app(t_::c("Nat.succ", &[]), e.clone())
                } else {
                    t_::nat(u128::from(self.env.pointer_width))
                }
            }
            O::Add | O::Mul => {
                let (a, b) = two(s, result)?;
                match arithmetic(op, result, a, b) {
                    Some(t) => t,
                    None => return unsupported(node, "arithmetic of this type"),
                }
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
            O::Div | O::Rem => {
                let (a, b) = two(s, result)?;
                match arithmetic(op, result, a, b) {
                    Some(t) => t,
                    None => return unsupported(node, "arithmetic of this type"),
                }
            }
            O::Lt | O::Le | O::Gt | O::Ge => {
                let (a, b) = two(s, common)?;
                let (a, b) = if matches!(op, O::Gt | O::Ge) {
                    (b, a)
                } else {
                    (a, b)
                };
                let strict = matches!(op, O::Lt | O::Gt);
                match ordered(common, strict, a, b) {
                    Some(p) => p,
                    None => return unsupported(node, "an order on this type"),
                }
            }
            O::Eq | O::StrictEq | O::Ne | O::StrictNe => {
                // `==` of pointers compares their addresses, and pointers at
                // one address can still belong to different allocations
                // (`gen.std.pointer`): it must not be read as `===`
                if matches!(op, O::Eq | O::Ne)
                    && matches!(common, Sort::Other(ty) if matches!(self.d.ty(ty), t::Ty::Ptr(_)))
                {
                    return unsupported(node, "a comparison of pointers' addresses in a proof");
                }
                // IEEE equality has different rules for zeros and NaNs.
                // Only strict equality tests equality of the models.
                if matches!(op, O::Eq | O::Ne)
                    && matches!(common, Sort::Other(ty) if matches!(self.d.ty(ty), t::Ty::Float { .. }))
                {
                    return unsupported(node, "IEEE equality in a proof");
                }
                let (a, b) = two(s, common)?;
                let ty = match common {
                    Sort::Other(ty) => self.logical_type(node, ty)?,
                    s => sort_type(s),
                };
                let p = self.equal(ty, a, b);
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
                if args.len() != 2 {
                    return unsupported(node, "an operator with this many operands");
                }
                let a = at(s, 0, Sort::Prop)?;
                let before = s.proofs();
                let b = at(s, 1, Sort::Prop)?;
                let name = if op == O::And { "And" } else { "Or" };
                if s.asked == before.asked {
                    t_::apps(t_::c(name, &[]), [a, b])
                } else {
                    s.drop_proofs_after(before);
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
            O::BitAnd | O::BitOr | O::BitXor => {
                let (a, b) = two(s, result)?;
                match arithmetic(op, result, a, b) {
                    Some(t) => t,
                    None => return unsupported(node, "a bit operation of this type"),
                }
            }
            O::Shl | O::Shr => {
                if args.len() != 2 || sorts[1] != Sort::Nat {
                    return unsupported(node, "a shift with this count");
                }
                let (a, n) = (at(s, 0, result)?, at(s, 1, Sort::Nat)?);
                match arithmetic(op, result, a, n) {
                    Some(t) => t,
                    None => return unsupported(node, "a shift of this type"),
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

/// The logical variables of the run-time type variable `a`
/// (`Kernel.typeVarContext`): its snapshot type, model type, model function,
/// layout and exact types.
pub(super) fn type_vars(a: &str) -> [String; 8] {
    let [exact, snap, of_model, argument] = ExactAs::ALL.map(|x| x.name(a));
    [
        a.to_string(),
        k::model_name(a),
        k::model_fn_name(a),
        k::layout_name(a),
        exact,
        snap,
        of_model,
        argument,
    ]
}

/// The logical variables of the const parameter `a`
/// (`Kernel.constVarContext`): its number, and the proof that it fits
/// `usize`.
pub(super) fn const_vars(a: &str) -> [String; 2] {
    [a.to_string(), k::fits_var(a)]
}

/// [`const_vars`] as binders, at the pointer width `w`.
fn const_var_binders(w: u32, a: &str) -> [(String, c::TmTree); 2] {
    let [number, fits] = const_vars(a);
    let fit = t_::fits_usize(w, t_::var(&number));
    [(number, t_::c("Nat", &[])), (fits, fit)]
}

/// What the const argument `n` gives those variables
/// (`Kernel.constVarTerms`), at the pointer width `w`.
pub(super) fn const_terms(w: u32, n: &c::Len) -> [c::TmTree; 2] {
    match n {
        c::Len::Lit { n } => [t_::nat(u128::from(*n)), t_::const_fits(w, *n)],
        c::Len::Param { name } => const_vars(name).map(|x| t_::var(&x)),
    }
}

/// [`type_vars`] as binders, each with its type at the pointer width `w`.
pub(super) fn type_var_binders(w: u32, a: &str) -> [(String, c::TmTree); 8] {
    let var = |x: &str| c::TmTree::Var { x: x.to_string() };
    let sort = c::TmTree::Sort { u: 1.into() };
    let [
        snapshot,
        model,
        reader,
        layout,
        exact,
        snap,
        of_model,
        argument,
    ] = type_vars(a);
    let read = pi(var(&snapshot), var(&model));
    let of_types = pi(sort.clone(), t_::c("ExactType", &[]));
    [
        (snapshot, sort.clone()),
        (model, sort),
        (reader, read),
        (layout, layout::layout_type(w)),
        (exact, of_types.clone()),
        (snap, of_types.clone()),
        (of_model, of_types.clone()),
        (argument, of_types),
    ]
}

/// The type of a trait's interface a default's variable is of.
#[derive(Clone, Copy)]
enum DefaultVar<'a> {
    Receiver,
    /// The trait's type parameter, by its position.
    Argument(usize),
    /// The associated type, by its name.
    Assoc(&'a str),
}

/// The model and snapshot of an associated type can have different
/// levels. A default takes its model from the interface, and its snapshot
/// after the fields that the default may call.
pub(super) fn default_slots(
    env: &super::Env,
    iface: &super::Interface,
    member: &str,
) -> Vec<(usize, String)> {
    let positions = env.adt_slots(&iface.name);
    let mut slots: Vec<_> = positions
        .iter()
        .map(|&i| (i, iface.params[i].clone()))
        .collect();
    let Some(at) = iface.members.iter().position(|(n, _)| n == member) else {
        return slots;
    };
    for (j, (_, i, x, _)) in default_vars(env, iface).into_iter().enumerate() {
        if i == 0
            && positions
                .iter()
                .any(|&p| iface.params[p] == k::model_name(&x))
        {
            slots.push((iface.params.len() + at + j, x));
        }
    }
    slots
}

/// Snapshot, model, reader and layout are available at every level.
/// A marked type cannot supply any of the exact types, including the
/// forms of its snapshot and model. Defaults and witnesses must agree.
fn type_var_count(marked: bool) -> usize {
    if marked { 4 } else { 4 + ExactAs::ALL.len() }
}

/// The variables a trait's logical default takes after its interface's
/// parameters and the fields before it: those of [`type_var_binders`], for
/// `Self`, each parameter of the trait and each associated type, that the
/// interface does not have. A default may pass `Self` to a generic logic
/// fn, whose run-time type parameters are all of them. Each comes with the
/// type it is of and its place in [`type_var_binders`].
fn default_vars<'a>(
    env: &super::Env,
    iface: &'a super::Interface,
) -> Vec<(DefaultVar<'a>, usize, String, c::TmTree)> {
    let types = iface.params.len() - iface.supers.len() - iface.assocs.len();
    let assocs = iface.assocs.iter().map(|n| DefaultVar::Assoc(n));
    let of = std::iter::once(DefaultVar::Receiver)
        .chain((0..types - 1).map(DefaultVar::Argument))
        .chain(assocs);
    let mut out = vec![];
    let w = env.pointer_width;
    let marked = env.adt_slots(&iface.name);
    for (position, (of, model)) in of.zip(&iface.params).enumerate() {
        // the interface's hidden types are not the trait's own
        if matches!(of, DefaultVar::Assoc(n) if n.starts_with('$')) {
            continue;
        }
        let Some(a) = model.strip_suffix(&k::model_name("")) else {
            continue;
        };
        let count = type_var_count(marked.contains(&position));
        for (i, (x, ty)) in type_var_binders(w, a).into_iter().take(count).enumerate() {
            if !iface.params.contains(&x) {
                out.push((of, i, x, ty));
            }
        }
    }
    out
}

fn signed_snapshot_width(item: &str, pointer_width: u32) -> Option<u32> {
    Some(match item {
        "i8.of_bits" => 8,
        "i16.of_bits" => 16,
        "i32.of_bits" => 32,
        "i64.of_bits" => 64,
        "i128.of_bits" => 128,
        "isize.of_bits" => pointer_width,
        _ => return None,
    })
}

fn prelude_constant(name: &str) -> c::TmTree {
    t_::c(
        name,
        if name == "funext" {
            &[1, 1]
        } else if name.starts_with("List.") {
            &[1]
        } else {
            &[]
        },
    )
}

/// The prelude definition a logical language item is (`attr(Lang)`): the
/// logic fns std declares with an elided body.
pub(super) fn logic_lang_item(item: &str) -> Option<&'static str> {
    Some(match item {
        "pow2" => "pow2",
        "shl" => "shl",
        "shr" => "shr",
        "int.to_nat" => "Int.toNat",
        "nat.pred" => "Nat.pred",
        "list.length" => "List.length",
        "list.read" => "List.get",
        "list.replicate" => "List.replicate",
        "list.modify" => "List.modify",
        "list.take" => "List.take",
        "list.drop" => "List.drop",
        "list.splice" => "List.splice",
        "int.to_bits" => "Int.toBits",
        "int.of_bits" => "Int.ofBits",
        "int.signed_bytes" => "Int.signed_bytes",
        "int.bytes_signed" => "Int.bytes_signed",
        // of a type's layout (`mach.value`)
        "mem.base" => "Ptr.base",
        "layout.size" => "Layout.size",
        "layout.align" => "Layout.align",
        "layout.log" => "Layout.log",
        "layout.count" => "Layout.count",
        "layout.fits" => "Layout.in_range",
        "layout.same_array" => "Layout.same_array",
        "layout.array_size" => "Layout.array_size",
        "layout.nonempty_array" => "Layout.nonempty_array",
        "bytes.octet" => "Bytes.octet",
        // function extensionality (`logic.funext`)
        "funext" => "funext",
        _ => return None,
    })
}

/// `a < b`, or `a <= b` unless `strict`, on a sort of numbers.
fn ordered(sort: Sort, strict: bool, a: c::TmTree, b: c::TmTree) -> Option<c::TmTree> {
    Some(match (sort, strict) {
        (Sort::Nat, true) => t_::nat_lt(a, b),
        (Sort::Nat, false) => t_::nat_le(a, b),
        (Sort::Int, true) => t_::nat_op("Int.lt", a, b),
        (Sort::Int, false) => t_::nat_op("Int.le", a, b),
        _ => return None,
    })
}

/// `a op b` on two `Nat`s or two `Int`s, `sort` theirs and the result's, or a
/// shift of `a` by the `Nat` `b`. None for a `-` of `Nat`s, whose result is an
/// `Int`, and where logic has no such operation.
pub(super) fn arithmetic(
    op: t::LogicOp,
    sort: Sort,
    a: c::TmTree,
    b: c::TmTree,
) -> Option<c::TmTree> {
    use t::LogicOp as O;
    // The count is a `Nat`: `a << n` is `a * 2^n`, `a >> n` the floor of
    // `a / 2^n`, `2^n` by the prelude's `pow2`, as the core states a shift's
    // result with it.
    let b = match (op, sort) {
        (O::Shl, Sort::Int) => t_::app(t_::c("Int.ofNat", &[]), t_::pow2_of(b)),
        (O::Shl | O::Shr, _) => t_::pow2_of(b),
        _ => b,
    };
    let name = match (op, sort) {
        (O::Add, Sort::Nat) => "Nat.add",
        (O::Add, Sort::Int) => "Int.add",
        (O::Sub, Sort::Int) => "Int.sub",
        (O::Mul | O::Shl, Sort::Nat) => "Nat.mul",
        (O::Mul | O::Shl, Sort::Int) => "Int.mul",
        // `Nat` division is the prelude's, total (`n / 0` is `0`); `Int`
        // division rounds toward zero and the remainder has the dividend's
        // sign (`ops.int.div`).
        (O::Div | O::Shr, Sort::Nat) => "Nat.div",
        (O::Rem, Sort::Nat) => "Nat.mod",
        (O::Div, Sort::Int) => "Int.tdiv",
        (O::Rem, Sort::Int) => "Int.tmod",
        (O::Shr, Sort::Int) => "Int.fdivNat",
        // On `Nat` the kernel's own; on `Int` the prelude's, on the infinite
        // two's complement bits (`ops.trait.logic`).
        (O::BitAnd, Sort::Nat) => "Nat.land",
        (O::BitOr, Sort::Nat) => "Nat.lor",
        (O::BitXor, Sort::Nat) => "Nat.xor",
        (O::BitAnd, Sort::Int) => "Int.land",
        (O::BitOr, Sort::Int) => "Int.lor",
        (O::BitXor, Sort::Int) => "Int.xor",
        _ => return None,
    };
    Some(t_::nat_op(name, a, b))
}

/// What the run-time comparison `op` of two numbers states of their models
/// `a` and `b` (`ops.match.named`).
pub(super) fn compared(op: t::PrimOp, sort: Sort, a: c::TmTree, b: c::TmTree) -> Option<c::TmTree> {
    use t::PrimOp as P;
    if !matches!(sort, Sort::Nat | Sort::Int) {
        return None;
    }
    match op {
        P::Eq => Some(t_::eq(sort_type(sort), a, b)),
        P::Ne => Some(t_::not_prop(t_::eq(sort_type(sort), a, b))),
        P::Lt | P::Le => ordered(sort, op == P::Lt, a, b),
        P::Gt | P::Ge => ordered(sort, op == P::Gt, b, a),
        _ => None,
    }
}

pub(super) fn sort_type(s: Sort) -> c::TmTree {
    match s {
        Sort::Nat => t_::c("Nat", &[]),
        Sort::Int => t_::c("Int", &[]),
        Sort::Bool => t_::c("Bool", &[]),
        Sort::Prop => c::TmTree::Sort { u: 0.into() },
        Sort::Other(_) => unreachable!("a logical struct or enum is named by its path"),
    }
}

impl super::LogicalAdt {
    pub(super) fn of(name: &str, params: &[t::TyParam]) -> super::LogicalAdt {
        super::LogicalAdt {
            name: name.to_string(),
            params: params.iter().map(|p| p.name.clone()).collect(),
            numbers: super::numbers(params),
            snapshots: BTreeSet::new(),
            proofs: vec![],
            ctors: vec![],
            nested: false,
        }
    }

    /// The model of a runtime struct or enum (`logic.model`). A const
    /// parameter gives it one parameter, a number. A type parameter gives
    /// its model type, after its snapshot type where it is one of
    /// `snapshots`, those that the fields use ([`super::model_params`]).
    pub(super) fn model_of(
        name: &str,
        params: &[t::TyParam],
        snapshots: &BTreeSet<&str>,
    ) -> super::LogicalAdt {
        let taken = |p: &t::TyParam| snapshots.contains(p.name.as_str());
        super::LogicalAdt {
            name: name.to_string(),
            params: params
                .iter()
                .flat_map(|p| {
                    let own = (p.r#const || taken(p)).then(|| p.name.clone());
                    let model = (!p.r#const).then(|| k::model_name(&p.name));
                    own.into_iter().chain(model)
                })
                .collect(),
            numbers: super::numbers(params),
            snapshots: (params.iter().enumerate())
                .filter(|(_, p)| taken(p))
                .map(|(i, _)| i)
                .collect(),
            proofs: vec![],
            ctors: vec![],
            nested: false,
        }
    }

    /// The type itself, over its parameters as variables.
    pub(super) fn whole(&self, env: &super::Env) -> c::TmTree {
        let mut levels = vec![];
        if !env.adt_slots(&self.name).is_empty()
            && let Some(sig) = self
                .name
                .strip_suffix(".model")
                .and_then(|owner| env.type_levels.get(owner))
        {
            for (i, (x, _)) in sig.params.iter().filter(|(_, m)| *m).enumerate() {
                for (j, n) in [x.clone(), k::model_name(x)].iter().enumerate() {
                    if self.params.contains(n) {
                        levels.push(proverb_core::proof_kernel::Level::param((2 * i + j) as u32));
                    }
                }
            }
        }
        t_::apps(
            t_::at_levels(&self.name, levels),
            self.params.iter().map(|p| c::TmTree::Var { x: p.clone() }),
        )
    }

    /// Its parameters with their types: `Nat` for a number, else `Type`.
    pub(super) fn typed_params(&self) -> Vec<(String, c::TmTree)> {
        self.params
            .iter()
            .map(|p| {
                let ty = match self.numbers.contains(p) {
                    true => t_::c("Nat", &[]),
                    false => c::TmTree::Sort { u: 1.into() },
                };
                (p.clone(), ty)
            })
            .collect()
    }
}

/// Which of `models` can be declared, where the ones named in `omitted`
/// are not. Remove leaves first. Only a cycle, an omitted model and the
/// models depending on either can have unresolved fields when the worklist
/// empties. Repeated references contribute one edge and one decrement per
/// occurrence.
fn declarable_models(models: &[&super::LogicalAdt], omitted: &BTreeSet<String>) -> Vec<bool> {
    let index: BTreeMap<_, _> = models
        .iter()
        .enumerate()
        .map(|(i, a)| (a.name.as_str(), i))
        .collect();
    let mut users = vec![vec![]; models.len()];
    let mut pending = vec![0usize; models.len()];
    let mut ready = Vec::new();
    for (i, model) in models.iter().enumerate() {
        // An omitted model waits for a field no model resolves.
        pending[i] += usize::from(omitted.contains(&model.name));
        for (_, fields) in &model.ctors {
            for (_, ty) in fields {
                ty.any_const(&mut |name| {
                    if let Some(&j) = index.get(name) {
                        users[j].push(i);
                        pending[i] += 1;
                    } else if omitted.contains(name) {
                        pending[i] += 1;
                    }
                    false
                });
            }
        }
        if pending[i] == 0 {
            ready.push(i);
        }
    }
    while let Some(i) = ready.pop() {
        for &user in &users[i] {
            pending[user] -= 1;
            if pending[user] == 0 {
                ready.push(user);
            }
        }
    }
    pending.into_iter().map(|n| n == 0).collect()
}

impl super::Env {
    pub(super) fn function_slots(&self, path: &str) -> &[usize] {
        self.type_levels
            .get(super::holes::signature_of(path))
            .map_or(&[], |sig| &sig.function_slots)
    }

    /// Positions of the arguments giving a logical inductive's
    /// level parameters. A constant parameter has no level argument.
    pub(super) fn adt_slots(&self, path: &str) -> Vec<usize> {
        if let Some(owner) = path.strip_suffix(".model")
            && let Some(model) = self.models.get(owner)
            && let Some(sig) = self.type_levels.get(owner)
        {
            return model
                .params
                .iter()
                .enumerate()
                .filter_map(|(j, n)| {
                    sig.params
                        .iter()
                        .any(|(x, m)| *m && (n == x || n == &k::model_name(x)))
                        .then_some(j)
                })
                .collect();
        }
        if matches!(path, "List" | "Asset") {
            return vec![0];
        }
        if path == "Charter.interface" {
            return vec![0];
        }
        if let Some(tr) = path.strip_suffix(".interface") {
            if self.bound.contains_key(tr) {
                return vec![];
            }
            let Some(iface) = self.interfaces.get(tr) else {
                return vec![];
            };
            let Some(sig) = self.type_levels.get(tr) else {
                return vec![];
            };
            // Self also supplies the receiver of every supertrait
            // dictionary. The built-in interfaces require ordinary models.
            let open_self = !sig.builtin
                && !self
                    .supers_of(tr)
                    .iter()
                    .any(|s| self.type_levels.get(*s).is_some_and(|s| s.builtin));
            let mut slots: Vec<_> = sig
                .params
                .iter()
                .enumerate()
                .filter_map(|(i, (_, m))| (*m && (i > 0 || open_self)).then_some(i))
                .collect();
            for (i, n) in iface.assocs.iter().enumerate() {
                let marked = if let Some((s, a)) = super::super_assoc(n) {
                    self.type_levels
                        .get(s)
                        .is_some_and(|t| t.assocs.contains(a))
                } else {
                    sig.assocs.contains(n)
                };
                if marked
                    && !iface
                        .families
                        .contains_key(&iface.params[sig.params.len() + i])
                {
                    slots.push(sig.params.len() + i);
                }
            }
            slots
        } else if !self.logical_adts.contains_key(path) || self.bound.contains_key(path) {
            vec![]
        } else {
            self.type_levels
                .get(path)
                .into_iter()
                .flat_map(|s| &s.params)
                .enumerate()
                .filter_map(|(i, (_, m))| m.then_some(i))
                .collect()
        }
    }

    /// A field's type was read before the enclosing inductive's binders
    /// were closed. At each nested application put in the levels of its
    /// arguments in that same scope, from the inside out.
    pub(super) fn field_levels(
        &self,
        ty: &mut c::TmTree,
        vars: &[(String, proverb_core::proof_kernel::Level)],
    ) {
        if let Some(new) = self.with_field_levels(ty, vars) {
            *ty = new;
        }
    }

    /// Rebuild only the paths to constants whose levels changed. The
    /// arguments of a proof can share large subtrees with its type.
    fn with_field_levels(
        &self,
        ty: &c::TmTree,
        vars: &[(String, proverb_core::proof_kernel::Level)],
    ) -> Option<c::TmTree> {
        use c::TmTree as T;
        use c::tree::Part;
        ty.changed(&mut |t| {
            if !matches!(t, T::App { .. }) {
                return Part::Within;
            }
            let mut args = vec![];
            let mut head = t;
            let mut changed = false;
            while let T::App { f, a } = head {
                let new = self.with_field_levels(a, vars).map(Arc::new);
                changed |= new.is_some();
                args.push(new.unwrap_or_else(|| a.clone()));
                head = f;
            }
            let new_head = if let T::Const { name, levels } = head {
                let mut updated = levels.clone();
                self.field_head(name, &mut updated, &args, vars);
                (&updated != levels).then(|| T::Const {
                    name: name.clone(),
                    levels: updated,
                })
            } else {
                // An applied lambda (e.g. the function in congruence)
                // can itself contain occurrences of the type parameters.
                self.with_field_levels(head, vars)
            };
            if !changed && new_head.is_none() {
                return Part::Is(None);
            }
            let head = new_head.unwrap_or_else(|| head.clone());
            let applied = |f, a| T::App { f: Arc::new(f), a };
            Part::Is(Some(args.into_iter().rev().fold(head, applied)))
        })
    }

    /// Arguments are in reverse order, from the outermost application.
    fn field_head(
        &self,
        name: &str,
        levels: &mut Vec<proverb_core::proof_kernel::Level>,
        args: &[Arc<c::TmTree>],
        vars: &[(String, proverb_core::proof_kernel::Level)],
    ) {
        use c::TmTree as T;
        use proverb_core::proof_kernel::Level;
        let path = eliminates(name)
            .or_else(|| {
                name.rsplit_once('.').and_then(|(owner, ctor)| {
                    // Constructors take the levels of their parent,
                    // including named enum alternatives such as List.Cons.
                    (ctor == "mk"
                        || !levels.is_empty() && levels.len() == self.adt_slots(owner).len())
                    .then_some(owner)
                })
            })
            .unwrap_or(name);
        if matches!(name, "PSigma" | "PSigma.mk" | "PSigma.fst" | "PSigma.snd")
            && let [a, b] = levels.as_mut_slice()
            && let [.., family, carrier] = args
        {
            if *a != 0.into() {
                *a = self.level_under(carrier, vars);
            }
            if *b != 0.into()
                && let T::Lam { body, .. } = &**family
            {
                *b = self.level_under(body, vars);
            }
            return;
        }
        if name == "Eq.rec"
            && let (Some(carrier), Some(level)) = (args.last(), levels.last_mut())
        {
            *level = self.level_under(carrier, vars);
        }
        let at_slot = |slot: usize, i: Option<usize>, levels: &[Level]| {
            let Some(a) = i.and_then(|i| args.iter().rev().nth(i)) else {
                return Level::Num(1);
            };
            // A closed telescope inside an unfolding already
            // carries its instantiation. Its de Bruijn variables
            // are outside the named environment used here.
            match (&**a, levels.get(slot)) {
                (T::Bound { .. }, Some(level)) => level.clone(),
                _ => self.level_under(a, vars),
            }
        };
        if let Some(slots) = self.size_constant_slots(name) {
            let new = slots.into_iter().enumerate();
            *levels = new.map(|(j, i)| at_slot(j, i, levels)).collect();
            return;
        }
        let slots = if eliminates(name).is_none() && name.starts_with("List.") {
            vec![0]
        } else if name == "funext" {
            vec![0, 1]
        } else if name == "Eq"
            || name == "Eq.refl"
            || (name == "False.elim" && levels.first() != Some(&0.into()))
        {
            vec![0]
        } else {
            match self.function_slots(name) {
                [] => self.adt_slots(path),
                slots => slots.to_vec(),
            }
        };
        if !slots.is_empty() {
            let motive = if Eliminator::read(name).is_some_and(|(_, by)| by.has_level(name)) {
                let mut result = levels.last().cloned();
                if result != Some(0.into())
                    && let Some(c::TmTree::Lam { body, .. }) = args
                        .iter()
                        .rev()
                        .find_map(|v| matches!(&**v, c::TmTree::Lam { .. }).then_some(&**v))
                {
                    result = Some(self.level_under(body, vars));
                }
                result
            } else {
                None
            };
            *levels = slots
                .into_iter()
                .filter(|i| *i < args.len())
                .enumerate()
                .map(|(slot, i)| at_slot(slot, Some(i), levels))
                .chain(motive)
                .collect();
        }
    }

    /// The type, its constructors and its recursor all take the
    /// declaration's levels. The motive is last on the recursor.
    pub(super) fn adt_levels(
        &self,
        path: &str,
        args: &[c::TmTree],
    ) -> Vec<proverb_core::proof_kernel::Level> {
        self.adt_slots(path)
            .into_iter()
            .filter_map(|i| args.get(i))
            .map(|t| self.level_of(t))
            .collect()
    }

    fn adt_const(
        &self,
        path: &str,
        name: &str,
        args: &[c::TmTree],
        motive: Option<u32>,
    ) -> c::TmTree {
        let mut levels = self.adt_levels(path, args);
        levels.extend(motive.map(proverb_core::proof_kernel::Level::from));
        t_::at_levels(name, levels)
    }

    pub(super) fn large(&self, ty: &c::TmTree) -> bool {
        self.large_over(ty, &[])
    }

    /// The sort of a type of logical values.
    pub(super) fn level_of(&self, ty: &c::TmTree) -> proverb_core::proof_kernel::Level {
        self.level_under(ty, &[])
    }

    fn shape_level(
        &self,
        shape: &c::ShapeTree,
        vars: &[(String, proverb_core::proof_kernel::Level)],
    ) -> proverb_core::proof_kernel::Level {
        use proverb_core::proof_kernel::Level;
        match shape {
            c::ShapeTree::Proof { .. } => Level::Num(0),
            c::ShapeTree::Scalar { r#type } => self.level_under(r#type, vars),
            c::ShapeTree::Record { fields, .. } => fields
                .iter()
                .fold(Level::Num(1), |u, (_, s)| u.join(self.shape_level(s, vars))),
            c::ShapeTree::Named { name, args } => {
                let base = self.snapshot_level(name);
                let Some(shape) = self.snap_shapes.get(name) else {
                    return Level::Num(base);
                };
                let Some((ps, _)) = self.core_params(name) else {
                    return Level::Num(base);
                };
                let names = self.runtime_level_names(ps);
                shape
                    .params
                    .iter()
                    .zip(args)
                    .filter(|(n, _)| names.contains(n))
                    .fold(Level::Num(base), |u, (_, t)| {
                        u.join(self.level_under(t, vars))
                    })
            }
        }
    }

    /// The universe of the snapshot type of `name` at ordinary arguments: 2
    /// where it holds a record of typed memory.
    pub(super) fn snapshot_level(&self, name: &str) -> u32 {
        let record = self.type_levels.get(name).is_some_and(|sig| sig.record);
        1 + u32::from(record)
    }

    pub(super) fn level_under(
        &self,
        ty: &c::TmTree,
        vars: &[(String, proverb_core::proof_kernel::Level)],
    ) -> proverb_core::proof_kernel::Level {
        use proverb_core::proof_kernel::Level;
        match ty {
            c::TmTree::ShapeTy { s } => self.shape_level(s, vars),
            c::TmTree::Var { x } => vars
                .iter()
                .find(|(v, _)| v == x)
                .map_or(Level::Num(1), |(_, u)| u.clone()),
            c::TmTree::Sort { u } => match u {
                Level::Num(n) if *n < u32::MAX => Level::Num(n + 1),
                _ => Level::Succ {
                    u: Box::new(u.clone()),
                },
            },
            c::TmTree::Pi { domain, body } => {
                let u = self.level_under(body, vars);
                if u == Level::Num(0) {
                    u
                } else {
                    self.level_under(domain, vars).join(u)
                }
            }
            c::TmTree::Const { name, levels } => {
                if name == "PSigma" {
                    return levels.iter().cloned().fold(Level::Num(1), Level::join);
                }
                if name.ends_with(".interface") && !levels.is_empty() {
                    return levels.iter().cloned().reduce(Level::join).unwrap();
                }
                if name == "List"
                    && let [u] = levels.as_slice()
                {
                    return u.clone();
                }
                let base = Level::Num(
                    if self.large_types.contains(name)
                        || name
                            .strip_suffix(".model")
                            .and_then(|x| self.type_levels.get(x))
                            .is_some_and(|sig| sig.record)
                    {
                        2
                    } else {
                        1
                    },
                );
                let Some(sig) = self
                    .type_levels
                    .get(name.strip_suffix(".model").unwrap_or(name))
                else {
                    return base;
                };
                if let Some(owner) = name.strip_suffix(".model")
                    && let Some(model) = self.models.get(owner)
                {
                    // A model can store both a snapshot and a model of a
                    // single parameter. The slots follow the actual binders.
                    return self
                        .adt_slots(name)
                        .into_iter()
                        .zip(levels)
                        .filter(|(pos, _)| {
                            let n = &model.params[*pos];
                            sig.params.iter().enumerate().any(|(i, (x, _))| {
                                sig.fields.contains(&i) && (n == x || n == &k::model_name(x))
                            })
                        })
                        .fold(base, |u, (_, v)| u.join(v.clone()));
                }
                // Only marked arguments have a slot. Only stored
                // arguments can raise the level of the result.
                sig.params
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, marked))| *marked)
                    .zip(levels)
                    .filter(|((i, _), _)| sig.fields.contains(i))
                    .fold(base, |u, (_, v)| u.join(v.clone()))
            }
            c::TmTree::App { f, .. } => self.level_under(f, vars),
            _ => Level::Num(1),
        }
    }

    /// [`Env::large`] under variables of which `carriers` are large types.
    fn large_over(&self, ty: &c::TmTree, carriers: &[&str]) -> bool {
        use proverb_core::proof_kernel::Level;
        let vars: Vec<_> = (carriers.iter())
            .map(|x| (x.to_string(), Level::Num(2)))
            .collect();
        matches!(self.level_under(ty, &vars), Level::Num(2..))
    }

    pub(super) fn classify_records(&mut self, ds: &[&t::TypedDecl]) {
        for d in ds {
            if d.lang.as_deref() == Some("typed.record") {
                self.large_types.insert(d.path_of(d.path).to_string());
            }
        }
        if self.large_types.is_empty() {
            return;
        }
        // Classify before caching any field types, independent of declaration order.
        loop {
            let before = self.large_types.len();
            for d in ds {
                let path = d.path_of(d.path);
                if self.large_types.contains(path) {
                    continue;
                }
                if let Some(Ok(ctors)) = Types::new(self, d).logical_ctors()
                    && ctors
                        .iter()
                        .any(|(_, fs)| fs.iter().any(|(_, ty)| self.large(ty)))
                {
                    self.large_types.insert(path.to_string());
                }
            }
            if self.large_types.len() == before {
                break;
            }
        }
    }
}

impl super::Env {
    /// Give each logical struct and enum among `decls` its constructors.
    /// Return those with a field whose type does not lower yet.
    pub(super) fn lower_logical<'a>(
        &mut self,
        decls: Vec<&'a t::TypedDecl>,
    ) -> Vec<&'a t::TypedDecl> {
        let mut lowered = vec![];
        let mut rest = vec![];
        for &d in &decls {
            match Types::new(self, d).logical_ctors() {
                Some(Ok(ctors)) => lowered.push((d.path_of(d.path), ctors)),
                Some(Err(_)) => rest.push(d),
                None => {}
            }
        }
        for (path, ctors) in lowered {
            if let Some(adt) = self.logical_adts.get_mut(path) {
                adt.ctors = ctors;
            }
        }
        self.find_nested(&decls);
        rest
    }

    /// Say of each logical type of this build whether it is nested
    /// ([`super::LogicalAdt::nested`]), from the constructors known so far.
    fn find_nested(&mut self, decls: &[&t::TypedDecl]) {
        let own = self.logical_adts.own();
        let index: BTreeMap<&str, usize> = own.keys().map(String::as_str).zip(0..).collect();
        let proofs: BTreeMap<_, _> = decls
            .iter()
            .filter_map(|&d| {
                let name = d.path_of(d.path);
                let adt = own.get(name)?;
                (!adt.proofs.is_empty()).then(|| (index[name], d))
            })
            .collect();
        let mut inside = vec![];
        let uses: Vec<Vec<usize>> = (own.values().zip(0..))
            .map(|(a, i)| {
                let mut uses = BTreeSet::new();
                for (_, ty) in a.ctors.iter().flat_map(|(_, fields)| fields) {
                    ty.any_const(&mut |name| {
                        uses.extend(index.get(name));
                        false
                    });
                    if !a.is_itself(ty) && ty.any_const(&mut |name| name == a.name) {
                        inside.push(i);
                    }
                }
                uses.into_iter().collect()
            })
            .collect();
        proverb_work::graph::components(&uses, |group| {
            if group.len() > 1 {
                inside.extend(group);
            }
            // Lowering a proof now succeeds even when it names a recursive
            // field. Keep the offending group for sees_declared to diagnose
            // before the kernel sees the constructor (types.logical.recursive.contents).
            for i in group {
                if let Some(d) = proofs.get(i)
                    && super::no_snapshot::proof_about(d, &|name| {
                        index.get(name).is_some_and(|j| group.contains(j))
                    })
                {
                    let names = index
                        .iter()
                        .filter(|(_, j)| group.contains(j))
                        .map(|(name, _)| name.to_string())
                        .collect();
                    self.unnamed.insert(d.path_of(d.path).to_owned(), names);
                }
            }
        });
        let names: BTreeSet<String> = (own.keys().zip(0..))
            .filter(|(_, i)| inside.contains(i))
            .map(|(name, _)| name.clone())
            .collect();
        for name in &names {
            if let Some(a) = self.logical_adts.get_mut(name) {
                a.nested = true;
            }
        }
    }

    /// The models of runtime structs and enums (`logic.model`): each
    /// declaration's constructors over its fields' models, and an
    /// inductive type for each. A declaration keeps none when a field's
    /// type has none or its model does not lower, when its model is
    /// recursive (through any other models), or when the kernel type does
    /// not lower.
    pub(super) fn declare_models(
        &mut self,
        st: &mut proverb_store::terms::Store,
        aggregates: &[&t::TypedDecl],
    ) {
        // Collect before mutating the environment so that every field
        // sees the same set of model declarations. Only the aggregate
        // owns its model, even when a function has the same name.
        let mut owners = vec![];
        // The models no declaration keeps, by name. The constructors below
        // are lowered while all are still listed, so they may name one.
        let mut omitted = BTreeSet::new();
        let mut unlisted = vec![];
        for &d in aggregates {
            let tys = Types::new(self, d);
            let Some(ctors) = tys.model_ctors() else {
                continue;
            };
            let path = d.path_of(d.path);
            if self.models.contains_key(path) {
                match ctors {
                    Ok(cs) => owners.push((path, d, cs)),
                    Err(_) => unlisted.push(path),
                }
            }
        }
        for path in unlisted {
            omitted.extend(self.models.remove(path).map(|a| a.name));
        }
        for (path, _, cs) in &mut owners {
            self.models.get_mut(*path).unwrap().ctors = std::mem::take(cs);
        }
        let inductives = loop {
            // A checked prefix cannot name this client's models. Its nodes
            // therefore cannot participate in any new cycle.
            let models: Vec<_> = owners
                .iter()
                .map(|(path, _, _)| &self.models[*path])
                .collect();
            let mut keep = declarable_models(&models, &omitted).into_iter();
            owners.retain(|(path, _, _)| {
                let kept = keep.next().expect("one answer for each model");
                if !kept {
                    omitted.extend(self.models.remove(*path).map(|a| a.name));
                }
                kept
            });
            let mut inductives = vec![];
            let mut unlowered = vec![];
            for (path, d, _) in &owners {
                let a = &self.models[*path];
                let tys = Types::new(self, d);
                match tys.inductive_over(st, &a.name, &a.typed_params(), a.ctors.clone()) {
                    Ok(i) => inductives.push(i),
                    Err(_) => unlowered.push(a.name.clone()),
                }
            }
            // The models that name one of these go with it.
            if unlowered.is_empty() {
                break inductives;
            }
            omitted.extend(unlowered);
        };
        self.model_inductives.extend(inductives);
    }
}

impl Types<'_> {
    /// The constructors of the declaration if it is a logical struct or
    /// enum: `mk` for a struct, else each variant, with its fields' types.
    pub(super) fn logical_ctors(&self) -> Option<R<Vec<super::LogicalCtor>>> {
        if self.d.lang.as_deref() == Some("typed.record") {
            // The private seal hides which type the record is of (`mach.type`)
            // and a snapshot of it. The other fields are visible.
            return Some(Ok(vec![(
                "mk".into(),
                vec![
                    ("$exact".into(), t_::c("ExactType", &[])),
                    ("$type".into(), c::TmTree::Sort { u: 1.into() }),
                    ("$snapshot".into(), t_::var(&field_var("$type"))),
                    ("copyable".into(), t_::bool_ty()),
                    ("width".into(), t_::c("Nat", &[])),
                    ("steps".into(), t_::bool_ty()),
                ],
            )]));
        }
        let ctors: Vec<(&str, &[t::FieldDecl])> = match &self.d.kind {
            t::DeclKind::Struct(s) if s.logical => vec![("mk", &s.fields[..])],
            t::DeclKind::Enum(e) if e.logical => e
                .variants
                .iter()
                .map(|(v, fs)| (v.as_str(), &fs[..]))
                .collect(),
            _ => return None,
        };
        if let t::DeclKind::Struct(st) = &self.d.kind
            && st
                .fields
                .iter()
                .any(|f| matches!(self.d.ty(f.ty), t::Ty::Proof(_)))
        {
            let names: Vec<_> = st.locals.iter().map(|l| field_var(&l.name)).collect();
            let logical: Vec<_> = (0..names.len()).map(|i| t::LocalId(i as u32)).collect();
            let mut scope = Scope::new(&logical, &[], &names);
            let fields = st
                .fields
                .iter()
                .map(|f| {
                    let ty = self.entry_type(self.d.node, f.ty, &mut scope)?;
                    Ok((f.name.clone(), ty))
                })
                .collect::<R<Vec<_>>>();
            return Some(fields.map(|fields| vec![("mk".into(), fields)]));
        }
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
        let foreign = matches!(&self.d.kind, t::DeclKind::Struct(s) if s.foreign_object);
        let node = self.d.node;
        Some(
            ctors
                .into_iter()
                .map(|(ctor, fs)| {
                    // a proof field has no model (`logic.model`)
                    let mut fields = fs
                        .iter()
                        .filter(|f| !t::is_evidence(&self.d.tys, f.ty))
                        .map(|f| Ok((f.name.clone(), self.model_type(node, f.ty)?)))
                        .collect::<R<Vec<_>>>()?;
                    // what the declaration of a foreign object leaves out
                    // is a part of its model too
                    if foreign {
                        fields.push((c::FOREIGN_REST.to_string(), t_::c("Nat", &[])));
                    }
                    Ok((ctor.to_string(), fields))
                })
                .collect(),
        )
    }

    /// The type of the model of a value of `ty` (`logic.model`): an
    /// integer's is `Nat` or `Int`, a `bool`'s `Bool`, a runtime struct's
    /// or enum's its model at the arguments' models, a type parameter's
    /// the parameter, and a logical type's itself.
    pub(super) fn model_type(&self, node: t::NodeId, ty: t::TyId) -> R<c::TmTree> {
        match self.d.ty(ty) {
            t::Ty::Int(i) => Ok(t_::c(if self.int(*i).1 { "Int" } else { "Nat" }, &[])),
            t::Ty::Bool => Ok(t_::c("Bool", &[])),
            t::Ty::Char => Ok(t_::c("Nat", &[])),
            t::Ty::Float { width } => Ok(t_::int_ty(*width, false)),
            // as Core models it (`Kernel::model_of_ty`)
            t::Ty::Tuple(ts) if ts.is_empty() => Ok(t_::unit_ty()),
            // the list of the elements' models (`Kernel::model_of_ty`)
            t::Ty::Str => Ok(t_::list_ty(t_::Elems::ordinary(t_::c("Nat", &[])))),
            t::Ty::Array { elem, .. } | t::Ty::Slice(elem) => {
                let model = self.model_type(node, *elem)?;
                Ok(t_::list_ty(self.elems(model)))
            }
            // a pointer has no model, so its snapshot type (`Kernel::model_of_ty`)
            t::Ty::Ptr(_) => self.snapshot_type(node, ty),
            t::Ty::Static(u) => self.model_type(node, *u),
            _ => self.logical_type(node, ty),
        }
    }

    /// The own model type of the struct `path` at `args`: its model type
    /// with each type parameter's snapshot and model variables replaced
    /// by the argument's (`Kernel.modelOfTy`).
    fn own_model_type(&self, node: t::NodeId, path: &str, args: &[t::TyId]) -> R<c::TmTree> {
        let own = &self.env.own_models[path];
        let Some(d) = declared(&self.env.adts.0, path) else {
            return unsupported(node, "a struct's own model before its declaration");
        };
        let mut sigma = vec![];
        for (q, a) in d.type_params.iter().zip(args) {
            let vars = match q.r#const {
                true => const_vars(&q.name).to_vec(),
                false => type_vars(&q.name).to_vec(),
            };
            // most models are about no records
            let exact = vars.iter().skip(4).any(|x| own.ty.any_var(&|y| x == y));
            let used = match exact {
                true => Used::All,
                false => Used::Values,
            };
            sigma.extend(vars.into_iter().zip(self.arg_terms(node, *a, used)?));
        }
        Ok(own.ty.subst(&sigma))
    }

    /// The terms of a bound's associated type that the caller's own
    /// bound leaves open, from the term its dictionary passes for it: a
    /// run-time parameter's model variable or a logic fn's parameter.
    fn assoc_terms_of_bound(&self, node: t::NodeId, u: c::TmTree) -> R<[c::TmTree; 8]> {
        let var = |x: String| c::TmTree::Var { x };
        let c::TmTree::Var { x } = &u else {
            return unsupported(node, "a bound fixing an associated type a call leaves open");
        };
        if let Some(a) = x.strip_suffix("::model") {
            return Ok(type_vars(a).map(var));
        }
        let id = c::TmTree::Lam {
            domain: Arc::new(u.clone()),
            body: Arc::new(c::TmTree::Bound { i: 0 }),
        };
        let [exact, snap, of_model, argument] = self.exact_of_logic(node, &u);
        let layout = layout::logical(self.env.pointer_width);
        Ok([u.clone(), u, id, layout, exact, snap, of_model, argument])
    }

    /// Refuses a type whose model may still come (`Env::awaited`), which
    /// would be taken for a type without one.
    fn model_made(&self, node: t::NodeId, ty: t::TyId) -> R<()> {
        match self.d.ty(ty) {
            t::Ty::Adt { path, args, .. } => {
                if self.env.awaited.contains(self.d.path_of(*path)) {
                    return unsupported(node, "a type before its model is made");
                }
                args.iter().try_for_each(|a| self.model_made(node, *a))
            }
            t::Ty::Tuple(ts) => ts.iter().try_for_each(|a| self.model_made(node, *a)),
            t::Ty::Array { elem: u, .. }
            | t::Ty::Slice(u)
            | t::Ty::Ptr(u)
            | t::Ty::Static(u)
            | t::Ty::Snap(u) => self.model_made(node, *u),
            _ => Ok(()),
        }
    }

    /// What the argument `a` gives its parameter's logical variables, up to
    /// the last that `used` takes: a type argument's terms
    /// ([`Self::type_arg_terms`]), a const argument's two ([`const_terms`]).
    pub(super) fn arg_terms(&self, node: t::NodeId, a: t::TyId, used: Used) -> R<Vec<c::TmTree>> {
        if let t::Ty::Const(n) = self.d.ty(a) {
            return Ok(const_terms(self.env.pointer_width, &core_len(n)).to_vec());
        }
        let mut terms = self.type_arg_values(node, a)?.to_vec();
        if used.exact() > 0 {
            terms.extend(self.exact_types(node, a).into_iter().take(used.exact()));
        }
        if used == Used::Storage {
            let observe = self.storage_term(node, a, &terms[0])?;
            terms.push(observe);
        }
        Ok(terms)
    }

    // An opaque field does not hide the fields beside it. Keep the
    // observation of those bytes opaque, as for a whole unknown arm.
    fn field_bytes(&self, decl: &t::EnumDecl, ty: t::TyId, value: c::TmTree) -> Option<c::TmTree> {
        if let Some(bytes) = self.payload_bytes(decl, ty, value.clone()) {
            return Some(bytes);
        }
        let args = self.arg_terms(self.d.node, ty, Used::Storage).ok()?;
        let len = t_::app(
            t_::c("foundation::mem::layout_size", &[]),
            self.layout(self.d.node, ty).ok()?,
        );
        let unknown = t_::apps(t_::c("foundation::mem::common_bytes", &[]), args);
        Some(t_::apps(unknown, [value, t_::nat(0), len]))
    }

    fn payload_bytes(
        &self,
        decl: &t::EnumDecl,
        ty: t::TyId,
        value: c::TmTree,
    ) -> Option<c::TmTree> {
        let pointer = match self.d.ty(ty) {
            t::Ty::Ptr(u) => Some((self.env.ptr_addr.as_ref()?, *u)),
            t::Ty::Adt { path, args, .. }
                if self.d.path_of(*path) == "foundation::option::Option"
                    && let [p] = args.as_slice()
                    && let t::Ty::Ptr(u) = self.d.ty(*p) =>
            {
                Some((self.env.option_addr.as_ref()?, *u))
            }
            _ => None,
        };
        Some(if let Some((addr, target)) = pointer {
            let used = super::used_params::Known::of_fn(self.env, addr, 0);
            let args = used.taken(self.arg_terms(self.d.node, target, used).ok()?);
            let method = t_::apps(t_::c(addr, &[]), args);
            // A logical method receives the model. In particular a
            // snapshot of Option is a distinct inductive type.
            let receiver = self.model_of(self.d.node, ty, value).ok()?;
            let address = t_::app(method, receiver);
            let width = t_::app(
                t_::c("foundation::mem::layout_size", &[]),
                self.layout(self.d.node, ty).ok()?,
            );
            t_::apps(t_::c("foundation::mem::digits", &[]), [address, width])
        } else if let Some(writer) = decl.byte_writers.iter().find(|f| f.types == [ty]) {
            let to_bytes = self.member_fn(self.d.node, writer, None).ok()?;
            t_::app(to_bytes, value)
        } else if let t::Ty::Array { elem, len } = self.d.ty(ty) {
            // A list recursor keeps the term independent of the count.
            let e = self.elements(self.d.node, *elem).ok()?;
            let bytes = t_::list_ty(t_::Elems::ordinary(t_::int_ty(8, false)));
            let input = t_::list_ty(e.clone());
            let xs = t_::array_list(e.clone(), len_tm(len), value);
            let motive = t_::lam(input.clone(), bytes.clone());
            let empty = t_::app(t_::c("List.Nil", &[1]), t_::int_ty(8, false));
            let head = self.payload_bytes(decl, *elem, t_::bound(2))?;
            let concat = t_::apps(
                t_::c("foundation::mem::common_join", &[]),
                [head, t_::bound(0)],
            );
            let step = t_::lam(e.ty.clone(), t_::lam(input, t_::lam(bytes, concat)));
            let rec = t_::at_levels("List.rec", vec![e.level, 1.into()]);
            t_::apps(rec, [e.ty, motive, empty, step, xs])
        } else {
            if let t::Ty::Adt { path, .. } = self.d.ty(ty)
                && let Some(e) = declared(&self.env.adts.1, self.d.path_of(*path))
                && (e.tag.is_some() || (e.union && e.fixed_layout))
            {
                return self.nested_bytes(decl, ty, value, e);
            }
            let (_, fields) = decl.byte_fields.iter().find(|(t, _)| *t == ty)?;
            let nil = || t_::app(t_::c("List.Nil", &[1]), t_::int_ty(8, false));
            let place = |xs, off, item| {
                t_::apps(t_::c("foundation::mem::common_place", &[]), [xs, off, item])
            };
            let mut prefix = nil();
            for field in fields {
                let at = self
                    .with_layout_type(self.d.node, ty, |t, open| {
                        c::layout::offset_of(
                            &mut self.env.layout_declarations(open),
                            t,
                            &field.name,
                        )
                    })
                    .ok()?;
                if at.exceeded {
                    return None;
                }
                let off = at.bytes.map(t_::nat).unwrap_or_else(|| {
                    t_::apps(
                        t_::c("Layout.size", &[]),
                        [
                            t_::nat(c::layout::max_size(self.env.pointer_width)),
                            at.layout,
                        ],
                    )
                });
                let member = c::TmTree::Field {
                    t: Arc::new(value.clone()),
                    f: field.name.clone(),
                };
                let item = self.field_bytes(decl, field.ty, member)?;
                prefix = place(prefix, off, item);
            }
            let len = t_::app(
                t_::c("foundation::mem::layout_size", &[]),
                self.layout(self.d.node, ty).ok()?,
            );
            place(prefix, len, nil())
        })
    }

    /// Within an enum only its tag is shared. Within another union
    /// use its own active variant, even when this variant's tag is
    /// stored only in logic. Padding rounds each element to its stride.
    fn nested_bytes(
        &self,
        decl: &t::EnumDecl,
        ty: t::TyId,
        value: c::TmTree,
        e: &c::EnumDecl,
    ) -> Option<c::TmTree> {
        let shape = self.snapshot_shape(self.d.node, ty).ok()?;
        let mut arms = Vec::new();
        for (i, (variant, fields)) in self.env.variants_of(&shape)?.iter().enumerate() {
            let body = if let Some(c::Ty::Int { width, .. }) = e.tag {
                let bits = if e.tag_values.is_empty() {
                    i as u64
                } else {
                    *e.tag_values.get(i)?
                };
                t_::apps(
                    t_::c("foundation::mem::digits", &[]),
                    [t_::nat(bits.into()), t_::nat((width / 8).into())],
                )
            } else {
                if !e.union || fields.len() != 1 {
                    return None;
                }
                let (_, data) = decl.byte_fields.iter().find(|(t, _)| *t == ty)?;
                let payload = data.iter().find(|f| &f.name == variant)?;
                self.field_bytes(decl, payload.ty, t_::bound(1))?
            };
            arms.push(self.shape_arm(&shape, &value, variant, fields, body));
        }
        let elem = t_::int_ty(8, false);
        let prefix = self.shape_cases(
            shape,
            value,
            t_::list_ty(t_::Elems::ordinary(elem.clone())),
            1.into(),
            arms,
        );
        let len = t_::app(
            t_::c("foundation::mem::layout_size", &[]),
            self.layout(self.d.node, ty).ok()?,
        );
        let nil = t_::app(t_::c("List.Nil", &[1]), elem);
        Some(t_::apps(
            t_::c("foundation::mem::common_place", &[]),
            [prefix, len, nil],
        ))
    }

    /// A match on the snapshot, in the same form as an explicit
    /// match in logic. The equality in a branch binds one variable
    /// after the payload. There is no match in the erased program.
    pub(super) fn union_observation(&self, decl: &t::EnumDecl) -> Option<c::TmTree> {
        let name = self.d.path_of(self.d.path);
        let params = &self.env.snap_shapes.get(name)?.params;
        let shape = c::ShapeTree::Named {
            name: name.to_string(),
            args: params.iter().map(|x| t_::var(x)).collect(),
        };
        let whole = shape_type(shape.clone());
        let bytes = t_::list_ty(t_::Elems::ordinary(t_::int_ty(8, false)));
        let scrut = t_::bound(2);
        let mut known = false;
        let mut arms = vec![];
        for ((variant, fields), (_, source)) in
            self.env.variants_of(&shape)?.iter().zip(&decl.variants)
        {
            // The four outer binders are the opaque fallback, the
            // snapshot, the offset and the length. Each arm introduces
            // all of its payloads followed by the arm equation.
            let body = if let [field] = source.as_slice()
                && fields.len() == 1
                && let Some(value) = self.payload_bytes(decl, field.ty, t_::bound(1))
            {
                known = true;
                t_::apps(
                    t_::c("foundation::mem::part", &[]),
                    [value, t_::bound(3), t_::bound(2)],
                )
            } else {
                t_::bound(4 + fields.len() as u32)
            };
            arms.push(self.shape_arm(&shape, &scrut, variant, fields, body));
        }
        if !known {
            return None;
        }
        let observe = self.shape_cases(shape, scrut, bytes.clone(), 1.into(), arms);
        let nat = t_::c("Nat", &[]);
        Some(t_::lam(
            bytes,
            t_::lam(whole, t_::lam(nat.clone(), t_::lam(nat, observe))),
        ))
    }

    /// The same function as Kernel.storageTerm, substituting the
    /// arguments used by the corresponding snapshot declaration.
    fn storage_term(&self, node: t::NodeId, a: t::TyId, snap: &c::TmTree) -> R<c::TmTree> {
        match self.d.ty(a) {
            t::Ty::Param(x) => return Ok(t_::var(&k::storage_name(x))),
            t::Ty::Adt { path, args, .. } => {
                let name = self.d.path_of(*path);
                if let Some(body) = self.env.observations.get(name) {
                    let (shapes, models) = self.arguments(node, a, args)?;
                    let Some(at) = self.params_at(name, shapes, &models) else {
                        return unsupported(node, "the parameters of a union");
                    };
                    return Ok(body.subst(&at.terms));
                }
            }
            _ => {}
        }
        let nat = t_::c("Nat", &[]);
        let bytes = t_::list_ty(t_::Elems::ordinary(t_::int_ty(8, false)));
        Ok(t_::lam(
            bytes,
            t_::lam(
                snap.clone(),
                t_::lam(nat.clone(), t_::lam(nat, t_::bound(3))),
            ),
        ))
    }

    /// A type argument's snapshot type, model type, model function, layout
    /// and exact types, as Core instantiates a type parameter's variables
    /// (`Kernel.typeVarTerms`). The last four have unknown parts where they are
    /// not known ([`super::exact::known`]): few callees take them.
    pub(super) fn type_arg_terms(&self, node: t::NodeId, a: t::TyId) -> R<[c::TmTree; 8]> {
        if let Some(known) = self
            .arguments
            .and_then(|kept| kept.borrow().get(&a).cloned())
        {
            return Ok(known);
        }
        let [snapshot, model, reader, layout] = self.type_arg_values(node, a)?;
        let [exact, snap, of_model, argument] = self.exact_types(node, a);
        let terms = [
            snapshot, model, reader, layout, exact, snap, of_model, argument,
        ];
        if let Some(kept) = self.arguments {
            kept.borrow_mut().insert(a, terms.clone());
        }
        Ok(terms)
    }

    /// The first four of [`Self::type_arg_terms`]. A logic fn's own type
    /// parameter stands for its model: it is the first three, its function the
    /// identity.
    fn type_arg_values(&self, node: t::NodeId, a: t::TyId) -> R<[c::TmTree; 4]> {
        let var = |x: String| c::TmTree::Var { x };
        if let t::Ty::Param(n) = self.d.ty(a) {
            if self.logic_generic(n) {
                let id = c::TmTree::Lam {
                    domain: Arc::new(var(n.clone())),
                    body: Arc::new(c::TmTree::Bound { i: 0 }),
                };
                return Ok([
                    var(n.clone()),
                    var(n.clone()),
                    id,
                    layout::logical(self.env.pointer_width),
                ]);
            }
            let [snapshot, model, reader, layout, ..] = type_vars(n).map(var);
            return Ok([snapshot, model, reader, layout]);
        }
        self.model_made(node, a)?;
        let snapshot = self.snapshot_type(node, a)?;
        // a run-time parameter's open associated type: the variables
        // Core's scope gives it (`Kernel.scopeContext`). Its model,
        // `ModelOf<T>`, is one variable: a logical type, its own model.
        if let (t::Ty::Assoc { r#trait, args, .. }, c::TmTree::Var { x }) =
            (self.d.ty(a), &snapshot)
            && self.d.path_of(*r#trait) != super::MODEL
            && matches!(args.first().map(|u| self.d.ty(*u)), Some(t::Ty::Param(p)) if !self.logic_generic(p))
        {
            let [snapshot, model, reader, layout, ..] = type_vars(x).map(var);
            return Ok([snapshot, model, reader, layout]);
        }
        let layout = self.layout(node, a)?;
        let model = self
            .model_type(node, a)
            .unwrap_or_else(|_| snapshot.clone());
        // A scalar's function is written as Core writes it
        // (`Kernel::model_fn`). A contract the program states and the same
        // contract read at a call are then one term, which proof search
        // compares as written.
        let scalar = match self.d.ty(a) {
            t::Ty::Int(_) | t::Ty::Bool => true,
            t::Ty::Tuple(ts) => ts.is_empty(),
            _ => false,
        };
        if scalar {
            let shape = c::ShapeTree::Scalar {
                r#type: Arc::new(snapshot.clone()),
            };
            let f = c::TmTree::Lam {
                domain: Arc::new(c::TmTree::ShapeTy { s: Arc::new(shape) }),
                body: Arc::new(c::TmTree::Model {
                    t: Arc::new(c::TmTree::Bound { i: 0 }),
                    r: Arc::new(model.clone()),
                }),
            };
            return Ok([snapshot, model, f, layout]);
        }
        // a logical type is its own model (`types.logical.model`)
        let body = match self.model_of(node, a, c::TmTree::Bound { i: 0 }) {
            Ok(m) => m,
            Err(_) if model == snapshot => c::TmTree::Bound { i: 0 },
            Err(e) => return Err(e),
        };
        let f = c::TmTree::Lam {
            domain: Arc::new(snapshot.clone()),
            body: Arc::new(body),
        };
        Ok([snapshot, model, f, layout])
    }

    /// The layout of the run-time type `a` (`Kernel.layoutTerm`,
    /// `mach.value`), as Core gives it.
    pub(super) fn layout(&self, node: t::NodeId, a: t::TyId) -> R<c::TmTree> {
        self.with_layout_type(node, a, |t, open| self.env.layout(t, open))
    }

    fn with_layout_type<V>(
        &self,
        node: t::NodeId,
        a: t::TyId,
        query: impl FnOnce(&c::Ty, &dyn Fn(&str) -> Option<c::TmTree>) -> Option<V>,
    ) -> R<V> {
        let indexed = RefCell::new(vec![]);
        let t = self.layout_type(node, a, &indexed)?;
        let indexed = indexed.into_inner();
        let var = |x: &str| {
            let at = indexed.iter().find(|(name, _)| name == x);
            Some(at.map_or_else(|| t_::var(&k::layout_name(x)), |(_, layout)| layout.clone()))
        };
        match query(&t, &var) {
            Some(l) => Ok(l),
            None => unsupported(node, "the layout of this type"),
        }
    }

    /// The type `a` as its layout reads it: with no indices, every logical
    /// type as one, a pointer target left out, and an open
    /// associated type as the variable it has in Core's scope
    /// (`Kernel.scopeContext`). One at indices (`gen.assoc`) is a name of
    /// its own, which `indexed` gives the layout of.
    fn layout_type(
        &self,
        node: t::NodeId,
        a: t::TyId,
        indexed: &RefCell<Vec<(String, c::TmTree)>>,
    ) -> R<c::Ty> {
        const LOGICAL: c::Ty = c::Ty::Logical {
            ty: c::LogicalTy::None,
            form: c::Form::Plain,
        };
        let one = |a: t::TyId| self.layout_type(node, a, indexed);
        let all = |ts: &[t::TyId]| ts.iter().map(|&a| one(a)).collect::<R<Vec<_>>>();
        let target = || Box::new(c::Ty::Never);
        Ok(match self.d.ty(a) {
            // Layout.package reads the bound paths and payload layout.
            // As for snapshot_type, retain the package scope while lowering
            // its payload. The layout does not inspect indices or evidence.
            t::Ty::Any { .. } => self.ty(&mut c::new_store(), node, a)?,
            t::Ty::Bound { .. } => return unsupported(node, "a binder outside its trait value"),
            t::Ty::Param(n) if self.logic_generic(n) => LOGICAL,
            t::Ty::Param(n) => c::Ty::Param {
                name: n.clone().into(),
            },
            t::Ty::Assoc { r#trait, .. } if self.d.path_of(*r#trait) == super::MODEL => LOGICAL,
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                let Some(t::Ty::Param(p)) = args.first().map(|u| self.d.ty(*u)) else {
                    return unsupported(node, "the layout of this associated type");
                };
                if self.logic_generic(p) {
                    return Ok(LOGICAL);
                }
                if let Some(u) = self.assoc_binding(p, self.d.path_of(*r#trait), &args[1..], name) {
                    return one(u);
                }
                let tr = self.d.path_of(*r#trait);
                let slot = k::slot_trait(tr, self.bound_index(node, p, tr, &args[1..])?);
                let name = k::assoc_name(p, &slot, name);
                if indices.is_empty() {
                    return Ok(c::Ty::Param { name: name.into() });
                }
                let at = self.index_tms(node, indices)?;
                let layout = t_::apps(t_::var(&k::layout_name(&name)), at);
                let mut indexed = indexed.borrow_mut();
                let name = format!("{name}#{}", indexed.len());
                indexed.push((name.clone(), layout));
                c::Ty::Param { name: name.into() }
            }
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                c::Ty::Int {
                    width,
                    signed,
                    size: false,
                }
            }
            t::Ty::Bool => c::Ty::Bool,
            t::Ty::Char => c::Ty::Char,
            t::Ty::Float { width } => c::Ty::Float { width: *width },
            t::Ty::Str => c::Ty::Str,
            t::Ty::Never => c::Ty::Never,
            t::Ty::Tuple(ts) | t::Ty::Dependent { parts: ts, .. } => c::Ty::tuple(all(ts)?),
            t::Ty::Array { elem, len } => c::Ty::Array {
                elem: Box::new(one(*elem)?),
                len: core_len(len),
            },
            t::Ty::Const(n) => c::Ty::Const { arg: core_len(n) },
            t::Ty::Slice(elem) => c::Ty::Slice {
                elem: Box::new(one(*elem)?),
            },
            // a function's address is as large as any other
            t::Ty::Ptr(_) | t::Ty::FnPtr { .. } | t::Ty::ExternFn { .. } => {
                c::Ty::Ptr { target: target() }
            }
            // whether it has a length is its target's to say
            t::Ty::Static(u) => c::Ty::Static {
                target: Box::new(one(*u)?),
            },
            t::Ty::Adt { path, .. }
                if self.env.logical_adts.contains_key(self.d.path_of(*path)) =>
            {
                LOGICAL
            }
            t::Ty::Adt { path, args, .. } => c::Ty::Named {
                name: self.path(*path),
                args: all(args)?.into(),
                indices: vec![].into(),
                // no layout depends on what meets a bound
                evidence: Default::default(),
            },
            t::Ty::Closure(_) => return unsupported(node, "the layout of a closure"),
            t::Ty::Infer => return unsupported(node, "a type its arguments do not determine"),
            t::Ty::Nat
            | t::Ty::IntLogic
            | t::Ty::Prop
            | t::Ty::Arrow { .. }
            | t::Ty::Proof(_)
            | t::Ty::Snap(_) => LOGICAL,
        })
    }

    /// A logical struct or enum as an inductive type of the kernel
    /// (`core.decl.inductive`): one parameter in `Type` per type parameter,
    /// one constructor `T.c` per variant (`T.mk` for a struct) taking the
    /// parameters, then one argument per field, in order. A const parameter
    /// is a `Nat`.
    pub(super) fn inductive(
        &self,
        st: &mut proverb_store::terms::Store,
        name: &str,
    ) -> R<proverb_core::proof_kernel::Inductive> {
        let ctors = self.logical_ctors().expect("a logical struct or enum")?;
        let params = self.env.logical_adts[name].typed_params();
        self.inductive_over(st, name, &params, ctors)
    }
}

/// An array's length, or a const argument, as Core has it.
pub(super) fn core_len(len: &t::LenKey) -> c::Len {
    match len {
        t::LenKey::Lit(n) => c::Len::Lit { n: *n },
        t::LenKey::Param(x) => c::Len::Param {
            name: x.clone().into(),
        },
    }
}

/// An array's length, or a const argument, as a term (`Kernel.lenTm`).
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
        t::ExprKind::Local(x) => {
            (s.binders.contains(&Some(*x)) && !s.is_component(*x)) || s.logical.contains(x)
        }
        t::ExprKind::Field { base, .. } => logical_place(base, s),
        _ => false,
    }
}

/// Whether `e` is a local or a field path rooted at one.
fn local_place(e: &t::Expr) -> bool {
    match &e.kind {
        t::ExprKind::Local(_) => true,
        t::ExprKind::Field { base, .. } => local_place(base),
        t::ExprKind::Use { place, .. } => local_place(place),
        _ => false,
    }
}

/// A field path rooted at a parameter nothing has written yet, as the
/// checker's content of it: the parameter's variable, projected.
fn entry_field(e: &t::Expr, s: &Scope) -> Option<c::TmTree> {
    match &e.kind {
        t::ExprKind::Local(x) if s.entry.contains(x) => Some(c::TmTree::Var {
            x: s.names[x.0 as usize].clone(),
        }),
        t::ExprKind::Field { base, field } => Some(c::TmTree::Field {
            t: Arc::new(entry_field(base, s)?),
            f: field.clone(),
        }),
        t::ExprKind::Use { place, .. } => entry_field(place, s),
        _ => None,
    }
}

/// The name an index term gives component `index` of the tuple type
/// `depth` tuple types out (`t::ExprKind::Component`).
pub(super) fn component_name(depth: u32, index: u32) -> String {
    format!("$component{depth}.{index}")
}

/// The shape of component `k` of a tuple type: each mention of an earlier
/// component of this tuple, the bound variable of that component (the
/// nearest innermost), and each of a tuple further out, one tuple nearer.
fn component_binders(shape: c::ShapeTree, k: usize) -> c::ShapeTree {
    let before: Vec<(String, u32)> = (0..k)
        .rev()
        .enumerate()
        .map(|(i, j)| (component_name(0, j as u32), i as u32))
        .collect();
    let shape = shape.bind_names(&before, 0);
    let seen = std::cell::RefCell::new(std::collections::BTreeSet::new());
    shape.any_var(&|x| {
        seen.borrow_mut().insert(x.to_string());
        false
    });
    let outer: Vec<(String, c::TmTree)> = seen
        .into_inner()
        .into_iter()
        .filter_map(|x| {
            let (d, j) = x.strip_prefix("$component")?.split_once('.')?;
            let d: u32 = d.parse().ok().filter(|&d| d > 0)?;
            let to = format!("$component{}.{j}", d - 1);
            Some((x, c::TmTree::Var { x: to }))
        })
        .collect();
    shape.subst(&outer)
}

/// Whether two index terms are the same written index: the same local or
/// literal, the same field of the same place (`self.a`), or the same
/// operation or call at the same arguments (`1 << 20`); `None` where
/// the form is one this comparison does not read.
fn same_index(a: &t::Expr, b: &t::Expr) -> Option<bool> {
    use t::ExprKind as K;
    if a.kind == b.kind {
        return Some(true);
    }
    match (&a.kind, &b.kind) {
        (K::Use { place, .. }, _) => same_index(place, b),
        (_, K::Use { place, .. }) => same_index(a, place),
        (K::Model(x), K::Model(y)) => same_index(x, y),
        (K::Local(x), K::Local(y)) => Some(x == y),
        (K::Lit(x), K::Lit(y)) => Some(x == y),
        (K::Field { base: x, field: f }, K::Field { base: y, field: g }) => {
            Some(f == g && same_index(x, y)?)
        }
        (K::Local(_) | K::Lit(_) | K::Field { .. }, K::Local(_) | K::Lit(_) | K::Field { .. }) => {
            Some(false)
        }
        (
            K::Prim {
                op: f, args: xs, ..
            },
            K::Prim {
                op: g, args: ys, ..
            },
        ) if f == g
            && xs.len() == ys.len()
            && xs
                .iter()
                .zip(ys)
                .all(|(x, y)| same_index(x, y) == Some(true)) =>
        {
            Some(true)
        }
        // the same call at the same arguments (`FULL`, `cell_of(a, s)`):
        // the same index; any other pair is left to the proof checker
        (
            K::Call {
                callee: f,
                args: xs,
                ..
            },
            K::Call {
                callee: g,
                args: ys,
                ..
            },
        ) if f.item == g.item
            && f.types == g.types
            && xs.len() == ys.len()
            && xs
                .iter()
                .zip(ys)
                .all(|(x, y)| same_index(x, y) == Some(true)) =>
        {
            Some(true)
        }
        _ => None,
    }
}

/// Component `i` of the tuple `at`.
fn component(at: &c::TmTree, i: usize) -> c::TmTree {
    c::TmTree::Field {
        t: Arc::new(at.clone()),
        f: i.to_string(),
    }
}

/// The types of a tuple's components, from the tuple's own `ty`, where none
/// names a component before it.
fn components(ty: &c::TmTree) -> Option<Vec<c::TmTree>> {
    let c::TmTree::ShapeTy { s } = ty else {
        return None;
    };
    let c::ShapeTree::Record { name, fields } = &**s else {
        return None;
    };
    let part = |(i, (_, s)): (usize, &(String, c::ShapeTree))| {
        super::holes::unshift(&shape_type(s.clone()), i as u32)
    };
    (name == "()").then(|| fields.iter().enumerate().map(part).collect())?
}

/// The model of a scalar snapshot `at` of type `ty`, written as the read it
/// is: the value itself, or the value a number's range proof goes with. A
/// `Model` term reads its subject's shape, which only a variable or a field
/// states, so it does not survive a literal in the subject's place.
fn scalar_model(ty: &c::TmTree, model: &c::TmTree, at: c::TmTree) -> Option<c::TmTree> {
    if ty == model {
        return Some(at);
    }
    match super::trees::spine(ty)? {
        ("PSigma", levels, args) if args.len() == 2 && args[0] == model => Some(t_::apps(
            c::TmTree::Const {
                name: "PSigma.fst".into(),
                levels: levels.to_vec(),
            },
            args.into_iter().cloned().chain([at]),
        )),
        _ => None,
    }
}

#[cfg(test)]
mod model_tests {
    use super::{declarable_models, t_};
    use crate::from_typed::LogicalAdt;
    use std::collections::BTreeSet;

    /// A model is declared unless it reaches a cycle or an omitted model,
    /// whether the omitted one is among the models or not.
    #[test]
    fn declarable_models_agree_with_reachability_for_every_three_node_graph() {
        let names = ["A.model", "B.model", "C.model"];
        for mask in 0..512 {
            let mut reaches = [[false; 3]; 3];
            let mut models = Vec::new();
            for (i, row) in reaches.iter_mut().enumerate() {
                let mut model = LogicalAdt::of(names[i], &[]);
                let mut fields = vec![];
                for (j, edge) in row.iter_mut().enumerate() {
                    *edge = mask & (1 << (3 * i + j)) != 0;
                    if *edge {
                        // Two occurrences under an external constructor.
                        let dep = t_::c(names[j], &[]);
                        let ty = t_::apps(t_::c("Prefix.model", &[]), [dep.clone(), dep]);
                        fields.push((format!("field{j}"), ty));
                    }
                }
                model.ctors.push(("mk".into(), fields));
                models.push(model);
            }
            for k in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        reaches[i][j] |= reaches[i][k] && reaches[k][j];
                    }
                }
            }
            for omitted in 0..8 {
                let gone = |j: usize| omitted & (1 << j) != 0;
                let named = (0..3).filter(|j| gone(*j)).map(|j| names[j].to_owned());
                let named: BTreeSet<String> = named.collect();
                let bad = |j: usize| reaches[j][j] || gone(j);
                let expected: Vec<bool> = (0..3)
                    .map(|i| !bad(i) && !(0..3).any(|j| reaches[i][j] && bad(j)))
                    .collect();
                let listed = declarable_models(&models.iter().collect::<Vec<_>>(), &named);
                assert_eq!(
                    listed, expected,
                    "edges: {mask:09b}, omitted: {omitted:03b}"
                );
                let kept: Vec<usize> = (0..3).filter(|j| !gone(*j)).collect();
                let rest: Vec<_> = kept.iter().map(|&j| &models[j]).collect();
                let expected: Vec<bool> = kept.iter().map(|&j| expected[j]).collect();
                let actual = declarable_models(&rest, &named);
                assert_eq!(
                    actual, expected,
                    "edges: {mask:09b}, removed: {omitted:03b}"
                );
            }
        }
    }
}

#[cfg(test)]
mod proof_slot_tests {
    use super::super::holes;
    use super::*;

    #[test]
    fn opening_twice_separates_requests() {
        let mut scope = Scope::new(&[], &[], &[]);
        scope.holes = Some(vec![]);
        let requests = [0, 1].map(|id| holes::Hole {
            id,
            node: t::NodeId(1),
            callee: "helper".into(),
            below: None,
        });
        for offset in [0, 2] {
            let node = t::NodeId(10 + offset);
            let slots = Types::fresh_proof_slots(node, &mut scope, &requests).unwrap();
            for (i, id) in [offset, offset + 1].into_iter().enumerate() {
                assert_eq!(slots[i], (requests[i].id, id));
                let h = &scope.holes.as_ref().unwrap()[offset as usize + i];
                assert_eq!((h.id, h.node), (id, node));
            }
        }
        let mut body = Scope::in_body(&[], &[], holes::LIMIT);
        assert!(Types::fresh_proof_slots(t::NodeId(2), &mut body, &requests).is_err());
    }
}

/// What the parameters of the struct or enum `name` stand for where the
/// types of its fields are read: each one's shape, and the terms its other
/// variables name (`Types::parameter_terms`).
struct ParamsAt {
    name: String,
    shapes: Vec<(String, c::ShapeTree)>,
    terms: Vec<(String, c::TmTree)>,
}

/// How the model of a field is read where its shape does not say it
/// (`Types::own_part`).
enum OwnPart {
    Reader(c::TmTree),
    Fields(ParamsAt),
}

/// What a struct's field may name of an argument besides its first term, a
/// type's snapshot type or a const argument's number, each where it is known
/// (`Kernel.fieldsAt`).
enum ArgTerms {
    Type(Box<TypeTerms>),
    /// the proof that a const argument fits `usize`
    Const {
        fits: Option<c::TmTree>,
    },
}

/// A type's model type, model function, layout and exact types.
struct TypeTerms {
    model: Option<c::TmTree>,
    reader: Option<c::TmTree>,
    layout: Option<c::TmTree>,
    /// By [`ExactAs::ALL`].
    exact: [Option<c::TmTree>; 4],
    /// What its parameter's bounds stand for, each by the end of its
    /// variable's name ([`k::dict_name`]): a dictionary by its trait, an
    /// associated type's model by the trait and its name.
    dicts: Vec<(String, c::TmTree)>,
}

impl ArgTerms {
    /// Each term by the variable the parameter `q` has for it.
    fn named(&self, q: &str) -> Vec<(String, Option<&c::TmTree>)> {
        match self {
            ArgTerms::Type(of) => {
                let exact = ExactAs::ALL.iter().zip(&of.exact);
                let mut out = vec![
                    (k::model_name(q), of.model.as_ref()),
                    (k::model_fn_name(q), of.reader.as_ref()),
                    (k::layout_name(q), of.layout.as_ref()),
                ];
                out.extend(exact.map(|(x, t)| (x.name(q), t.as_ref())));
                out
            }
            ArgTerms::Const { fits } => vec![(k::fits_var(q), fits.as_ref())],
        }
    }

    /// What the parameter's bounds stand for; a const parameter has none.
    fn dicts(&self) -> &[(String, c::TmTree)] {
        match self {
            ArgTerms::Type(of) => &of.dicts,
            ArgTerms::Const { .. } => &[],
        }
    }
}

/// A const argument's number `n` in a list of arguments' shapes: the term
/// its parameter stands for, as a type parameter stands for a snapshot type.
fn number_shape(n: c::TmTree) -> c::ShapeTree {
    c::ShapeTree::Scalar {
        r#type: Arc::new(n),
    }
}

/// The width and the sign of the machine integer that `s` is the shape of.
fn int_of_shape(s: &c::ShapeTree) -> Option<(u32, bool)> {
    let c::ShapeTree::Scalar { r#type } = s else {
        return None;
    };
    let widths = [8, 16, 32, 64, 128].into_iter();
    let mut all = widths.flat_map(|w| [(w, false), (w, true)]);
    all.find(|&(w, signed)| **r#type == t_::int_ty(w, signed))
}

/// Whether the machine integer of that width and sign holds `n`.
fn int_holds(n: &c::Integer, width: u32, signed: bool) -> bool {
    let bits = width - u32::from(signed);
    let max = u128::MAX >> (128 - bits);
    match n.is_negative() {
        true => signed && n.magnitude() - 1 <= max,
        false => n.magnitude() <= max,
    }
}

/// The case analysis of the binder at level `column`, the snapshot of a
/// value of `ty`, into `result`, at a number of binders, a type in `Sort u`.
struct SnapshotCases<'a> {
    node: t::NodeId,
    ty: t::TyId,
    column: usize,
    result: &'a dyn Fn(usize) -> c::TmTree,
    u: proverb_core::proof_kernel::Level,
}

/// An arm of [`SnapshotCases`]: its constructor, whose fields are `names`,
/// and the level of the binder that holds the model of each, if one does.
struct SnapshotArm<'a> {
    ctor: &'a str,
    names: &'a [String],
    columns: &'a [Option<usize>],
}

/// The pattern that `p`, of a struct or a variant, has for each of the fields
/// `names` of the constructor `ctor`; `None` where it is another one's.
fn ctor_parts<'p>(p: &'p t::Pat, ctor: &str, names: &[String]) -> Option<Vec<Option<&'p t::Pat>>> {
    match &p.kind {
        t::PatKind::Variant { variant, fields } => {
            (variant == ctor).then(|| fields.iter().map(Some).collect())
        }
        t::PatKind::Struct { fields, .. } => {
            let written = |f: &String| fields.iter().find(|(g, _)| g == f).map(|(_, p)| p);
            Some(names.iter().map(written).collect())
        }
        _ => None,
    }
}
