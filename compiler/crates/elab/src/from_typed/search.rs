//! Elaboration's search for the proof of a hole (`elab.hole`). The checker
//! asks it at each hole and checks what it returns where the hole stands,
//! so the search proposes terms and never decides validity itself.
//!
//! Its steps are those of `logic.hole.principle`: nothing has to be told to
//! them, and none proves the goal twice. A fact with two sides is used only
//! where the other facts rule one out ([`ruled_out`]). What a `bool` decides
//! is in [`decisions`] and the steps from one equation to another in
//! [`equations`].
//!
//! Three procedures, in order, then the forms below, reflexivity, the
//! order on `Nat` (`order`) and `And` by its parts:
//!
//! * facts: the newest fact in scope whose type converts to the goal;
//! * reflect: a comparison, or its negation, from a fact that its decider
//!   returned `true` or `false` (`D x y = b`, or `Bool.not (D x y) = b`),
//!   which a branch on a comparison's result knows (`core.check.prim`), by
//!   the decider's `sound` or `refute` lemma; `!(b === v)` on a `bool`
//!   from `b === !v`; and `!!P` from a proof of `P`;
//! * compute: a goal with no free variable that a decider of the prelude
//!   covers is proved by its reflection lemma applied to `Eq.refl true`
//!   (`Nat.ble.sound a b rfl : Nat.le a b`), and its negation by the
//!   decider's refutation at `Eq.refl false`, so the kernel decides it by
//!   computing once, when it checks the term. A goal that is closed and
//!   false gets such a term too: nothing else could prove it, and the
//!   checker rejects it.

use super::{deciders, decisions, equations};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{ShapeView, Terms, View};
use proverb_core::chapter13::tree::apps;
use proverb_store::terms::Store;

// The kernel's questions, asked of trees: each term is put in the store
// first, and the context `l` is the store's as the checker gave it.

/// The proposition `t`, as a logical type of the store.
pub(super) fn prop(st: &mut Store, t: &c::TmTree) -> c::LogicalTy {
    c::LogicalTy::Ty {
        r#type: c::tree::id(st, t),
    }
}

/// The type `t` of a variable, as its entry in the logical context: a
/// snapshot type is entered as its shape, from which the kernel reads the
/// variable's fields.
pub(super) fn entry(st: &mut Store, t: &c::TmTree) -> c::LogicalTy {
    match t {
        c::TmTree::ShapeTy { s } => c::LogicalTy::Snap {
            s: c::tree::shape_id(st, s),
        },
        _ => prop(st, t),
    }
}

/// The proposition of `a`, as a tree, where `a` is one: a defined entry's
/// type is its proposition as well (`core.ctx`).
pub(super) fn prop_of(st: &Store, a: &c::LogicalTy) -> Option<c::TmTree> {
    match a {
        c::LogicalTy::Ty { r#type } => Some(c::tree::tree(st, *r#type)),
        c::LogicalTy::Defined { r#type, .. } => prop_of(st, r#type),
        _ => None,
    }
}

/// [`prop_of`] by its id: a proof's proposition, a defined proof's too
/// (`core.ctx`).
fn prop_id(a: &c::LogicalTy) -> Option<c::Tm> {
    match a {
        c::LogicalTy::Ty { r#type } => Some(*r#type),
        c::LogicalTy::Defined { r#type, .. } => prop_id(r#type),
        _ => None,
    }
}

/// A fact's entry in the scope, no longer a fact there but a proof still,
/// for the terms that mention it.
fn set_aside(st: &mut Store, a: &c::LogicalTy) -> c::LogicalTy {
    match a {
        c::LogicalTy::Ty { r#type } => c::LogicalTy::Snap {
            s: st.shape(ShapeView::Proof { prop: *r#type }),
        },
        c::LogicalTy::Defined { r#type, value } => c::LogicalTy::Defined {
            r#type: std::sync::Arc::new(set_aside(st, r#type)),
            value: *value,
        },
        _ => a.clone(),
    }
}

/// `L |- t : a`.
pub(super) fn has_type(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    a: &c::LogicalTy,
) -> bool {
    let t = c::tree::id(st, t);
    k.has_type(st, l, &t, a)
}

/// `t` and `u` convert under `l`.
pub(super) fn same(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    u: &c::TmTree,
) -> bool {
    if t == u {
        return true;
    }
    let (t, u) = (c::tree::id(st, t), c::tree::id(st, u));
    k.same(st, l, &t, &u)
}

/// The first of `candidates` that converts to `t` under `l`.
pub(super) fn first_same(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    candidates: &[&c::TmTree],
) -> Option<usize> {
    let t = c::tree::id(st, t);
    let ids: Vec<c::Tm> = candidates.iter().map(|u| c::tree::id(st, u)).collect();
    let refs: Vec<&c::Tm> = ids.iter().collect();
    k.first_same(st, l, &t, &refs)
}

/// `t` with its head reduced under `l`, where it reduces.
pub(super) fn reduce_head(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let t = c::tree::id(st, t);
    k.reduce_head(st, l, &t).map(|r| c::tree::tree(st, r))
}

/// [`derive`] at the proposition `t`.
pub(super) fn derive_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    derive(k, st, l, &a)
}

/// [`fact`] at the proposition `t`.
fn fact_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    fact(k, st, l, &a)
}

/// [`solve`] at the proposition `t`.
fn solve_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    solve(k, st, l, &a)
}

/// [`solve_t`] in the scope `inner`, which a step made of `l` by adding
/// facts: what the snapshot equations among those say of the models is
/// known too ([`models_step`]). A step on the goal alone uses [`solve_t`],
/// since the search it is part of takes that step on the facts of `l`.
fn solve_grown(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    inner: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    solve(k, st, inner, &a).or_else(|| models_step(k, st, l, inner, &a))
}

/// Both modes search the same visible facts. At an explicit or automatic
/// linear step for the requested hole, reuse only the cancellation plan.
/// Speculative subgoals and failure diagnostics stay off the store.
#[derive(Clone)]
pub enum ProofSearch {
    FactSearch,
    WithPlans(std::sync::Arc<super::linear::Plans>),
}

impl ProofSearch {
    pub fn with_plans(store: impl super::linear::PlanStore + 'static) -> Self {
        Self::WithPlans(std::sync::Arc::new(super::linear::Plans::new(store)))
    }

    pub fn take_counts(&self) -> (usize, usize) {
        match self {
            Self::FactSearch => (0, 0),
            Self::WithPlans(plans) => plans.take_counts(),
        }
    }

    fn plans(&self) -> Option<&super::linear::Plans> {
        match self {
            Self::FactSearch => None,
            Self::WithPlans(plans) => Some(plans),
        }
    }

    /// The fact whose two cases would each give what [`Self::solution`]
    /// does not find, which the program can split ([`split_needed`]).
    pub(super) fn split_needed(
        &self,
        id: u32,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::TmTree> {
        if super::holes::is_written(id) || super::holes::procedure(id).is_some() {
            return None;
        }
        let goal = prop_of(st, a)?;
        split_needed(k, st, l, &goal)
    }

    pub(super) fn solution(
        &self,
        id: u32,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::TmTree> {
        if super::holes::is_written(id) {
            return written(id, k, st, l, a);
        }
        let plans = self.plans();
        match super::holes::procedure(id) {
            Some(proverb_typed::Procedure::Compute) => {
                let goal = prop_of(st, a)?;
                computed(k, st, &goal)
            }
            Some(proverb_typed::Procedure::Linear) => {
                super::linear::prove_with(k, st, l, &prop_of(st, a)?, plans).ok()
            }
            None => solve_whole(k, st, l, a, plans, &mut None).or_else(|| {
                let goal = prop_of(st, a)?;
                read_known_facts(k, st, l, &goal, plans)
            }),
        }
    }
}

pub(super) const END_FACT: &str = "$end.";

/// The marker fact `{WRITTEN_FACT}{n}.{x}` (a `True`, erased) names the
/// written proof `x` that the hole `n` of [`super::holes::written_proof`] stands
/// for.
pub(super) const WRITTEN_FACT: &str = "$written.";

/// The written proof a marker names, met at `a` along the rewrites in
/// force and nothing else: a proof that does not use it is no proof of
/// what was written.
fn written(
    id: u32,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    let x = written_name(id, l)?.to_string();
    let only: Vec<(String, c::LogicalTy)> = l
        .iter()
        .filter(|(y, _)| *y == x || y.starts_with("$rewrite"))
        .cloned()
        .collect();
    let p = solve_whole(k, st, &only, a, None, &mut None)?;
    occurs(&c::TmTree::Var { x }, &p).then_some(p)
}

/// The proof the hole `id` stands for, by its marker fact.
fn written_name(id: u32, l: &[(String, c::LogicalTy)]) -> Option<&str> {
    let marker = format!("{WRITTEN_FACT}{}.", id % super::holes::LIMIT);
    l.iter().find_map(|(y, _)| y.strip_prefix(&marker))
}

/// What the proof `h` of a `?` says on the path that continues
/// (`ops.try.fact`), and its proof: `h` is what the operand's `branch`
/// gives of the value it returned, the last value bound before `h`, and
/// that value is known there to be `Continue(x)`.
fn continued(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    h: &str,
) -> Option<(c::TmTree, c::TmTree)> {
    let at = l.iter().position(|(x, _)| x == h)?;
    let given = prop_of(st, &l[at].1)?;
    let (branch, _) = l[..at]
        .iter()
        .rev()
        .find(|(x, a)| matches!(a, c::LogicalTy::Snap { .. }) && given.any_var(&|y| y == x))?;
    let e = known_constructors(k, st, l)
        .into_iter()
        .find(|e| matches!(&e.call, c::TmTree::Var { x } if x == branch))?;
    let body = abstract_term(&given, &e.call, 1)?;
    let prop = super::holes::instantiate(&abstract_term(&given, &e.call, 0)?, &e.to);
    let proof = forward(&e.ty, &e.call, &e.to, &e.h, body, c::tree::var(h));
    Some((computed_values(k, st, l, &prop), proof))
}

/// Core retains the entire telescope for checking. Only the elaborator
/// restricts automatic search at a hole. A block exit is a generated True
/// binding, never a source name. Most searches have no exits to apply.
fn visible(l: &[(String, c::LogicalTy)]) -> std::borrow::Cow<'_, [(String, c::LogicalTy)]> {
    let ended: std::collections::BTreeSet<_> = l
        .iter()
        .filter_map(|(x, _)| x.strip_prefix(END_FACT))
        .collect();
    if ended.is_empty() {
        return std::borrow::Cow::Borrowed(l);
    }
    std::borrow::Cow::Owned(
        l.iter()
            .filter(|(x, _)| {
                !x.starts_with(END_FACT)
                    && !ended.contains(x.as_str())
                    && !super::common::found_for(x).is_some_and(|p| ended.contains(p))
            })
            .cloned()
            .collect(),
    )
}

/// The caller consumes an ID, so an explicit linear proof need never
/// be expanded back to a tree after checking.
fn solve_id(
    plans: Option<&super::linear::Plans>,
    id: u32,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Result<c::Tm, Option<super::linear::GaveUp>> {
    // Written proofs also have no procedure, but must never fall through
    // to automatic search for another proof of the same proposition.
    if super::holes::is_written(id) {
        let proof = written(id, k, st, l, a).ok_or(None)?;
        return Ok(c::tree::id(st, &proof));
    }
    if super::holes::procedure(id).is_none()
        && let Some(p) = stored_comparison(k, st, l, a)
    {
        return Ok(p);
    }
    let mut failure = None;
    let proof = match super::holes::procedure(id) {
        Some(proverb_typed::Procedure::Linear) => {
            let goal = prop_of(st, a).ok_or(None)?;
            return super::linear::prove_id(k, st, l, &goal, plans).map_err(Some);
        }
        Some(proverb_typed::Procedure::Compute) => {
            let goal = prop_of(st, a).ok_or(None)?;
            computed(k, st, &goal)
        }
        None => solve_whole(k, st, l, a, plans, &mut failure).or_else(|| {
            let goal = prop_of(st, a)?;
            read_known_facts(k, st, l, &goal, plans)
        }),
    };
    proof.map(|p| c::tree::id(st, &p)).ok_or(failure)
}

impl c::check::Search for ProofSearch {
    fn solve(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::Tm> {
        solve_id(
            self.plans(),
            context.hole?,
            context.kernel,
            st,
            &visible(l),
            a,
        )
        .ok()
    }

    fn solve_or_why(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Result<c::Tm, Option<String>> {
        let Some(id) = context.hole else {
            return Err(None);
        };
        let kernel = context.kernel;
        let l = visible(l);
        let found = solve_id(self.plans(), id, kernel, st, &l, a);
        if found.is_err()
            && let Some(fact) = self.split_needed(id, kernel, st, &l, a)
        {
            return Err(Some(split_advice(&fact, &[])));
        }
        match found {
            Ok(p) => return Ok(p),
            Err(Some(why)) => return Err(Some(why.reason())),
            Err(None) if super::holes::is_written(id) => return Err(None),
            Err(None) => {}
        }
        let goal = prop_of(st, a).ok_or(None)?;
        // Computation or a transformed goal may have failed without
        // running arithmetic on the proposition the user wrote.
        let arithmetic = matches!(&goal, c::TmTree::Pi { body, .. } if **body == konst("False"))
            || matches!(
                spine(&goal),
                Some((
                    "Eq" | "False" | "Int.le" | "Int.lt" | "Nat.le" | "Nat.lt",
                    _,
                    _
                ))
            );
        if !arithmetic {
            return Err(None);
        }
        match super::linear::prove(kernel, st, &l, &goal) {
            Ok(_) => Err(None),
            Err(why) => Err(Some(why.reason())),
        }
    }

    fn complete(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        t: &c::Tm,
        a: &c::LogicalTy,
    ) -> Option<Vec<(u32, c::Tm)>> {
        let t = c::tree::tree(st, *t);
        let l = visible(l);
        // The outermost proof hole has no preceding substitutions and
        // no binders to cross. Keep the same use-site check as proofs().
        if let c::TmTree::LetE { ty, value, body } = &t
            && let c::TmTree::Hole { id } = **value
            && matches!(**body, c::TmTree::Bound { i: 0 })
            && matches!(
                super::holes::procedure(id),
                Some(proverb_typed::Procedure::Linear)
            )
            && ty.holes().is_empty()
        {
            let goal = prop(st, ty);
            let proof = super::linear::prove_id(context.kernel, st, &l, ty, self.plans()).ok()?;
            return context
                .kernel
                .has_type(st, &l, &proof, &goal)
                .then_some(vec![(id, proof)]);
        }
        let fills = complete_holes(self, context.kernel, st, &l, &t, a)?;
        Some(
            fills
                .into_iter()
                .map(|(i, f)| (i, c::tree::id(st, &f)))
                .collect(),
        )
    }

    fn stated(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        value: &c::Tm,
    ) -> Option<(c::Tm, c::Tm)> {
        let l = visible(l);
        match st.tm_view(*value) {
            View::Hole { id } if super::holes::is_written(id) => {
                let (prop, proof) = continued(context.kernel, st, &l, written_name(id, &l)?)?;
                Some((c::tree::id(st, &prop), c::tree::id(st, &proof)))
            }
            View::Hole { .. } => None,
            View::Var { x } => {
                let ty = c::kernel::lookup(l.iter(), st.name(x))?;
                Some((prop_id(ty)?, *value))
            }
            _ => {
                let (prop, sort) = context.kernel.type_of(st, &l, value)?;
                (sort == 0).then_some((prop, *value))
            }
        }
    }

    fn common(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        join: &c::check::CommonJoin<'_>,
    ) -> c::check::Common {
        super::common::common(context.kernel, st, join)
    }
}

/// A term for each hole of `t`, written where a term of type `a` is
/// wanted. A call written at its type (`let x: T = f(..); x`) whose
/// logical arguments are holes finds them by matching `T` with the type
/// wanted (first-order, no unfolding); each proof hole, written at its
/// goal outside any binder, is then the search's at that goal.
fn complete_holes(
    search: &ProofSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    a: &c::LogicalTy,
) -> Option<Vec<(u32, c::TmTree)>> {
    let mut fills: Vec<(u32, c::TmTree)> = vec![];
    let want = prop_of(st, a);
    if let (c::TmTree::LetE { ty, value, body }, Some(want)) = (t, &want)
        && **body == (c::TmTree::Bound { i: 0 })
        && !matches!(**value, c::TmTree::Hole { .. })
    {
        let name = |id: u32| format!("?hole{id}");
        let metas: Vec<u32> = ty.holes().into_iter().map(|(i, _)| i).collect();
        let as_vars: Vec<(u32, c::TmTree)> = metas
            .iter()
            .map(|i| (*i, c::TmTree::Var { x: name(*i) }))
            .collect();
        let pattern = ty.fill(&as_vars);
        let mut solved: Vec<(String, Option<c::TmTree>)> =
            metas.iter().map(|i| (name(*i), None)).collect();
        super::logic::first_order_match(&pattern, want, &mut solved);
        for (i, (_, v)) in metas.iter().zip(solved) {
            fills.push((*i, v?));
        }
    }
    proofs(search, k, st, l, t, 0, &mut fills)?;
    if t.holes()
        .iter()
        .any(|(i, _)| fills.iter().all(|(j, _)| j != i))
    {
        under_binders(search, k, st, l, &t.fill(&fills), &mut fills)?;
    }
    t.holes()
        .iter()
        .all(|(i, _)| fills.iter().any(|(j, _)| j == i))
        .then_some(fills)
}

/// The proof holes of `t` written under binders (a premise of a
/// statement applied in its own proposition, `logic.prop.forall`): each
/// solved where it stands, the binders around it read as named locals
/// ([`super::holes::fill_in`]), and its proof taken from the filled term.
fn under_binders(
    search: &ProofSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    fills: &mut Vec<(u32, c::TmTree)>,
) -> Option<()> {
    let filled = super::holes::fill_with(search, k, st, l, t).ok()?;
    proofs_at(t, &filled, fills)
}

/// The proof `filled` has where `t` has each hole: the walk that filled
/// `t` keeps its shape and puts a hole's proof in place of the hole's
/// `let`, under the same binders, so the proof is the hole's own.
fn proofs_at(t: &c::TmTree, filled: &c::TmTree, fills: &mut Vec<(u32, c::TmTree)>) -> Option<()> {
    use c::TmTree as T;
    match (t, filled) {
        (T::LetE { value, body, .. }, _)
            if matches!(**value, T::Hole { .. }) && **body == (T::Bound { i: 0 }) =>
        {
            let T::Hole { id } = **value else {
                return None;
            };
            fills.push((id, filled.clone()));
            Some(())
        }
        _ if t.holes().is_empty() => Some(()),
        (T::App { f, a }, T::App { f: g, a: b }) => {
            proofs_at(f, g, fills)?;
            proofs_at(a, b, fills)
        }
        (T::Lam { domain, body }, T::Lam { domain: d, body: b })
        | (T::Pi { domain, body }, T::Pi { domain: d, body: b }) => {
            proofs_at(domain, d, fills)?;
            proofs_at(body, b, fills)
        }
        (
            T::LetE { ty, value, body },
            T::LetE {
                ty: u,
                value: v,
                body: b,
            },
        ) => {
            proofs_at(ty, u, fills)?;
            proofs_at(value, v, fills)?;
            proofs_at(body, b, fills)
        }
        (T::Field { t, .. }, T::Field { t: u, .. }) => proofs_at(t, u, fills),
        (T::SetField { t, v, .. }, T::SetField { t: u, v: w, .. }) => {
            proofs_at(t, u, fills)?;
            proofs_at(v, w, fills)
        }
        (T::Record { values, .. }, T::Record { values: vs, .. })
        | (T::Variant { values, .. }, T::Variant { values: vs, .. })
            if values.len() == vs.len() =>
        {
            values
                .iter()
                .zip(vs)
                .try_for_each(|(x, y)| proofs_at(x, y, fills))
        }
        (T::IsBool { t, .. }, T::IsBool { t: u, .. }) => proofs_at(t, u, fills),
        (
            T::Cases { t, r, arms, .. },
            T::Cases {
                t: u,
                r: q,
                arms: bs,
                ..
            },
        ) if arms.len() == bs.len() => {
            proofs_at(t, u, fills)?;
            proofs_at(r, q, fills)?;
            arms.iter()
                .zip(bs)
                .try_for_each(|(x, y)| proofs_at(x, y, fills))
        }
        (T::Model { t, r }, T::Model { t: u, r: q }) => {
            proofs_at(t, u, fills)?;
            proofs_at(r, q, fills)
        }
        _ => None,
    }
}

/// The proof holes of `t` under `depth` binders, each solved at its goal
/// with the holes `fills` already has filled in.
fn proofs(
    search: &ProofSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    depth: u32,
    fills: &mut Vec<(u32, c::TmTree)>,
) -> Option<()> {
    match t {
        c::TmTree::LetE { ty, value, body }
            if matches!(**value, c::TmTree::Hole { .. })
                && **body == (c::TmTree::Bound { i: 0 }) =>
        {
            let c::TmTree::Hole { id } = **value else {
                return None;
            };
            // a hole under a binder is left for [`under_binders`]
            if depth > 0 || fills.iter().any(|(j, _)| *j == id) {
                return Some(());
            }
            let goal = ty.fill(fills);
            proofs(search, k, st, l, &goal, depth, fills)?;
            let goal = goal.fill(fills);
            if !goal.holes().is_empty() {
                return None;
            }
            let goal = prop(st, &goal);
            // what the search proposes is checked before it is taken
            let p = search.solution(id, k, st, l, &goal)?;
            if !has_type(k, st, l, &p, &goal) {
                return None;
            }
            fills.push((id, p));
            Some(())
        }
        c::TmTree::App { f, a } => {
            proofs(search, k, st, l, f, depth, fills)?;
            proofs(search, k, st, l, a, depth, fills)
        }
        c::TmTree::LetE { ty, value, body } => {
            proofs(search, k, st, l, ty, depth, fills)?;
            proofs(search, k, st, l, value, depth, fills)?;
            proofs(search, k, st, l, body, depth + 1, fills)
        }
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            proofs(search, k, st, l, domain, depth, fills)?;
            proofs(search, k, st, l, body, depth + 1, fills)
        }
        _ => Some(()),
    }
}

/// The newest fact in `l` whose type converts to `a`.
fn fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    let Some(goal) = prop_id(a) else {
        return l
            .iter()
            .rev()
            .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(st, l, b, a))
            .map(|(x, _)| c::TmTree::Var { x: x.clone() });
    };
    let known = facts(k, st, l);
    fact_from(k, st, l, goal, &known)
}

fn fact_from(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: c::Tm,
    known: &Facts,
) -> Option<c::TmTree> {
    // The facts in scope, newest first, then the parts of conjunctions,
    // compared with the goal in one pass of the kernel.
    let mut parts = known
        .iter()
        .filter(|(p, _)| !matches!(p, c::TmTree::Var { .. }));
    // Materialize only the selected witness. In particular a miss
    // never has to clone any of the projection or reflection proofs.
    let mut premises = l
        .iter()
        .rev()
        .filter_map(|(name, ty)| Some((name, prop_id(ty)?)));
    let mut props: Vec<_> = premises.clone().map(|(_, id)| id).collect();
    let direct = props.len();
    props.extend(parts.clone().map(|(_, ty)| c::tree::id(st, ty)));
    let refs: Vec<_> = props.iter().collect();
    let i = k.first_same(st, l, &goal, &refs)?;
    if i < direct {
        Some(c::tree::var(premises.nth(i)?.0))
    } else {
        Some(parts.nth(i - direct)?.0.clone())
    }
}

/// Split facts in search order. Borrow them only for the telescope
/// that produced them. Entering a branch or removing a premise starts
/// a new search with its own facts.
pub(super) type Facts = [(c::TmTree, c::TmTree)];

/// The proof of `t` that a fact in scope is, a part of one, the arm of a
/// `match` fact that the others decide, or what an implication concludes.
pub(super) fn known_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let id = c::tree::id(st, t);
    fact_from(k, st, l, id, known)
        .or_else(|| direct_match(k, st, l, id, known))
        .or_else(|| modus_ponens(k, st, l, t, known))
}

/// [`facts`], for the `linear` procedure.
pub(super) fn facts_in_scope(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree)> {
    facts(k, st, l)
}

/// [`order`] at its usual depth, for the `linear` procedure.
pub(super) fn order_le(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &c::TmTree,
    y: &c::TmTree,
) -> Option<c::TmTree> {
    let known = facts(k, st, l);
    order(k, st, l, x, y, ORDER_DEPTH, &known)
}

/// A branch records IsBool. A function postcondition such as `gives(@c)`
/// can instead supply its kernel equation. Both carry the same evidence.
fn decided(t: &c::TmTree) -> Option<(&c::TmTree, bool)> {
    if let c::TmTree::IsBool { t, value } = t {
        return Some((t, *value));
    }
    let ("Eq", [1], args) = spine(t)? else {
        return None;
    };
    let &[ty, term, value] = args.as_slice() else {
        return None;
    };
    if *ty != c::tree::bool_ty() {
        return None;
    }
    match value {
        c::TmTree::Const { name, .. } if name == "Bool.true" => Some((term, true)),
        c::TmTree::Const { name, .. } if name == "Bool.false" => Some((term, false)),
        _ => None,
    }
}

/// The three arguments of an equation of values.
pub(super) fn equation_of(t: &c::TmTree) -> Option<[&c::TmTree; 3]> {
    match spine(t)? {
        ("Eq", [1], args) => args.try_into().ok(),
        _ => None,
    }
}

/// The model of the snapshot `v` of type `ty`, where `ty` tells which
/// function that is: at an integer, a `char`, a type parameter, and a struct
/// with its own model and no type parameter. The type of another struct or
/// of an enum does not name its model type.
fn model_at(k: &c::kernel::Kernel<'_>, ty: &c::TmTree, v: c::TmTree) -> Option<c::TmTree> {
    match ty {
        c::TmTree::Var { x } => Some(c::tree::app(c::tree::var(&c::kernel::model_fn_name(x)), v)),
        c::TmTree::ShapeTy {
            s: c::ShapeTree::Record { name, .. },
        } => Some(c::tree::app(konst(k.own_model(name)?), v)),
        _ => {
            let ("PSigma", levels @ [1, 0], parts) = spine(ty)? else {
                return None;
            };
            let &[value, fits] = parts.as_slice() else {
                return None;
            };
            let content = apps(
                c::tree::c("PSigma.fst", levels),
                [value.clone(), fits.clone(), v],
            );
            match spine(value)? {
                ("Nat" | "Int", _, _) => Some(content),
                _ => None,
            }
        }
    }
}

/// Whether `t` is the model of `v`, a snapshot of type `ty`, as
/// `Tys::model_of` writes it. A type with its own model has no other
/// record of its model function here: the snapshot's type names none.
fn is_model(k: &c::kernel::Kernel<'_>, t: &c::TmTree, v: &c::TmTree, ty: &c::TmTree) -> bool {
    let fields =
        |args: &[&c::TmTree], of: &[(String, c::ShapeTree)], at: &dyn Fn(usize) -> c::TmTree| {
            // the constructor's type arguments come first
            args.len().checked_sub(of.len()).is_some_and(|params| {
                of.iter()
                    .enumerate()
                    .all(|(i, (_, s))| is_model(k, args[params + i], &at(i), &field_type(s)))
            })
        };
    match t {
        _ if t == v => true,
        c::TmTree::Model { t, .. } => **t == *v,
        c::TmTree::App { f, a } if matches!(&**f, c::TmTree::Var { x } if c::kernel::is_model_fn_name(x)) => {
            **a == *v
        }
        // an enum's, where an argument of its type has its own model
        c::TmTree::Cases { t, arms, s, .. } if **t == *v => {
            let c::ShapeTree::Enum { variants, .. } = s else {
                return false;
            };
            variants.len() == arms.len()
                && variants.iter().zip(arms).all(|((_, payload), arm)| {
                    let c::ShapeTree::Record { fields: of, .. } = payload else {
                        return false;
                    };
                    let mut body = arm;
                    for _ in of {
                        let c::TmTree::Lam { body: b, .. } = body else {
                            return false;
                        };
                        body = b;
                    }
                    spine(body).is_some_and(|(_, _, args)| {
                        fields(&args, of, &|i| c::TmTree::Bound {
                            i: (of.len() - i - 1) as u32,
                        })
                    })
                })
        }
        _ => match spine(t) {
            Some(("PSigma.fst", _, args)) => args.len() == 3 && *args[2] == *v,
            Some(("List.rec", _, args)) => {
                let [elem, _, _, step, xs] = args[..] else {
                    return false;
                };
                let Some((to, f)) = mapped(step) else {
                    return false;
                };
                let c::TmTree::Lam { body, .. } = f else {
                    return false;
                };
                *t == c::tree::list_map(elem.clone(), to.clone(), f.clone(), xs.clone())
                    && is_model(k, xs, v, ty)
                    && is_model(k, body, &c::TmTree::Bound { i: 0 }, elem)
            }
            Some((name, _, args)) if args.last() == Some(&v) => k.is_own_model(name),
            Some((_, _, args)) => {
                let c::TmTree::ShapeTy { s } = ty else {
                    return false;
                };
                let c::ShapeTree::Record { fields: of, .. } = s else {
                    return false;
                };
                fields(&args, &of[..], &|i| c::TmTree::Field {
                    t: Box::new(v.clone()),
                    f: of[i].0.clone(),
                })
            }
            None => false,
        },
    }
}

/// `M` and `f` of `step`, the step of `c::tree::list_map`.
fn mapped(step: &c::TmTree) -> Option<(&c::TmTree, &c::TmTree)> {
    let mut body = step;
    for _ in 0..3 {
        let c::TmTree::Lam { body: b, .. } = body else {
            return None;
        };
        body = b;
    }
    match spine(body)? {
        ("List.Cons", _, args) => match args[..] {
            [to, c::TmTree::App { f, .. }, _] => Some((to, f)),
            _ => None,
        },
        _ => None,
    }
}

/// What each equation of snapshots among `known` says of the models, with
/// its proof (`logic.hole.fact`): from `h : x = y`, the equation `m x = m y`
/// for the model function `m`, by `Eq.rec` along `h`. The type of `x` names
/// `m`, or else a model of `x` or of `y` that the goal or a fact mentions is
/// `m` applied: with neither, no fact here is about those models.
fn models_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
    new: &[c::TmTree],
) -> Vec<(c::TmTree, c::TmTree)> {
    let mut out: Vec<(c::TmTree, c::TmTree)> = vec![];
    for (h, t) in known {
        let Some([ty, x, y]) = equation_of(t) else {
            continue;
        };
        if !snapshot_type(ty) || !new.iter().any(|x| occurs(x, h)) {
            continue;
        }
        let mut images = vec![];
        images.extend(model_at(k, ty, c::TmTree::Bound { i: 0 }));
        if images.is_empty()
            && matches!(ty, c::TmTree::ShapeTy { .. })
            && let Some([r, ..]) = equation_of(goal)
            && r != ty
        {
            images.push(c::TmTree::Model {
                t: Box::new(c::TmTree::Bound { i: 0 }),
                r: Box::new(r.clone()),
            });
        }
        for p in std::iter::once(goal).chain(known.iter().map(|(_, t)| t)) {
            for v in [x, y] {
                super::binding::visit(p, 0, &mut |t, _| {
                    if t != v
                        && is_model(k, t, v, ty)
                        && let Some(image) = abstract_term(t, v, 0)
                        && !images.contains(&image)
                    {
                        images.push(image);
                    }
                    false
                });
            }
        }
        for image in images {
            let from = super::holes::instantiate(&image, x);
            let from_id = c::tree::id(st, &from);
            let Some((r, 1)) = k.type_of(st, l, &from_id) else {
                continue;
            };
            let r = c::tree::tree(st, r);
            let q = c::tree::eq(
                r.clone(),
                from.clone(),
                super::holes::instantiate(&image, y),
            );
            let refl = apps(c::tree::c("Eq.refl", &[1]), [r.clone(), from.clone()]);
            let body = c::tree::eq(
                r,
                from,
                super::holes::instantiate(&image, &c::TmTree::Bound { i: 1 }),
            );
            let proof = forward(ty, x, y, h, body, refl);
            let a = prop(st, &q);
            if has_type(k, st, l, &proof, &a) {
                out.push((proof, q));
            }
        }
    }
    out
}

/// A type of snapshots that are not their own models.
fn snapshot_type(ty: &c::TmTree) -> bool {
    match ty {
        c::TmTree::Var { .. } | c::TmTree::ShapeTy { .. } => true,
        _ => matches!(spine(ty), Some(("PSigma", _, _))),
    }
}

/// The facts in scope with the parts of each conjunction, as proofs and
/// their propositions: `h`, and for `h : And p q` also the parts of
/// `And.left` and `And.right` of it (`logic.hole.fact`).
fn split_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    p: c::TmTree,
    t: c::TmTree,
    out: &mut Vec<(c::TmTree, c::TmTree)>,
) {
    // A fact under a `let` is its body at the value.
    let t = match t {
        c::TmTree::LetE { value, body, .. } => super::holes::instantiate(&body, &value),
        t => t,
    };
    if let Some(("And", _, args)) = spine(&t)
        && let &[a, b] = args.as_slice()
    {
        let (a, b) = (a.clone(), b.clone());
        let part = |side: &str| apps(konst(side), [a.clone(), b.clone(), p.clone()]);
        split_fact(k, st, part("And.left"), a.clone(), out);
        split_fact(k, st, part("And.right"), b.clone(), out);
    }
    // `b` known `true` (or `false`) is also the equation `b === true`,
    // which it is in the kernel: so the halves of a `<==>` about `b`
    // apply to it.
    if let c::TmTree::IsBool { t: b, value } = &t {
        let v = konst(if *value { "Bool.true" } else { "Bool.false" });
        out.push((p.clone(), c::tree::eq(c::tree::bool_ty(), (**b).clone(), v)));
    }
    // a connective of `bool`s, as the proposition it decides
    if let Some((d, value)) = decided(&t) {
        for (proof, u) in decisions::facts(k, st, d, value, &p) {
            split_fact(k, st, proof, u, out);
        }
    }
    // Reflect both forms of a decision through the same checked lemma.
    if let Some((d, value)) = decided(&t)
        && let Some((decider, prop)) = deciders::read(k, st, d)
    {
        if value {
            out.push((decider.sound(p.clone()), prop));
        } else {
            let ne = decider.refute(p.clone());
            if let Some(("Nat.beq", _, args)) = spine(d)
                && let &[x, c::TmTree::Nat { n }] = args.as_slice()
                && n == "0"
            {
                out.push((
                    apps(konst("Nat.pos_of_ne_zero'"), [x.clone(), ne.clone()]),
                    apps(
                        konst("Nat.le"),
                        [c::TmTree::Nat { n: "1".into() }, x.clone()],
                    ),
                ));
            }
            let not = c::TmTree::Pi {
                domain: Box::new(prop),
                body: Box::new(konst("False")),
            };
            split_fact(k, st, ne, not, out);
        }
    }
    // `!(b < a)`, the fact `!a` of `a || b`, is also `a <= b`.
    if let Some(d) = negation(&t)
        && let Some(("Nat.le", _, args)) = spine(d)
        && let &[lhs, a] = args.as_slice()
        && let Some(("Nat.succ", _, inner)) = spine(lhs)
        && let &[b] = inner.as_slice()
    {
        out.push((
            apps(konst("Nat.le_of_not_lt"), [a.clone(), b.clone(), p.clone()]),
            apps(konst("Nat.le"), [a.clone(), b.clone()]),
        ));
    }
    out.push((p, t));
}
fn facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree)> {
    let defs = definitions(st, l);
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        if let Some(r#type) = &prop_of(st, b) {
            split_fact(
                k,
                st,
                c::TmTree::Var { x: h.clone() },
                read_through(&defs, r#type),
                &mut out,
            );
        } else if let Some(shape) = b.shape()
            && let c::terms::ShapeView::Scalar { r#type } = c::terms::Terms::shape_view(st, shape)
            && c::tree::tree(st, r#type) == c::tree::char_ty()
        {
            // Scalar validity travels with the snapshot even across a call.
            let x = c::TmTree::Var { x: h.clone() };
            let proof = apps(
                c::tree::c("PSigma.snd", &[1, 0]),
                [konst("Nat"), c::tree::char_range(), x.clone()],
            );
            split_fact(
                k,
                st,
                proof,
                c::tree::scalar_prop(c::tree::char_model(x)),
                &mut out,
            );
        }
    }
    // what the laws of `==` add to each (`logic.hole.laws`)
    let laws = super::laws::Laws::of(st, l);
    if !laws.is_empty() {
        let mut more = vec![];
        for (p, t) in &out {
            laws.facts_of(p, t, &mut more);
        }
        out.extend(more);
    }
    out
}

/// The defined variables of `l` (`core.ctx`) that search reads through, each
/// with its value, itself read through: another name of a value
/// (`let before = model!(input);`), a `bool`'s (a comparison's decider,
/// `!` of one) and a record's (an overflowing operation's pair). Any other
/// integer's value is not: each value mentions its operands, and reading
/// those in turn would restate every operand at each use; the linear
/// procedure reads an integer's model one definition at a time instead.
fn definitions(st: &Store, l: &[(String, c::LogicalTy)]) -> Vec<(String, c::TmTree)> {
    let mut out: Vec<(String, c::TmTree)> = vec![];
    for (x, a) in l {
        let c::LogicalTy::Defined { r#type, value } = a else {
            continue;
        };
        // A proof's value is a whole derivation: ask what the value is
        // before reading it as a tree.
        if names_value(st, *value)
            || match r#type.shape().map(|s| c::tree::shape_tree(st, s)) {
                Some(c::ShapeTree::Scalar { r#type }) => *r#type == c::tree::bool_ty(),
                Some(c::ShapeTree::Record { .. }) => true,
                _ => false,
            }
        {
            out.push((x.clone(), read_through(&out, &c::tree::tree(st, *value))));
        }
    }
    out
}

/// `t` with the variables `defs` defines replaced by their values.
fn read_through(defs: &[(String, c::TmTree)], t: &c::TmTree) -> c::TmTree {
    if defs.is_empty() {
        t.clone()
    } else {
        t.subst(defs)
    }
}

/// A logical `if` goal, `Bool.rec M F T d (Eq.refl d)` (the condition
/// `d`, each branch under its proof of `d = v`), by cases on `d`: with
/// the motive `fun x => (e: d = x) -> Bool.rec M F T x e`, each case is
/// its branch under the fact `d = v` (the recursor at a constructor
/// reduces), or, where the facts refute `d = v`, by `False.elim`.
fn if_split(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    use super::holes::shift;
    let Some(("Bool.rec", [1], args)) = spine(goal) else {
        return None;
    };
    let [m, f, t, d, e] = args.as_slice() else {
        return None;
    };
    let refl = apps(
        c::tree::c("Eq.refl", &[1]),
        [c::tree::bool_ty(), (*d).clone()],
    );
    if **e != refl || closed_bool(d) {
        return None;
    }
    let bool_ty = c::tree::bool_ty;
    let rec = |m: c::TmTree, f: c::TmTree, t: c::TmTree, x: c::TmTree, e: c::TmTree| {
        apps(c::tree::c("Bool.rec", &[1]), [m, f, t, x, e])
    };
    // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e`
    let motive = c::TmTree::Lam {
        domain: Box::new(bool_ty()),
        body: Box::new(c::TmTree::Pi {
            domain: Box::new(c::tree::eq(
                bool_ty(),
                shift(d, 1),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(rec(
                shift(m, 2),
                shift(f, 2),
                shift(t, 2),
                c::TmTree::Bound { i: 1 },
                c::TmTree::Bound { i: 0 },
            )),
        }),
    };
    let case = |st: &mut Store, v: bool| -> Option<c::TmTree> {
        let is = c::tree::eq(bool_ty(), (*d).clone(), bool_const(v));
        // `(e: d = v) -> Bool.rec M F T v e`
        let branch = c::TmTree::Pi {
            domain: Box::new(is.clone()),
            body: Box::new(rec(
                shift(m, 1),
                shift(f, 1),
                shift(t, 1),
                bool_const(v),
                c::TmTree::Bound { i: 0 },
            )),
        };
        let no = c::TmTree::Pi {
            domain: Box::new(is.clone()),
            body: Box::new(konst("False")),
        };
        if let Some(p) = solve_t(k, st, l, &no) {
            let c::TmTree::Pi { body, .. } = &branch else {
                unreachable!()
            };
            return Some(c::TmTree::Lam {
                domain: Box::new(is.clone()),
                body: Box::new(apps(
                    c::tree::c("False.elim", &[0]),
                    [
                        (**body).clone(),
                        c::tree::app(shift(&p, 1), c::TmTree::Bound { i: 0 }),
                    ],
                )),
            });
        }
        solve_t(k, st, l, &branch)
    };
    let (no, yes) = (case(st, false)?, case(st, true)?);
    Some(apps(
        c::tree::c("Bool.rec", &[0]),
        [motive, no, yes, (*d).clone(), refl],
    ))
}

/// `Bool.true` or `Bool.false`.
fn closed_bool(t: &c::TmTree) -> bool {
    *t == bool_const(true) || *t == bool_const(false)
}

/// `False` from a decided fact `t = b` on `Bool` whose opposite `t = !b`
/// the search proves without it, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`: an `if`'s else under a condition the arm's facts
/// decide the other way.
fn contradiction(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    if *goal != konst("False") {
        return None;
    }
    decided_both_ways(k, st, l, false, known)
}

/// `False` from a `bool` fact `t = v` and a proof of `t = !v`: by
/// reflexivity, or (unless `direct`) by rewriting along facts. The rewritten
/// equation is not searched for: its proof could take a premise and look for
/// `False` again, with this fact still in scope, and so without end. What
/// `t = v` says of a proposition is a fact of its own, which the other
/// steps for `False` use.
fn decided_both_ways(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    direct: bool,
    known: &Facts,
) -> Option<c::TmTree> {
    // The facts that decide a `bool`, as `t = v`. What a connective decides
    // is a fact of its own ([`split_fact`]), which the facts contradict as
    // any other proposition.
    let bools: Vec<_> = known
        .iter()
        .filter_map(|(h, b)| decided(b).map(|(t, v)| (h, t, v)))
        .filter(|(_, t, _)| !decisions::is_connective(k, st, t))
        .collect();
    for &(h, t, value) in &bools {
        let other = c::tree::eq(konst("Bool"), t.clone(), bool_const(!value));
        // A fact in scope as written, or by rewriting alone, so the search
        // does not chain through facts; else one deciding the opposite of
        // a term the kernel converts to `t` (a definition read through,
        // a component of a pair written out).
        let stated = known
            .iter()
            .find(|(_, u)| *u == other)
            .map(|(q, _)| q.clone())
            .or_else(|| {
                let opposite: Vec<_> = bools
                    .iter()
                    .filter(|(_, u, v)| *v != value && *u != t)
                    .collect();
                if opposite.is_empty() {
                    return None;
                }
                let cands: Vec<c::TmTree> = opposite
                    .iter()
                    .map(|(_, u, v)| c::tree::eq(konst("Bool"), (*u).clone(), bool_const(*v)))
                    .collect();
                let refs: Vec<&c::TmTree> = cands.iter().collect();
                let i = first_same(k, st, l, &other, &refs)?;
                Some(opposite[i].0.clone())
            });
        let p = stated.or_else(|| {
            same(k, st, l, t, &bool_const(!value))
                .then(|| apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), t.clone()]))
        });
        let Some(p) = p.or_else(|| {
            (!direct)
                .then(|| rewrite_within(k, st, l, &other, REWRITE_DEPTH, known, Leaf::Known))
                .flatten()
        }) else {
            continue;
        };
        let ne = if value {
            "Bool.eq_false.ne"
        } else {
            "Bool.eq_true.ne"
        };
        return Some(apps(konst(ne), [t.clone(), p, h.clone()]));
    }
    None
}

/// `a = b` from an equation in scope whose sides convert to `a` and `b`
/// (a decided comparison included, see `equations`).
fn equation(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [_, a, b] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    equations(k, st, l)
        .into_iter()
        .find(|(_, t, v, _)| same(k, st, l, t, a) && same(k, st, l, v, b))
        .map(|(_, _, _, p)| p)
}

/// Reflexivity: an equation whose sides are the same up to conversion.
pub(super) fn reflexivity(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [ty, x, _] = args.as_slice() else {
        return None;
    };
    let eq = apps(
        c::tree::c("Eq", levels),
        [(*ty).clone(), (*x).clone(), (*x).clone()],
    );
    let refl = prop(st, &eq);
    let a = prop(st, goal);
    k.conv(st, l, &a, &refl)
        .then(|| apps(c::tree::c("Eq.refl", levels), [(*ty).clone(), (*x).clone()]))
}

/// Two values of a type with one value are equal (`perm.fungible`): the
/// snapshot of a struct whose fields are all `()`, or such structs. The
/// proof is reflexivity at the type's one value, which the kernel converts
/// to each side by record and unit eta; it never converts two variables of
/// the type to each other directly, as Lean's kernel does not.
fn singleton(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [ty, _, _] = args.as_slice() else {
        return None;
    };
    let c::TmTree::ShapeTy { s } = ty else {
        return None;
    };
    let value = only_value(s)?;
    let eq = apps(
        c::tree::c("Eq", levels),
        [(*ty).clone(), value.clone(), value.clone()],
    );
    let refl = prop(st, &eq);
    let a = prop(st, goal);
    k.conv(st, l, &a, &refl)
        .then(|| apps(c::tree::c("Eq.refl", levels), [(*ty).clone(), value]))
}

/// The one value of a shape whose every field is `()` or such a record.
fn only_value(s: &c::ShapeTree) -> Option<c::TmTree> {
    match s {
        c::ShapeTree::Scalar { r#type } => match spine(r#type)? {
            ("PUnit", levels, args) if args.is_empty() => Some(c::tree::c("PUnit.unit", levels)),
            _ => None,
        },
        c::ShapeTree::Record { fields, .. } => Some(c::TmTree::Record {
            s: s.clone(),
            values: fields
                .iter()
                .map(|(_, f)| only_value(f))
                .collect::<Option<_>>()?,
        }),
        // a proof is not a value of data: no one value stands for it
        c::ShapeTree::Enum { .. } | c::ShapeTree::Proof { .. } => None,
    }
}

/// The equation of an opening, `f(xs) = unfold!(f(xs))` for a fn with a
/// measure: its theorem `f.unfold` at the call's arguments
/// (`logic.fn.total`). The right side names the fn's functional.
fn opening(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", _, args) = spine(goal)? else {
        return None;
    };
    let [_, call, opened] = args.as_slice() else {
        return None;
    };
    let (f, _, xs) = spine(call)?;
    let (body, _, _) = spine(opened)?;
    if body != super::fuel::body_name(f) {
        return None;
    }
    let proof = apps(
        c::tree::c(&super::fuel::unfold_name(f), &[]),
        xs.into_iter().cloned(),
    );
    let a = prop(st, goal);
    has_type(k, st, l, &proof, &a).then_some(proof)
}

/// Expose one layer of a transparent predicate. Leave ordinary source
/// definitions opaque even if their spelling matches a generated method.
fn unfold_predicate(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    term: &c::TmTree,
) -> Option<c::Tm> {
    // Keep the prelude in the vocabulary used by the dedicated solvers.
    // For instance, expanding Int.le into its recursor loses arithmetic
    // facts when proving range invariants.
    static PRELUDE: std::sync::LazyLock<std::collections::HashSet<&str>> =
        std::sync::LazyLock::new(|| {
            c::prelude()
                .definitions
                .iter()
                .map(|d| d.name.as_str())
                .collect()
        });
    let mut head = term;
    let mut arity = 0;
    while let c::TmTree::App { f, .. } = head {
        head = f;
        arity += 1;
    }
    let c::TmTree::Const { name, .. } = head else {
        return None;
    };
    if !k.transparent_predicate(st, name, arity) || PRELUDE.contains(name.as_str()) {
        return None;
    }
    let id = c::tree::id(st, term);
    k.unfold_head(st, l, &id, name)
}

fn predicate_body(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    term: &c::TmTree,
) -> Option<c::TmTree> {
    let body = unfold_predicate(k, st, l, term)?;
    // An explicit opening exports a transparent projection from an
    // opaque package. Replacing the user's predicate by a stuck projection
    // loses rewrite matches. Only expose heads these rules can consume.
    let body = c::tree::tree(st, body);
    matches!(spine(&body), Some(("And" | "Eq", _, _))).then_some(body)
}

/// The component solvers only inspect the conjunction spine. Keep its
/// leaves in the store: expanding the projections of a large product at
/// every use in a proof can otherwise allocate millions of tree nodes.
/// Slots are local to this candidate and filled before kernel checking.
fn comparison_spine(st: &Store, t: c::Tm, slots: &mut Vec<(u32, c::Tm)>) -> Option<c::TmTree> {
    use c::terms::mk;
    let (head, args) = mk::spine(st, t);
    if let [p, q] = args.as_slice()
        && mk::as_const(st, head) == Some("And")
    {
        return Some(c::tree::and_prop(
            comparison_spine(st, *p, slots)?,
            comparison_spine(st, *q, slots)?,
        ));
    }
    // The same proposition may be inserted under different binders.
    let info = st.info(t.0);
    if info.loose() != 0 || info.has_hole() || info.has_now() {
        return None;
    }
    let id = u32::try_from(slots.len()).ok()?;
    slots.push((id, t));
    Some(c::TmTree::Hole { id })
}

const ORDERING_REC: &str = "std::cmp::Ordering.model.rec";

fn stored_comparison(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    use c::TmTree as T;
    use c::terms::mk;
    let target = prop_id(a)?;
    let (head, args) = mk::spine(st, target);
    let name = mk::as_const(st, head)?;
    if !matches!((name, args.len()), ("And", 2) | (ORDERING_REC, 5)) {
        return None;
    }
    let g = c::tree::tree(st, target);
    let (name, levels, args) = spine(&g)?;
    let mut slots = Vec::new();
    let mut expand = |p| {
        let id = unfold_predicate(k, st, l, p)?;
        let tree = comparison_spine(st, id, &mut slots)?;
        (slots.len() > 1).then_some(tree)
    };
    let proof = match args.as_slice() {
        [
            T::Pi {
                domain: test,
                body: p,
            },
            T::Pi { domain: q, body },
        ] if p == q && test == body => {
            let both = expand(p)?;
            let goal = c::tree::and_prop(
                T::Pi {
                    domain: test.clone(),
                    body: Box::new(both.clone()),
                },
                T::Pi {
                    domain: Box::new(both),
                    body: body.clone(),
                },
            );
            comparison_iff(k, st, l, &goal)?
        }
        [m, less, p, greater, d] if negation(less) == Some(*p) && less == greater => {
            let both = expand(p)?;
            let no = c::tree::not_prop(both.clone());
            let goal = apps(
                c::tree::c(name, levels),
                [(*m).clone(), no.clone(), both, no, (*d).clone()],
            );
            ordering_prefix(k, st, l, &goal)?
        }
        _ => return None,
    };
    let id = c::tree::id(st, &proof).fill(st, &slots);
    k.has_type(st, l, &id, a).then_some(id)
}

fn component_comparisons(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    term: &mut c::TmTree,
) {
    if let Some(body) = predicate_body(k, st, l, term) {
        *term = body;
        return;
    }
    match term {
        c::TmTree::App { f, a } => {
            component_comparisons(k, st, l, f);
            component_comparisons(k, st, l, a);
        }
        c::TmTree::Pi { domain, body } => {
            component_comparisons(k, st, l, domain);
            component_comparisons(k, st, l, body);
        }
        _ => {}
    }
}

fn join_comparisons(
    t: &c::TmTree,
    parts: &mut impl Iterator<Item = c::TmTree>,
) -> Option<c::TmTree> {
    if let Some(("And", _, args)) = spine(t)
        && let [p, q] = args.as_slice()
    {
        Some(apps(
            konst("And.intro"),
            [
                (*p).clone(),
                (*q).clone(),
                join_comparisons(p, parts)?,
                join_comparisons(q, parts)?,
            ],
        ))
    } else {
        parts.next()
    }
}

/// Project just the requested conjunct of the innermost assumption,
/// in the same leaf order as `join_comparisons`. Report whether it is
/// the last one. Building projections for every leaf repeatedly copies
/// whole subproofs, even for a comparison that stops at the first field.
fn comparison_field(t: &c::TmTree, mut index: usize) -> Option<(c::TmTree, bool)> {
    use c::TmTree as T;
    fn path<'a>(
        t: &'a T,
        index: &mut usize,
        steps: &mut Vec<(&'static str, &'a T, &'a T)>,
    ) -> bool {
        if let Some(("And", _, args)) = spine(t)
            && let &[a, b] = args.as_slice()
        {
            if path(a, index, steps) {
                steps.push(("And.left", a, b));
            } else if path(b, index, steps) {
                steps.push(("And.right", a, b));
            } else {
                return false;
            }
            true
        } else if *index == 0 {
            true
        } else {
            *index -= 1;
            false
        }
    }
    let mut steps = Vec::new();
    if !path(t, &mut index, &mut steps) {
        return None;
    }
    let mut proof = T::Bound { i: 0 };
    let mut last = true;
    for (side, a, b) in steps.into_iter().rev() {
        last &= side == "And.right";
        proof = apps(konst(side), [a.clone(), b.clone(), proof]);
    }
    Some((proof, last))
}

/// Lift the last component's ordering through an equal prefix. Eliminate
/// the ordering once with motive `component z -> tuple z`. On Equal we
/// join the prefix proofs. On Less or Greater we project the last field
/// from the assumed conjunction and use the component's refutation.
fn ordering_prefix(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    use c::TmTree as T;
    let (rec, [1], args) = spine(goal)? else {
        return None;
    };
    let [_, _, both, _, d] = args.as_slice() else {
        return None;
    };
    if rec != ORDERING_REC || !matches!(spine(both), Some(("And", _, _))) {
        return None;
    }
    let known = facts(k, st, l);
    let mut prefix = vec![];
    for (h, f) in known.iter().rev() {
        let Some((name, [1], fields)) = spine(f) else {
            continue;
        };
        if name != rec {
            continue;
        }
        let [_, less, equal, greater, at] = fields.as_slice() else {
            continue;
        };
        if at != d {
            if let Some((proof, _)) = case_value_of(&known, h, f) {
                prefix.push(proof);
            }
            continue;
        }
        let bound = |i| T::Bound { i };
        let lam = |domain: &T, body| T::Lam {
            domain: Box::new(domain.clone()),
            body: Box::new(body),
        };
        let (field, last) = comparison_field(both, prefix.len())?;
        // A non-equal ordering returns immediately. Transport the
        // refutation of that field along the branch's constructor fact.
        if !last {
            let T::Model { t, .. } = *d else { return None };
            let (deny, _) = case_value_of(&known, h, f)?;
            let no = lam(both, c::tree::app(deny, field));
            for (proof, fact) in &known {
                if let Some(("Eq", [1], args)) = spine(fact)
                    && let [ty, x, v] = args.as_slice()
                    && *x == &**t
                    && constructor_headed(v)
                {
                    return Some(transport(ty, x, v, proof, abstract_term(goal, x, 1)?, no));
                }
            }
            return None;
        }
        let motive = lam(
            &konst("std::cmp::Ordering.model"),
            T::Pi {
                domain: Box::new(abstract_term(f, d, 0)?),
                body: Box::new(abstract_term(goal, d, 1)?),
            },
        );
        let no = |arm: &T| lam(arm, lam(both, c::tree::app(bound(1), field.clone())));
        prefix.push(bound(0));
        let yes = lam(equal, join_comparisons(both, &mut prefix.into_iter())?);
        return Some(apps(
            // The contract returns a proposition (level 1). Here the
            // motive returns an implication between proofs (level 0).
            c::tree::c(rec, &[0]),
            [motive, no(less), yes, no(greater), (*d).clone(), h.clone()],
        ));
    }
    None
}

/// Combine component comparison contracts without searching the other
/// fields again at every conjunction. A short circuit only needs the
/// failed field, even if later fields have no comparison facts.
fn comparison_iff(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    use c::TmTree as T;
    let ("And", _, halves) = spine(goal)? else {
        return None;
    };
    let [
        T::Pi {
            domain: test,
            body: both,
        },
        T::Pi { domain, body },
    ] = halves.as_slice()
    else {
        return None;
    };
    if domain != both || test != body || !matches!(spine(both), Some(("And", _, _))) {
        return None;
    }
    let ("Eq", [1], args) = spine(test)? else {
        return None;
    };
    let [ty, result, v] = args.as_slice() else {
        return None;
    };
    if **ty != c::tree::bool_ty() || **v != bool_const(true) {
        return None;
    }
    let known = facts(k, st, l);
    let mut yes = vec![];
    let mut reverse = None;
    let mut forward = None;
    // Facts are newest first. Components are compared in field order.
    let components = known.iter().rev().filter_map(|(h, f)| {
        let T::Pi { domain, body } = f else {
            return None;
        };
        let ("Eq", [1], args) = spine(domain)? else {
            return None;
        };
        let [ty, b, v] = args.as_slice() else {
            return None;
        };
        if **ty != c::tree::bool_ty() || **v != bool_const(true) {
            return None;
        }
        let back = T::Pi {
            domain: body.clone(),
            body: domain.clone(),
        };
        let inv = known.iter().find(|(_, t)| t == &back)?.0.clone();
        Some((h, inv, *b, domain))
    });
    for (index, (h, inv, b, premise)) in components.enumerate() {
        if b == *result {
            yes.push(c::tree::app(h.clone(), T::Bound { i: 0 }));
            reverse = Some(c::tree::app(inv, comparison_field(both, index)?.0));
            break;
        }
        if let Some((value, _)) = known.iter().find(|(_, t)| t == &**premise) {
            yes.push(c::tree::app(h.clone(), value.clone()));
            continue;
        }
        let no = c::tree::eq(c::tree::bool_ty(), b.clone(), bool_const(false));
        let (value, _) = known.iter().find(|(_, t)| *t == no)?;
        let deny = |b, t, p| apps(konst("Bool.eq_false.ne"), [b, t, p]);
        let absurd = |t, p| apps(c::tree::c("False.elim", &[0]), [t, p]);
        let refl = decided_as(false);
        forward = Some(absurd(
            (**both).clone(),
            deny(bool_const(false), refl, T::Bound { i: 0 }),
        ));
        let backward = c::tree::app(inv, comparison_field(both, index)?.0);
        reverse = Some(absurd(
            (**test).clone(),
            deny(b.clone(), value.clone(), backward),
        ));
        break;
    }
    let a = forward.or_else(|| join_comparisons(both, &mut yes.into_iter()))?;
    let b = reverse?;
    Some(apps(
        konst("And.intro"),
        [
            halves[0].clone(),
            halves[1].clone(),
            T::Lam {
                domain: test.clone(),
                body: Box::new(a),
            },
            T::Lam {
                domain: both.clone(),
                body: Box::new(b),
            },
        ],
    ))
}

/// A proof of `a` from the facts `l`: the steps, then once more with the
/// facts one forward step adds. The forward step is taken where the facts
/// grow (here, under an [`intro`], in a case of a fact), never in
/// another subgoal, so that a failing search does not repeat every step
/// at each level.
pub(super) fn solve(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    solve_reporting(k, st, l, a, None, &mut None)
}

fn solve_reporting(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    plans: Option<&super::linear::Plans>,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<c::TmTree> {
    // A join often asks for precisely the guarantee just established
    // by its predecessor. Compare the interned propositions before
    // unfolding models or materializing the context as trees.
    if let Some(goal) = prop_id(a)
        && let Some((x, ty)) = l.iter().rev().find_map(|(x, b)| Some((x, prop_id(b)?)))
        && ty == goal
    {
        return Some(c::tree::var(x));
    }
    // An `==` goal by one law step (`logic.hole.laws`), before the goal is
    // read component by component.
    if let Some(goal) = prop_of(st, a) {
        let laws = super::laws::Laws::of(st, l);
        if laws.concerns(&goal) {
            // the known facts only: the full search comes after
            let known = facts(k, st, l);
            let mut equal =
                |eq: &c::TmTree| known.iter().find(|(_, t)| t == eq).map(|(p, _)| p.clone());
            if let Some(p) = laws.goal(&goal, &known, &mut equal) {
                return Some(p);
            }
        }
    }
    // A field of a record value written out is that value (iota, no
    // unfolding): a tuple result's parts read where the result is known.
    // A goal is read through the definitions of the variables it names.
    let defs = definitions(st, l);
    let goal = prop_of(st, a).map(|g| {
        let g = if defs.is_empty() {
            g
        } else {
            read_through(&defs, &g)
        };
        let mut g = g;
        component_comparisons(k, st, l, &mut g);
        if has_record_field(&g) {
            record_fields(&g)
        } else {
            g
        }
    });
    let read;
    let changed = goal != prop_of(st, a);
    let a = match &goal {
        Some(g) if changed => {
            read = prop(st, g);
            &read
        }
        _ => a,
    };
    if let Some(g) = &goal
        && let Some(p) = comparison_iff(k, st, l, g).or_else(|| ordering_prefix(k, st, l, g))
        && has_type(k, st, l, &p, a)
    {
        return Some(p);
    }
    // `rewrite t => u;` in force (`logic.rewrite.compare`), and what a
    // join point keeps of a listed place's value (`elab.join.common`):
    // the goal and the facts are compared with each `t` replaced by its
    // `u`, the written rewrites first
    let written = rewrites(st, l);
    let joined = join_values(st, l, a);
    if !joined.is_empty() {
        let eqs: Vec<Equation> = written.iter().cloned().chain(joined).collect();
        if let Some(p) = along(k, st, l, a, &eqs, "$rewritten:")
            && has_type(k, st, l, &p, a)
        {
            return Some(p);
        }
    }
    if !written.is_empty() {
        if let Some(p) = along(k, st, l, a, &written, "$rewritten:") {
            return Some(p);
        }
        // A conjunction whose parts are compared along the rewrites one by
        // one: rewriting the whole may leave a part ill-typed (a proof's
        // proposition inside an equation of proofs), while that part needs
        // no rewrite and the other does.
        if let Some(g) = &goal
            && let Some(("And", _, parts)) = spine(g)
            && let [p, q] = parts.as_slice()
        {
            let (p, q) = ((*p).clone(), (*q).clone());
            if let Some(hp) = solve_t(k, st, l, &p)
                && let Some(hq) = solve_t(k, st, l, &q)
            {
                return Some(apps(konst("And.intro"), [p, q, hp, hq]));
            }
        }
    }
    // The library's `pow(2, n)` is the prelude's `pow2(n)`, which Core's
    // shifts state and `linear` computes at numerals: the goal and the
    // facts are read at `pow2`, moved along the theorem elaboration
    // proves from `pow`'s equations (`from_typed::pow2_lemma`).
    let eqs = pow2_equations(k, st, l, a);
    if !eqs.is_empty()
        && let Some(p) = along(k, st, l, a, &eqs, "$pow2")
    {
        return Some(p);
    }
    // the length of an array's contents is its type's (RFC 0031): a
    // goal naming it is the goal at the length
    // (else the goal as written, which a fact may prove verbatim)
    if let Some(r#type) = &goal
        && let Some(Ok(p)) = super::arrays::at_lengths(k, st, l, r#type, &mut |st, g| {
            solve_t(k, st, l, &g).ok_or(())
        })
    {
        return Some(p);
    }
    // a bounded integer equals a numeral exactly when its value does
    // (`types.logical.snapshot.int`)
    if let Some(g) = &goal
        && let Some(p) = bounded_numerals(k, st, l, g)
    {
        return p;
    }
    // A rewritten goal can have a different failure. Only report the
    // arithmetic attempt on the original goal, never a recursive one.
    let mut ignored = None;
    let failure = if changed { &mut ignored } else { failure };
    derive_reporting(k, st, l, a, plans, failure)
        .or_else(|| forward_step(k, st, l, a))
        .or_else(|| equality_step(k, st, l, goal.as_ref()?))
        .or_else(|| {
            let eqs = case_values(st, l);
            if eqs.is_empty() {
                return None;
            }
            along(k, st, l, a, &eqs, CASE_VALUE)
        })
}

/// [`solve_reporting`] for the goal of a hole, then once more with what all
/// the snapshot equations in scope say of the models.
fn solve_whole(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    plans: Option<&super::linear::Plans>,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<c::TmTree> {
    solve_reporting(k, st, l, a, plans, failure).or_else(|| models_step(k, st, &[], l, a))
}

/// The prefix of a fact restated at a matched value ([`case_values`]).
const CASE_VALUE: &str = "$case-value:";

/// A matched arm's fact that a local is a variant written out, `x =
/// V(..)` (`core.check.case`), read as an equation to substitute: every
/// fact naming `x` (as itself or through its model) is also known at the
/// variant, where the kernel reads the model of a written variant as the
/// model's constructor. One equation per local, the last in scope.
fn case_values(st: &Store, l: &[(String, c::LogicalTy)]) -> Vec<Equation> {
    let mut out: Vec<Equation> = vec![];
    for (h, a) in l.iter().rev() {
        if h.starts_with(CASE_VALUE) {
            continue;
        }
        let Some(eq) = prop_of(st, a) else {
            continue;
        };
        let Some(("Eq", _, args)) = spine(&eq) else {
            continue;
        };
        // `V(xs) = V(ys)`: each written component of the case's binders
        // `ys` is the other side's
        if let [
            _,
            x @ c::TmTree::Variant { .. },
            y @ c::TmTree::Variant { .. },
        ] = args.as_slice()
        {
            for e in payload_equations(x, y, &c::TmTree::Var { x: h.clone() }) {
                if !occurs(&e.call, &e.to) && !out.iter().any(|o| o.call == e.call) {
                    out.push(e);
                }
            }
            continue;
        }
        let [ty, x @ c::TmTree::Var { .. }, v @ c::TmTree::Variant { .. }] = args.as_slice() else {
            continue;
        };
        if occurs(x, v) || out.iter().any(|e| e.call == **x) {
            continue;
        }
        out.push(Equation {
            call: (*x).clone(),
            to: (*v).clone(),
            ty: (*ty).clone(),
            h: c::TmTree::Var { x: h.clone() },
        });
    }
    out
}

/// From `h : V(xs) = V(ys)`, written variants of one enum, the equation
/// `y = x` for each component `y` of `ys` that is a variable and differs
/// from its `x`: `Eq.rec` along `h` of `Eq.refl x`, at the motive that
/// states, of a value of variant `V`, that its component is `x`.
fn payload_equations(x: &c::TmTree, y: &c::TmTree, h: &c::TmTree) -> Vec<Equation> {
    let (
        c::TmTree::Variant {
            s: s @ c::ShapeTree::Enum { variants, .. },
            v,
            values: xs,
        },
        c::TmTree::Variant {
            v: w, values: ys, ..
        },
    ) = (x, y)
    else {
        return vec![];
    };
    let Some((_, payload)) = variants.iter().find(|(u, _)| u == v) else {
        return vec![];
    };
    let c::ShapeTree::Record { fields, .. } = payload else {
        return vec![];
    };
    if v != w || fields.len() != xs.len() || xs.len() != ys.len() {
        return vec![];
    }
    let snap = c::TmTree::ShapeTy { s: s.clone() };
    let n = xs.len() as u32;
    let mut out = vec![];
    for (i, ((xi, yi), (_, f))) in xs.iter().zip(ys).zip(fields).enumerate() {
        if xi == yi || !matches!(yi, c::TmTree::Var { .. }) || has_loose(xi) {
            continue;
        }
        let u = c::TmTree::ShapeTy { s: f.clone() };
        let arms = variants
            .iter()
            .map(|(w, payload)| {
                let fs = match payload {
                    c::ShapeTree::Record { fields, .. } => fields.as_slice(),
                    _ => &[],
                };
                let body = if w == v {
                    c::tree::eq(
                        u.clone(),
                        c::TmTree::Bound {
                            i: n - 1 - i as u32,
                        },
                        xi.clone(),
                    )
                } else {
                    konst("True")
                };
                fs.iter().rev().fold(body, |body, (_, g)| {
                    c::tree::lam(c::TmTree::ShapeTy { s: g.clone() }, body)
                })
            })
            .collect();
        // under the motive's two binders, the value is bound 1
        let motive = c::TmTree::Cases {
            s: s.clone(),
            t: Box::new(c::TmTree::Bound { i: 1 }),
            r: Box::new(c::tree::lam(
                c::TmTree::ShapeTy { s: s.clone() },
                c::TmTree::Sort { u: 0 },
            )),
            u: 1,
            arms,
        };
        let refl = apps(c::tree::c("Eq.refl", &[1]), [u.clone(), xi.clone()]);
        out.push(Equation {
            call: yi.clone(),
            to: xi.clone(),
            ty: u,
            h: forward(&snap, x, y, h, motive, refl),
        });
    }
    out
}

/// Compose two arithmetic equality facts when a model projection and the
/// instantiated model function are convertible but spelled differently.
/// Syntactic rewriting alone cannot see that occurrence. Look up the
/// second fact directly, without recursively invoking proof search.
fn equality_step(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", [1], args) = spine(goal)? else {
        return None;
    };
    let &[ty, left, right] = args.as_slice() else {
        return None;
    };
    // Only linear arithmetic may identify equal atoms (logic.eq.use).
    // An abstract carrier requires an explicit proof of transitivity.
    if !same(k, st, l, ty, &konst("Nat")) && !same(k, st, l, ty, &konst("Int")) {
        return None;
    }
    for (h, equation) in facts(k, st, l) {
        let Some(("Eq", [1], args)) = spine(&equation) else {
            continue;
        };
        let &[at, x, y] = args.as_slice() else {
            continue;
        };
        if !same(k, st, l, x, left) || !same(k, st, l, at, ty) {
            continue;
        }
        let eq = |t| c::tree::eq(ty.clone(), t, right.clone());
        if let Some(p) = fact_t(k, st, l, &eq(y.clone())) {
            return Some(transport(ty, x, y, &h, eq(c::TmTree::Bound { i: 1 }), p));
        }
        // Both observations can name the same model: x = y, right = y.
        // Transport x = y back along the second observation.
        if let Some(p) = fact_t(k, st, l, &c::tree::eq(ty.clone(), right.clone(), y.clone())) {
            let body = c::tree::eq(ty.clone(), x.clone(), c::TmTree::Bound { i: 1 });
            return Some(transport(ty, right, y, &p, body, h));
        }
    }
    None
}

/// The bounded integer type `PSigma.{1,0} A B`, over `Nat` or `Int`, as
/// Core images a fixed-width integer's snapshot (`Kernel::int_ty`): `A`
/// and `B`.
fn bounded_parts(t: &c::TmTree) -> Option<(c::TmTree, c::TmTree)> {
    let ("PSigma", [1, 0], args) = spine(t)? else {
        return None;
    };
    let [a, b] = args[..] else {
        return None;
    };
    (*a == konst("Nat") || *a == konst("Int")).then(|| (a.clone(), b.clone()))
}

/// A numeral of a bounded integer type, `PSigma.mk A B n p` with `n` a
/// numeral (`Kernel::int_const`): `n` and `p`.
fn bounded_numeral(t: &c::TmTree) -> Option<(c::TmTree, c::TmTree)> {
    let ("PSigma.mk", [1, 0], args) = spine(t)? else {
        return None;
    };
    let [_, _, n, p] = args[..] else {
        return None;
    };
    let numeral = match spine(n) {
        Some(("Int.ofNat" | "Int.negSucc", [], a)) => {
            matches!(a[..], [c::TmTree::Nat { .. }])
        }
        _ => matches!(n, c::TmTree::Nat { .. }),
    };
    numeral.then(|| (n.clone(), p.clone()))
}

/// `PSigma.fst A B t`, or the numeral where `t` is one.
fn bounded_value(a: &c::TmTree, b: &c::TmTree, t: &c::TmTree) -> c::TmTree {
    match bounded_numeral(t) {
        Some((n, _)) => n,
        None => c::tree::apps(
            c::tree::c("PSigma.fst", &[1, 0]),
            [a.clone(), b.clone(), t.clone()],
        ),
    }
}

/// An equation between a bounded integer and a numeral of its type: the
/// type's parts and the two sides.
fn bounded_equation(
    t: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree, c::TmTree, c::TmTree, c::TmTree)> {
    let ("Eq", [1], args) = spine(t)? else {
        return None;
    };
    let [ty, x, y] = args[..] else {
        return None;
    };
    let (a, b) = bounded_parts(ty)?;
    (bounded_numeral(x).is_some() || bounded_numeral(y).is_some())
        .then(|| (ty.clone(), a, b, x.clone(), y.clone()))
}

/// Proof search's fact on bounded integers (`types.logical.snapshot.int`):
/// one equals a numeral exactly when its value, a `Nat` or an `Int`, does.
/// Each fact `x === N` is read also as `x`'s value `=== N`, and a goal
/// `x === N` is proved from its value's. Both directions are proved here
/// from the kernel's pair eta and proof irrelevance: nothing is trusted.
fn bounded_numerals(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<Option<c::TmTree>> {
    use super::holes::shift;
    use c::tree::{app, apps, c as k_};
    const PREFIX: &str = "$bounded";
    let eq = |ty: &c::TmTree, x: c::TmTree, y: c::TmTree| apps(k_("Eq", &[1]), [ty.clone(), x, y]);
    let fst = |a: &c::TmTree, b: &c::TmTree, t: c::TmTree| {
        apps(k_("PSigma.fst", &[1, 0]), [a.clone(), b.clone(), t])
    };
    // each fact `x === y` at a bounded type, a side a numeral: the values'
    // equation, by `Eq.rec` along it
    let mut moved: Vec<(String, c::TmTree, c::TmTree)> = vec![];
    for (x, t) in l {
        let name = format!("{PREFIX}{x}");
        if x.starts_with(PREFIX) || l.iter().any(|(y, _)| *y == name) {
            continue;
        }
        let Some((ty, a, b, lhs, rhs)) = prop_of(st, t).as_ref().and_then(bounded_equation) else {
            continue;
        };
        let stated = eq(&a, bounded_value(&a, &b, &lhs), bounded_value(&a, &b, &rhs));
        // motive `fun v _ => fst lhs = fst v`
        let motive = c::TmTree::Lam {
            domain: Box::new(ty.clone()),
            body: Box::new(c::TmTree::Lam {
                domain: Box::new(eq(
                    &shift(&ty, 1),
                    shift(&lhs, 1),
                    c::TmTree::Bound { i: 0 },
                )),
                body: Box::new(eq(
                    &shift(&a, 2),
                    fst(&shift(&a, 2), &shift(&b, 2), shift(&lhs, 2)),
                    fst(&shift(&a, 2), &shift(&b, 2), c::TmTree::Bound { i: 1 }),
                )),
            }),
        };
        let refl = apps(k_("Eq.refl", &[1]), [a.clone(), fst(&a, &b, lhs.clone())]);
        let proof = apps(
            k_("Eq.rec", &[0, 1]),
            [ty, lhs, motive, refl, rhs, c::TmTree::Var { x: x.clone() }],
        );
        moved.push((name, stated, proof));
    }
    let mut inner = l.to_vec();
    for (x, f, _) in &moved {
        inner.push((x.clone(), prop(st, f)));
    }
    let wrap = |mut p: c::TmTree| {
        for (x, f, pf) in moved.iter().rev() {
            p = c::TmTree::LetE {
                ty: Box::new(f.clone()),
                value: Box::new(pf.clone()),
                body: Box::new(super::binding::var(p, x)?),
            };
        }
        Some(p)
    };
    // a goal `x === y` at a bounded type, a side a numeral: from the
    // values' equation `h`,
    // `Eq.rec (fun v _ => forall q: B v, x = mk v q) (fun q => refl x) h (snd y)`,
    // which is `x = y` by pair eta, and `q` is `snd x` by proof irrelevance
    if let Some((ty, a, b, x, y)) = bounded_equation(goal) {
        let sub = eq(&a, bounded_value(&a, &b, &x), bounded_value(&a, &b, &y));
        let Some(h) = solve_grown(k, st, l, &inner, &sub) else {
            return Some(None);
        };
        let (y_value, y_proof) = bounded_numeral(&y).unwrap_or_else(|| {
            (
                fst(&a, &b, y.clone()),
                apps(k_("PSigma.snd", &[1, 0]), [a.clone(), b.clone(), y.clone()]),
            )
        });
        let mk = |d: u32, v: c::TmTree, q: c::TmTree| {
            apps(k_("PSigma.mk", &[1, 0]), [shift(&a, d), shift(&b, d), v, q])
        };
        let motive = c::TmTree::Lam {
            domain: Box::new(a.clone()),
            body: Box::new(c::TmTree::Lam {
                domain: Box::new(eq(
                    &shift(&a, 1),
                    fst(&shift(&a, 1), &shift(&b, 1), shift(&x, 1)),
                    c::TmTree::Bound { i: 0 },
                )),
                body: Box::new(c::TmTree::Pi {
                    domain: Box::new(app(shift(&b, 2), c::TmTree::Bound { i: 1 })),
                    body: Box::new(eq(
                        &shift(&ty, 3),
                        shift(&x, 3),
                        mk(3, c::TmTree::Bound { i: 2 }, c::TmTree::Bound { i: 0 }),
                    )),
                }),
            }),
        };
        let base = c::TmTree::Lam {
            domain: Box::new(app(b.clone(), fst(&a, &b, x.clone()))),
            body: Box::new(apps(k_("Eq.refl", &[1]), [shift(&ty, 1), shift(&x, 1)])),
        };
        let p = apps(
            k_("Eq.rec", &[0, 1]),
            [a.clone(), fst(&a, &b, x), motive, base, y_value, h, y_proof],
        );
        return Some(wrap(p));
    }
    if moved.is_empty() {
        return None;
    }
    Some(solve_grown(k, st, l, &inner, goal).and_then(wrap))
}

/// `t` as `pow(2, n)` for one of the library's powers `pows`: which, and
/// `n`.
fn power_of_two<'t>(t: &'t c::TmTree, pows: &'t [String]) -> Option<(&'t str, &'t c::TmTree)> {
    let c::TmTree::App { f, a: n } = t else {
        return None;
    };
    let c::TmTree::App { f: head, a: two } = &**f else {
        return None;
    };
    match (&**head, &**two) {
        (c::TmTree::Const { name, .. }, c::TmTree::Nat { n: two }) if two == "2" => {
            let pow = pows.iter().find(|pow| *pow == name)?;
            Some((pow, n))
        }
        _ => None,
    }
}

/// The closed applications in `t` whose head is a constant.
fn pow_apps<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
    if let c::TmTree::App { f, a } = t {
        let mut h = &**f;
        while let c::TmTree::App { f, .. } = h {
            h = f;
        }
        if matches!(h, c::TmTree::Const { levels, .. } if levels.is_empty())
            && super::holes::unshift(t, u32::MAX).is_some()
            && !out.contains(&t)
        {
            out.push(t);
        }
        pow_apps(f, out);
        pow_apps(a, out);
    } else if let c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } = t {
        pow_apps(domain, out);
        pow_apps(body, out);
    }
}

/// An equation search moves terms along: `call === to`, at type `ty`, by
/// the proof `h`.
#[derive(Clone)]
struct Equation {
    call: c::TmTree,
    to: c::TmTree,
    ty: c::TmTree,
    h: c::TmTree,
}

/// The rewrites in force where `l` stands, in the order written
/// (`logic.rewrite`): elaboration states each `rewrite t => u by h;` of
/// a run-time body as the fact `$rewrite{n} : t = u`. The caller has already
/// removed facts from closed blocks.
fn rewrites(st: &Store, l: &[(String, c::LogicalTy)]) -> Vec<Equation> {
    let mut out = vec![];
    for (x, a) in l {
        let Some(n) = x.strip_prefix("$rewrite") else {
            continue;
        };
        if n.is_empty() || !n.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let Some(eq) = prop_of(st, a) else {
            continue;
        };
        let Some(("Eq", _, args)) = spine(&eq) else {
            continue;
        };
        let [ty, t, u] = args.as_slice() else {
            continue;
        };
        out.push(Equation {
            call: (*t).clone(),
            to: (*u).clone(),
            ty: (*ty).clone(),
            h: c::TmTree::Var { x: x.clone() },
        });
    }
    out
}

/// The facts a join point keeps of its listed places' values
/// (`elab.join.common`) as equations from the join's side: a field fact
/// `v.f === t` rewrites `v.f` to `t`, a scrutinee fact `v === s` rewrites
/// `v` to `s`, and the model of a record with known fields, where the
/// goal reads it, is also the model of those fields written out.
fn join_values(st: &Store, l: &[(String, c::LogicalTy)], a: &c::LogicalTy) -> Vec<Equation> {
    /// Each model type `r` the goal reads `model v` at.
    fn models_of<'t>(t: &'t c::TmTree, v: &str, out: &mut Vec<&'t c::TmTree>) {
        match t {
            c::TmTree::Model { t: x, r } => {
                if matches!(&**x, c::TmTree::Var { x } if x == v) {
                    if !out.contains(&&**r) {
                        out.push(r);
                    }
                } else {
                    models_of(x, v, out);
                }
            }
            c::TmTree::App { f, a } => {
                models_of(f, v, out);
                models_of(a, v, out);
            }
            c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
                models_of(domain, v, out);
                models_of(body, v, out);
            }
            _ => {}
        }
    }
    let goal = prop_of(st, a);
    let mut out = vec![];
    for (x, a) in l {
        if super::common::found_for(x).is_none() {
            continue;
        }
        let Some(eq) = prop_of(st, a) else {
            continue;
        };
        let Some(("Eq", _, args)) = spine(&eq) else {
            continue;
        };
        let [ty, t, u] = args.as_slice() else {
            continue;
        };
        // Join facts are stated `v === s` or `v.f === t`: the join's
        // own name on the left, read as its value on the right.
        let joined = match t {
            c::TmTree::Var { .. } => true,
            c::TmTree::Field { t: v, .. } => matches!(**v, c::TmTree::Var { .. }),
            _ => false,
        };
        if !joined {
            continue;
        }
        let (call, to) = (t, u);
        out.push(Equation {
            call: (*call).clone(),
            to: (*to).clone(),
            ty: (*ty).clone(),
            h: c::TmTree::Var { x: x.clone() },
        });
    }
    // A goal about a record's model reads the whole record, not its
    // fields: the record is also known as its fields, written out, the
    // known ones at their values (`v === {f: t, g: v.g}` from `Eq.refl v`
    // by record eta, then along each field's equation), and so is its
    // model. Only `model v` is rewritten: the written-out record names `v`
    // in its unknown fields, but never `model v`, so the step does not
    // apply again inside its own proof
    let mut whole = vec![];
    for (v, a) in l {
        let c::LogicalTy::Snap { s } = a else {
            continue;
        };
        let known: Vec<&Equation> = out
            .iter()
            .filter(|e| matches!(&e.call, c::TmTree::Field { t, .. } if matches!(&**t, c::TmTree::Var { x } if x == v)))
            .collect();
        if known.is_empty() {
            continue;
        }
        let shape = c::tree::shape_tree(st, *s);
        let c::ShapeTree::Record { fields, .. } = &shape else {
            continue;
        };
        let var = c::TmTree::Var { x: v.clone() };
        let ty = c::TmTree::ShapeTy { s: shape.clone() };
        let mut values: Vec<c::TmTree> = fields
            .iter()
            .map(|(f, _)| c::TmTree::Field {
                t: Box::new(var.clone()),
                f: f.clone(),
            })
            .collect();
        let mut proof = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), var.clone()]);
        for (i, field) in values.clone().iter().enumerate() {
            let Some(e) = known.iter().find(|e| e.call == *field) else {
                continue;
            };
            let mut hole = values.clone();
            hole[i] = c::TmTree::Bound { i: 1 };
            let body = c::tree::eq(
                ty.clone(),
                var.clone(),
                c::TmTree::Record {
                    s: shape.clone(),
                    values: hole,
                },
            );
            proof = forward(&e.ty, &e.call, &e.to, &e.h, body, proof);
            values[i] = e.to.clone();
        }
        let record = c::TmTree::Record { s: shape, values };
        let mut rs = vec![];
        if let Some(g) = &goal {
            models_of(g, v, &mut rs);
        }
        for r in rs {
            let model = |t: c::TmTree| c::TmTree::Model {
                t: Box::new(t),
                r: Box::new(r.clone()),
            };
            let body = c::tree::eq(
                r.clone(),
                model(var.clone()),
                model(c::TmTree::Bound { i: 1 }),
            );
            let refl = apps(c::tree::c("Eq.refl", &[1]), [r.clone(), model(var.clone())]);
            whole.push(Equation {
                call: model(var.clone()),
                to: model(record.clone()),
                ty: r.clone(),
                h: forward(&ty, &var, &record, &proof, body, refl),
            });
        }
    }
    out.extend(whole);
    out
}

/// For each `pow(2, n)` in the goal or the facts, where `pow` has the
/// theorem `pow.pow2 : forall n, pow(2, n) = pow2(n)`, the equation
/// `pow(2, n) === pow2(n)` by that theorem at `n`. The theorem's
/// presence is the kernel's: its instance must check.
fn pow2_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Vec<Equation> {
    fn collect<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
        if let c::TmTree::App { f, a: n } = t
            && let c::TmTree::App { f: head, a: two } = &**f
            && matches!(&**head, c::TmTree::Const { levels, .. } if levels.is_empty())
            && matches!(&**two, c::TmTree::Nat { n } if n == "2")
            && super::holes::unshift(n, u32::MAX).is_some()
            && !out.contains(&t)
        {
            out.push(t);
        }
        match t {
            c::TmTree::App { f, a } => {
                collect(f, out);
                collect(a, out);
            }
            c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
                collect(domain, out);
                collect(body, out);
            }
            _ => {}
        }
    }
    let props: Vec<c::TmTree> = std::iter::once(a)
        .chain(l.iter().map(|(_, t)| t))
        .filter_map(|t| prop_of(st, t))
        .collect();
    let mut calls = vec![];
    for t in &props {
        collect(t, &mut calls);
    }
    let mut out: Vec<Equation> = vec![];
    let mut pows: Vec<String> = vec![];
    let equation = |st: &mut Store, call: &c::TmTree, n: &c::TmTree, pow: &str| {
        let ty = c::tree::c("Nat", &[]);
        let to = c::tree::app(c::tree::c("pow2", &[]), n.clone());
        let h = c::tree::app(c::tree::c(&super::pow2_lemma(pow), &[]), n.clone());
        let claim = c::tree::eq(ty.clone(), call.clone(), to.clone());
        let claim = prop(st, &claim);
        has_type(k, st, l, &h, &claim).then(|| Equation {
            call: call.clone(),
            to,
            ty,
            h,
        })
    };
    for call in calls {
        let c::TmTree::App { f, a: n } = call else {
            continue;
        };
        let c::TmTree::App { f: head, .. } = &**f else {
            continue;
        };
        let c::TmTree::Const { name, .. } = &**head else {
            continue;
        };
        if let Some(e) = equation(st, call, n, name) {
            out.push(e);
            if !pows.contains(name) {
                pows.push(name.clone());
            }
        }
    }
    // Reading the library's fns through their bodies is needed only where
    // the context states something with the prelude's `pow2` (Core's
    // shifts): elsewhere `pow(2, n)` meets nothing stated with `pow2`.
    let mentions = |t: &c::TmTree| occurs(&c::tree::c("pow2", &[]), t);
    let stated = props.iter().any(mentions)
        || l.iter().any(|(_, a)| match a {
            // most values are proofs that do not name it: ask the stored
            // term before reading it as a tree
            c::LogicalTy::Defined { value, .. } => {
                c::terms::names_constant(st, *value, "pow2") && mentions(&c::tree::tree(st, *value))
            }
            _ => false,
        });
    if !stated {
        return out;
    }
    if pows.is_empty() {
        // No `pow(2, n)` written: the library's `pow` is found one or two
        // layers into a fn the goal or a fact applies.
        let mut frontier: Vec<c::TmTree> = vec![];
        for t in &props {
            let mut v = vec![];
            pow_apps(t, &mut v);
            frontier.extend(v.into_iter().cloned());
        }
        let mut tried: Vec<String> = vec![];
        for _ in 0..2 {
            let mut next = vec![];
            for t in &frontier {
                let mut h = t;
                while let c::TmTree::App { f, .. } = h {
                    h = f;
                }
                let c::TmTree::Const { name: g, .. } = h else {
                    continue;
                };
                if g == "pow2" || tried.contains(g) {
                    continue;
                }
                tried.push(g.clone());
                let id = c::tree::id(st, t);
                let Some(body) = k.unfold_head(st, l, &id, g) else {
                    continue;
                };
                let body = c::tree::tree(st, body);
                let mut twos = vec![];
                collect(&body, &mut twos);
                for call in twos {
                    let c::TmTree::App { f, a: n } = call else {
                        continue;
                    };
                    let c::TmTree::App { f: head, .. } = &**f else {
                        continue;
                    };
                    let c::TmTree::Const { name, .. } = &**head else {
                        continue;
                    };
                    if !pows.contains(name) && equation(st, call, n, name).is_some() {
                        pows.push(name.clone());
                    }
                }
                let mut v = vec![];
                pow_apps(&body, &mut v);
                next.extend(v.into_iter().cloned());
            }
            if !pows.is_empty() {
                break;
            }
            frontier = next;
        }
        if pows.is_empty() {
            return out;
        }
    }
    // A fn whose body names `pow(2, n)` or such an application, one
    // layer (std's `shl(a, n)` is `a * pow2(n)`, its `pow2(n)` is
    // `pow(2, n)`): its application is read through its body, by
    // conversion, so the theorem reaches the `pow` inside.
    let head_of = |t: &c::TmTree| -> Option<String> {
        let mut h = t;
        while let c::TmTree::App { f, .. } = h {
            h = f;
        }
        match h {
            c::TmTree::Const { name, .. } => Some(name.clone()),
            _ => None,
        }
    };
    // Which fn is `pow(2, _)` is read off its body, never found by asking
    // the kernel whether an application converts to one: that would compute
    // `pow2` at whatever numeral some unrelated constant is applied to.
    let body_of = |st: &mut Store, call: &c::TmTree, g: &str| {
        let id = c::tree::id(st, call);
        let body = k.unfold_head(st, l, &id, g)?;
        Some(c::tree::tree(st, body))
    };
    let mut cands = vec![];
    for t in &props {
        pow_apps(t, &mut cands);
    }
    let mut cands: Vec<c::TmTree> = cands.into_iter().cloned().collect();
    // heads read as `pow2` (one argument) and heads read through their body
    let mut aliases: Vec<String> = vec![];
    let mut skipped: Vec<String> = vec![];
    let mut i = 0;
    while i < cands.len() {
        let call = cands[i].clone();
        i += 1;
        let Some(g) = head_of(&call) else { continue };
        if g == "pow2"
            || pows.contains(&g)
            || skipped.contains(&g)
            || out.iter().any(|e| e.call == call)
        {
            continue;
        }
        // the body of the fn applied, one layer
        let Some(body) = body_of(st, &call, &g) else {
            skipped.push(g);
            continue;
        };
        // a body that is `pow(2, n)`: the application is `pow2(n)`
        if let Some((pow, n)) = power_of_two(&body, &pows)
            && let Some(e) = equation(st, &call, n, pow)
        {
            out.push(e);
            if !aliases.contains(&g) {
                aliases.push(g);
            }
            continue;
        }
        // a body naming `pow` or an alias
        let mut inner = vec![];
        pow_apps(&body, &mut inner);
        let mut names_pow = inner
            .iter()
            .any(|t| head_of(t).is_some_and(|h| pows.contains(&h) || aliases.contains(&h)));
        for t in &inner {
            if names_pow {
                break;
            }
            if let c::TmTree::App { f, .. } = t
                && let c::TmTree::Const { name: h, .. } = &**f
                && h != "pow2"
                && !skipped.contains(h)
                && let Some(layer) = body_of(st, t, h)
                && let Some((pow, n)) = power_of_two(&layer, &pows)
                && equation(st, t, n, pow).is_some()
            {
                aliases.push(h.clone());
                names_pow = true;
            }
        }
        if !names_pow {
            skipped.push(g);
            continue;
        }
        // the body's own applications are candidates too
        let found_before = out.len();
        let mut more: Vec<c::TmTree> = inner.into_iter().cloned().collect();
        let mut proved = false;
        for ty in ["Nat", "Int"] {
            let ty = c::tree::c(ty, &[]);
            let h = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), call.clone()]);
            let claim = c::tree::eq(ty.clone(), call.clone(), body.clone());
            let claim = prop(st, &claim);
            if has_type(k, st, l, &h, &claim) {
                out.push(Equation {
                    call: call.clone(),
                    to: body.clone(),
                    ty,
                    h,
                });
                proved = true;
                break;
            }
        }
        if !proved {
            out.truncate(found_before);
            skipped.push(g);
            continue;
        }
        cands.append(&mut more);
    }
    out
}

/// A scope and a goal read along equations ([`read_along`]).
struct Read {
    /// the scope with each restated fact after the facts as they were
    scope: Vec<(String, c::LogicalTy)>,
    goal: c::TmTree,
    /// the restated facts: name, proposition and proof
    facts: Vec<(String, c::TmTree, c::TmTree)>,
    /// the equations the goal moved along, each with its motive's body
    back: Vec<(Equation, c::TmTree)>,
}

impl Read {
    /// The proof of the goal as it was, from `p`, its proof as read.
    fn prove(self, mut p: c::TmTree) -> Option<c::TmTree> {
        for (e, body) in self.back.into_iter().rev() {
            p = transport(&e.ty, &e.call, &e.to, &e.h, body, p);
        }
        super::binding::lets(p, self.facts)
    }
}

/// The goal `a`, proved with the goal and the facts read along `eqs`
/// ([`read_along`]). `None` when that proof is not found.
fn along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    eqs: &[Equation],
    prefix: &str,
) -> Option<c::TmTree> {
    let goal = prop_of(st, a)?;
    let read = read_along(k, st, l, goal, eqs, prefix, moved_to_arm)?;
    let goal = prop(st, &read.goal);
    let p =
        solve(k, st, &read.scope, &goal).or_else(|| models_step(k, st, l, &read.scope, &goal))?;
    read.prove(p)
}

/// How a fact is restated, given whether an equation moved it; `None`
/// leaves it out ([`moved_to_arm`], [`read_at_known`]).
type Restate = fn(
    &c::kernel::Kernel<'_>,
    &mut Store,
    &[(String, c::LogicalTy)],
    c::TmTree,
    bool,
) -> Option<c::TmTree>;

/// A moved fact that matches on a value written out is its arm, as the
/// recursor reduces by iota (as `derive` reads a goal).
fn moved_to_arm(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    mut t: c::TmTree,
    moved: bool,
) -> Option<c::TmTree> {
    if !moved {
        return None;
    }
    while spine(&t).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        && let Some(arm) = arm_at(k, st, l, &t)
        && arm != t
    {
        t = arm;
    }
    Some(t)
}

/// A fact read at the constructors known in scope (`logic.hole.fact`): one
/// an equation moved, or a match, whose value the arm of an explicit match
/// around the hole may already have written out.
fn read_at_known(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: c::TmTree,
    moved: bool,
) -> Option<c::TmTree> {
    let t = zeta_head(t);
    let matches = spine(&t).is_some_and(|(h, _, _)| h.ends_with(".rec"));
    (moved || matches).then(|| computed_values(k, st, l, &t))
}

/// Whether `t` uses a premise of `l` that states something of `x`, as a
/// proof written into `t` does. The premise keeps its type when `x` is
/// replaced in `t`, so what is left may have none, and the kernel answers
/// nothing in a scope with such a fact.
fn premises_name(st: &Store, l: &[(String, c::LogicalTy)], t: &c::TmTree, x: &c::TmTree) -> bool {
    fn stated(st: &Store, a: &c::LogicalTy) -> Option<c::Tm> {
        match a {
            c::LogicalTy::Ty { r#type } => Some(*r#type),
            c::LogicalTy::Defined { r#type, .. } => stated(st, r#type),
            // a fact set aside
            c::LogicalTy::Snap { s } => match st.shape_view(*s) {
                ShapeView::Proof { prop } => Some(prop),
                _ => None,
            },
            _ => None,
        }
    }
    l.iter().any(|(h, a)| {
        occurs(&c::TmTree::Var { x: h.clone() }, t)
            && stated(st, a).is_some_and(|p| occurs(x, &c::tree::tree(st, p)))
    })
}

/// The scope `l` and `goal` read along `eqs`: each fact that names an
/// equation's left side is also known at its right side, as `restate`
/// states it (let-bound in the proof as `{prefix}{fact}`), and the goal is
/// stated at its right sides. `None` when that adds no fact and leaves the
/// goal as it was.
fn read_along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: c::TmTree,
    eqs: &[Equation],
    prefix: &str,
    restate: Restate,
) -> Option<Read> {
    // facts, each moved along every equation it names
    let mut facts: Vec<(String, c::TmTree, c::TmTree)> = vec![];
    for (x, t) in l {
        let name = format!("{prefix}{x}");
        if x.starts_with(prefix) || l.iter().any(|(y, _)| *y == name) {
            continue;
        }
        let Some(mut cur) = prop_of(st, t) else {
            continue;
        };
        let mut pf = c::TmTree::Var { x: x.clone() };
        let mut changed = false;
        // a right side may name another equation's left side: one pass
        // per equation reaches every chain, and no more can change
        for _ in 0..eqs.len() {
            let mut again = false;
            for e in eqs {
                cur = respelled(k, st, l, cur, &e.call);
                let Some(at) = abstract_outside_proofs(&cur, &e.call, 0) else {
                    continue;
                };
                if at == cur {
                    continue;
                }
                let Some(body) = abstract_outside_proofs(&cur, &e.call, 1) else {
                    continue;
                };
                let at = super::holes::instantiate(&at, &e.to);
                let moved = forward(&e.ty, &e.call, &e.to, &e.h, body, pf.clone());
                if premises_name(st, l, &cur, &e.call) {
                    let at = prop(st, &at);
                    if !has_type(k, st, l, &moved, &at) {
                        continue;
                    }
                }
                (cur, pf) = (at, moved);
                again = true;
            }
            changed |= again;
            if !again {
                break;
            }
        }
        if let Some(cur) = restate(k, st, l, cur, changed) {
            let stated = c::tree::id(st, &cur);
            // what the scope already states adds nothing
            if !l.iter().any(|(_, b)| prop_id(b) == Some(stated)) {
                facts.push((name, cur, pf));
            }
        }
    }
    let mut scope = l.to_vec();
    for (x, f, _) in &facts {
        scope.push((x.clone(), prop(st, f)));
    }
    // the goal, moved along every equation it names
    let mut goal = goal;
    let mut back = vec![];
    for e in eqs {
        let g = respelled(k, st, l, goal.clone(), &e.call);
        let Some(at) = abstract_outside_proofs(&g, &e.call, 0) else {
            continue;
        };
        if at == g {
            continue;
        }
        back.push((e.clone(), abstract_outside_proofs(&g, &e.call, 1)?));
        goal = super::holes::instantiate(&at, &e.to);
    }
    if facts.is_empty() && back.is_empty() {
        return None;
    }
    Some(Read {
        scope,
        goal,
        facts,
        back,
    })
}

/// `t` with the model `call` of a value written one way. A generic
/// contract maps an enum's payloads with explicit cases, which at a
/// concrete call are the caller's structural model by conversion.
fn respelled(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: c::TmTree,
    call: &c::TmTree,
) -> c::TmTree {
    let Some(value) = modeled(call) else {
        return t;
    };
    let mut others: Vec<c::TmTree> = vec![];
    let _ = super::binding::visit(&t, 0, &mut |u, _| {
        if modeled(u) == Some(value) && u != call && !has_loose_at(u) && !others.contains(u) {
            others.push(u.clone());
        }
        false
    });
    others
        .iter()
        .filter(|u| same(k, st, l, u, call))
        .fold(t, |t, u| match abstract_term(&t, u, 0) {
            Some(at) => super::holes::instantiate(&at, call),
            None => t,
        })
}

/// The run-time value whose model `t` is: `v` of `M[v]`, written as a
/// model or as the cases that map its payload.
fn modeled(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Model { t, .. } | c::TmTree::Cases { t, .. } => Some(t),
        _ => None,
    }
}

/// [`abstract_term`], leaving alone a proof written into the term (a
/// let), whose own type checking needs the term as it is.
fn abstract_outside_proofs(t: &c::TmTree, target: &c::TmTree, depth: u32) -> Option<c::TmTree> {
    if t == target {
        return Some(c::TmTree::Bound { i: depth });
    }
    match t {
        c::TmTree::LetE { .. } => Some(t.clone()),
        c::TmTree::App { f, a } => Some(c::tree::app(
            abstract_outside_proofs(f, target, depth)?,
            abstract_outside_proofs(a, target, depth)?,
        )),
        c::TmTree::Lam { domain, body } => Some(c::TmTree::Lam {
            domain: Box::new(abstract_outside_proofs(domain, target, depth)?),
            body: Box::new(abstract_outside_proofs(body, target, depth + 1)?),
        }),
        c::TmTree::Pi { domain, body } => Some(c::TmTree::Pi {
            domain: Box::new(abstract_outside_proofs(domain, target, depth)?),
            body: Box::new(abstract_outside_proofs(body, target, depth + 1)?),
        }),
        _ => abstract_term(t, target, depth),
    }
}

fn has_record_field(t: &c::TmTree) -> bool {
    match t {
        c::TmTree::Field { t, .. } => {
            matches!(**t, c::TmTree::Record { .. }) || has_record_field(t)
        }
        c::TmTree::App { f, a } => has_record_field(f) || has_record_field(a),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            has_record_field(domain) || has_record_field(body)
        }
        c::TmTree::LetE { ty, value, body } => {
            has_record_field(ty) || has_record_field(value) || has_record_field(body)
        }
        c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => {
            values.iter().any(has_record_field)
        }
        _ => false,
    }
}

/// `t` with each field of a record value written out replaced by that
/// field's value.
pub(super) fn record_fields(t: &c::TmTree) -> c::TmTree {
    let go = |t: &c::TmTree| Box::new(record_fields(t));
    match t {
        c::TmTree::Field { t: r, f } => match record_fields(r) {
            c::TmTree::Record {
                s: c::ShapeTree::Record { fields, .. },
                values,
            } if fields.len() == values.len() => match fields.iter().position(|(g, _)| g == f) {
                Some(i) => values[i].clone(),
                None => c::TmTree::Field {
                    t: go(r),
                    f: f.clone(),
                },
            },
            r => c::TmTree::Field {
                t: Box::new(r),
                f: f.clone(),
            },
        },
        c::TmTree::App { f, a } => apps(record_fields(f), [record_fields(a)]),
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: go(domain),
            body: go(body),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: go(domain),
            body: go(body),
        },
        c::TmTree::LetE { ty, value, body } => c::TmTree::LetE {
            ty: go(ty),
            value: go(value),
            body: go(body),
        },
        c::TmTree::Record { s, values } => c::TmTree::Record {
            s: s.clone(),
            values: values.iter().map(record_fields).collect(),
        },
        c::TmTree::Variant { s, v, values } => c::TmTree::Variant {
            s: s.clone(),
            v: v.clone(),
            values: values.iter().map(record_fields).collect(),
        },
        _ => t.clone(),
    }
}

/// A number for the names a step adds, `{stem}{n}` and `{stem}{n}.i`,
/// that no name in scope has: from the scope's length up, since a step
/// that replaces a fact (a case of it) keeps that length.
fn fresh(l: &[(String, c::LogicalTy)], stems: &[&str]) -> usize {
    let taken = |n: usize| {
        l.iter().any(|(x, _)| {
            stems.iter().any(|stem| {
                x.strip_prefix(stem)
                    .and_then(|r| r.strip_prefix(&n.to_string()))
                    .is_some_and(|r| r.is_empty() || r.starts_with('.'))
            })
        })
    };
    (l.len()..).find(|n| !taken(*n)).unwrap_or(l.len())
}

/// Core uses Pi both for implications and for quantified data. Even
/// when the result ignores the binder, only a proof can be supplied by
/// modus ponens (logic.hole.narrow). Check this in the original context.
fn proof_domain(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    domain: &c::TmTree,
) -> bool {
    let sort = prop(st, &c::TmTree::Sort { u: 0 });
    has_type(k, st, l, domain, &sort)
}

/// Contradiction rules can use a known premise, never a data witness.
fn premise_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    domain: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let goal = c::tree::id(st, domain);
    let proof = fact_from(k, st, l, goal, known)?;
    proof_domain(k, st, l, domain).then_some(proof)
}

/// The name of a fact [`forward_step`] adds.
const FORWARD: &str = "$forward";

/// The goal with the facts that one modus ponens step adds: for each fact
/// `h : p -> q` in scope (a conjunction's part included) and a fact
/// `a : p` there, the fact `q`, as `(fun (x: q) => ..) (h a)`. Once per
/// search ([`solve`]), and only where the facts are syntactically the
/// premise.
fn forward_step(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    let known = facts(k, st, l);
    let added = forward_facts(k, st, l, &known);
    with_facts(st, l, FORWARD, added, |st, wider| derive(k, st, wider, a))
}

/// The facts [`forward_step`] adds to `known`, each with its proof.
fn forward_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(c::TmTree, c::TmTree)> {
    // each field of an equation between values of one constructor or of
    // one record shape, which may be the premise of a fact below
    let mut fields = injections_of(k, st, l, known);
    fields.extend(record_fields_of_equations(k, st, l, known));
    let mut added: Vec<(c::TmTree, c::TmTree)> = vec![];
    for (p, q) in fields {
        if !known.iter().any(|(_, u)| *u == q) && !added.iter().any(|(_, u)| *u == q) {
            added.push((p, q));
        }
    }
    let fields = added.len();
    for (h, t) in known {
        let c::TmTree::Pi { domain, body } = t else {
            continue;
        };
        if **body == konst("False") {
            continue;
        }
        let premise = known
            .iter()
            .chain(&added[..fields])
            .find(|(_, u)| u == &**domain)
            .map(|(p, _)| p.clone());
        let Some(p) = premise else {
            continue;
        };
        // `q` may rely on `p`, as in `i < len(l) ==> l[i] === 0`
        let q = super::holes::instantiate(body, &p);
        if known.iter().any(|(_, u)| *u == q) || added.iter().any(|(_, u)| *u == q) {
            continue;
        }
        if proof_domain(k, st, l, domain) {
            push_with_right_sides(apps(h.clone(), [p]), q, &mut added);
        }
    }
    added
}

/// Adds the fact `p : t`, and where it is `a && b` with a right side that
/// relies on the left, stated as `And a (a -> b)`, also `b`, and so on: what
/// the split of a fact does not give ([`split_fact`]).
fn push_with_right_sides(p: c::TmTree, t: c::TmTree, out: &mut Vec<(c::TmTree, c::TmTree)>) {
    if let Some(("And", _, args)) = spine(&t)
        && let &[a, b] = args.as_slice()
        && let c::TmTree::Pi { domain, body } = b
        && **domain == *a
    {
        let part = |side: &str| apps(konst(side), [a.clone(), b.clone(), p.clone()]);
        let left = part("And.left");
        let right = super::holes::instantiate(body, &left);
        push_with_right_sides(apps(part("And.right"), [left]), right, out);
    }
    out.push((p, t));
}

/// What `find` proves with the facts `added`, named from `prefix`, in scope.
fn with_facts(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    prefix: &str,
    added: Vec<(c::TmTree, c::TmTree)>,
    find: impl FnOnce(&mut Store, &[(String, c::LogicalTy)]) -> Option<c::TmTree>,
) -> Option<c::TmTree> {
    if added.is_empty() {
        return None;
    }
    let names: Vec<String> = (0..added.len()).map(|i| format!("{prefix}{i}")).collect();
    let mut wider = l.to_vec();
    for (x, (_, q)) in names.iter().zip(&added) {
        let q = prop(st, q);
        wider.push((x.clone(), q));
    }
    let t = find(st, &wider)?;
    apply_facts(t, names, added)
}

/// The name of a fact [`models_step`] adds.
const MODELS: &str = "$models";

/// The goal with what the equations of snapshots in scope, and those that
/// [`forward_facts`] reads out of a fact, say of the models
/// (`logic.hole.fact`). The last thing tried, for the equations that a fact
/// of `l` not in the scope `outer` gives: the search in `outer` takes this
/// step on its own. Taken on all of them in every subgoal, it would double
/// the work of a failing search at each level.
fn models_step(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    outer: &[(String, c::LogicalTy)],
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    if l.iter().any(|(x, _)| x.starts_with(MODELS)) {
        return None;
    }
    let goal = prop_of(st, a)?;
    let mut known = facts(k, st, l);
    let read = forward_facts(k, st, l, &known);
    known.extend(read);
    let new: Vec<c::TmTree> = l
        .iter()
        .filter(|(x, _)| !outer.iter().any(|(y, _)| x == y))
        .map(|(x, _)| c::tree::var(x))
        .collect();
    let added = models_of_equations(k, st, l, &goal, &known, &new);
    with_facts(st, l, MODELS, added, |st, wider| {
        solve(k, st, wider, a).or_else(|| read_known_facts(k, st, wider, &goal, None))
    })
}

/// Bind the derived facts as lambda arguments. Each fact may refer to
/// earlier facts. The proof uses the whole telescope.
fn apply_facts(
    t: c::TmTree,
    mut names: Vec<String>,
    facts: Vec<(c::TmTree, c::TmTree)>,
) -> Option<c::TmTree> {
    debug_assert_eq!(names.len(), facts.len());
    let mut body = super::binding::under(t, &names)?;
    for (proof, domain) in facts.into_iter().rev() {
        names.pop();
        body = c::tree::app(
            c::TmTree::Lam {
                domain: Box::new(super::binding::under(domain, &names)?),
                body: Box::new(body),
            },
            super::binding::under(proof, &names)?,
        );
    }
    Some(body)
}

pub(super) fn derive(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    derive_reporting(k, st, l, a, None, &mut None)
}

fn derive_reporting(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    plans: Option<&super::linear::Plans>,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<c::TmTree> {
    let Some(goal) = &prop_of(st, a) else {
        return fact(k, st, l, a);
    };
    // An `==` goal by one law step (`logic.hole.laws`).
    let laws = super::laws::Laws::of(st, l);
    if laws.concerns(goal) {
        let known = facts(k, st, l);
        if let Some(p) = laws.goal(goal, &known, &mut |eq| derive_t(k, st, l, eq)) {
            return Some(p);
        }
    }
    // After a constructor rewrite an equivalence may reduce to a
    // reflexive equality. Unfold once and let conversion check the proof.
    if let Some(body) = predicate_body(k, st, l, goal)
        && let Some(proof) = reflexivity(k, st, l, &body)
    {
        return Some(proof);
    }
    // Preserve the plan store on mandatory subgoals. Keep speculative
    // alternatives (including either side of Or) on ordinary derive.
    let required = |st: &mut Store, t: &c::TmTree| {
        let ty = prop(st, t);
        derive_reporting(k, st, l, &ty, plans, &mut None)
    };
    // A goal under a `let` is its body at the value.
    if let c::TmTree::LetE { value, body, .. } = goal {
        let goal = super::holes::instantiate(body, value);
        return required(st, &goal);
    }
    // `!p` where `p`, a `match` on a known value, is `False` there: a
    // catch-all arm's fact that its value missed an earlier pattern
    // (`logic.match.rest`).
    if let c::TmTree::Pi { domain, body } = goal
        && **body == konst("False")
        && reduces_to_false(k, st, l, domain)
    {
        return Some(c::TmTree::Lam {
            domain: domain.clone(),
            body: Box::new(c::TmTree::Bound { i: 0 }),
        });
    }
    // A `match` goal on a known value is its arm: the recursor reduces by
    // iota, unfolding no definition.
    if spine(goal).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        && let Some(arm) = arm_at(k, st, l, goal)
    {
        // with the matches and fields of written-out values inside it
        let arm = computed_values(k, st, l, &arm);
        return required(st, &arm);
    }
    // Kernel::first_same prefers identical IDs over conversion, with
    // original premises preceding projections and reflected facts.
    let id = prop_id(a)?;
    if let Some((name, _)) = l.iter().rev().find(|(_, ty)| prop_id(ty) == Some(id)) {
        return Some(c::tree::var(name));
    }
    let known = &facts(k, st, l);
    if let Some(t) = fact_from(k, st, l, id, known)
        .or_else(|| direct_match(k, st, l, id, known))
        .or_else(|| equation(k, st, l, goal))
        .or_else(|| reflect(k, st, l, goal, known))
        .or_else(|| bool_branch(k, st, l, goal))
        .or_else(|| double_negation(k, st, l, goal))
        // before `not_both`, which searches for a refutation of each side
        // in full, even when a fact in scope concludes the goal
        .or_else(|| modus_ponens(k, st, l, goal, known))
        .or_else(|| not_both(k, st, l, goal))
        .or_else(|| rewrite(k, st, l, goal, known))
        .or_else(|| nat_difference(k, st, l, goal))
        .or_else(|| congruence(k, st, l, goal))
        .or_else(|| same_constructor(k, st, l, goal))
        .or_else(|| same_record(k, st, l, goal, known))
        .or_else(|| cases_along(k, st, l, goal, known))
        .or_else(|| refine(k, st, l, goal))
        .or_else(|| contradiction(k, st, l, goal, known))
        .or_else(|| absurd(k, st, l, goal, known))
        .or_else(|| constructors_differ(k, st, l, goal, known))
        .or_else(|| ex_falso(k, st, l, goal, known))
        .or_else(|| complete(k, st, l, goal))
        .or_else(|| intro(k, st, l, goal))
        .or_else(|| {
            if testing(l) {
                return None;
            }
            cases(k, st, l, goal, known, Use::SideLeft)
                .or_else(|| bool_split(k, st, l, goal, known))
                .or_else(|| or_cases(k, st, l, goal, known, Use::SideLeft))
                .flatten()
        })
        .or_else(|| if_split(k, st, l, goal))
    {
        return Some(t);
    }
    if let Some(t) = open_matches(k, st, l, goal) {
        return Some(t);
    }
    // A computed proof of a closed goal is checked here: `compute`
    // proposes the decider's proof whatever the decider returns.
    if closed(goal)
        && let Some(t) = compute(goal)
        && has_type(k, st, l, &t, a)
    {
        return Some(t);
    }
    let mut linear = |st: &mut Store| match super::linear::prove_with(k, st, l, goal, plans) {
        Ok(p) => Some(p),
        Err(why) => {
            *failure = Some(why);
            None
        }
    };
    // `!(a = b)` on `Nat`: by `linear` (`logic.hole.linear.goal`).
    if let c::TmTree::Pi { body, .. } = goal
        && **body == konst("False")
    {
        return linear(st);
    }
    let (head, _, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("Eq", _) => reflexivity(k, st, l, goal)
            .or_else(|| singleton(k, st, l, goal))
            .or_else(|| opening(k, st, l, goal))
            .or_else(|| linear(st))
            .or_else(|| decider_false(k, st, l, goal))
            .or_else(|| equations::reversed(k, st, l, goal, known))
            .or_else(|| equations::through(k, st, l, goal, known))
            .or_else(|| equations::arguments(k, st, l, goal)),
        ("False", []) => linear(st),
        ("Int.le", [zero, e]) if is_int_zero(zero) => {
            int_nonneg(k, st, l, e).or_else(|| linear(st))
        }
        ("Int.le" | "Int.lt", [_, _]) => linear(st),
        ("Nat.le", [x, y]) => order(k, st, l, x, y, ORDER_DEPTH, known).or_else(|| linear(st)),
        ("And", [p, q]) => {
            let hp = required(st, p)?;
            let hq = required(st, q)?;
            Some(apps(
                konst("And.intro"),
                [(*p).clone(), (*q).clone(), hp, hq],
            ))
        }
        // A disjunction by either side. `derive` proposes terms the
        // checker checks later, so the left side's proof is checked here
        // before the right side is given up.
        ("Or", [p, q]) => {
            let side = |st: &mut Store, t: &c::TmTree| {
                let a = prop(st, t);
                let h = derive(k, st, l, &a)?;
                has_type(k, st, l, &h, &a).then_some(h)
            };
            let (p, q) = ((*p).clone(), (*q).clone());
            if let Some(h) = side(st, &p) {
                return Some(apps(konst("Or.inl"), [p, q, h]));
            }
            let h = side(st, &q)?;
            Some(apps(konst("Or.inr"), [p, q, h]))
        }
        _ => None,
    }
}

/// The goal `q` from a fact `h : p -> q` and a proof of `p`, found without
/// `h`, so a search never applies one implication through itself: `h(a)`.
fn modus_ponens(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    // a fact in scope, or a part of a conjunction in scope (the halves of
    // a `<==>`), without the fact it is part of while its premise is
    // derived
    known.iter().rev().find_map(|(h, b)| {
        let c::TmTree::Pi { domain, body } = b else {
            return None;
        };
        let q = super::holes::unshift(body, 1)?;
        if !same(k, st, l, &q, goal) || !proof_domain(k, st, l, domain) {
            return None;
        }
        let mut root = h;
        while let c::TmTree::App { a, .. } = root {
            root = a;
        }
        let c::TmTree::Var { x } = root else {
            return None;
        };
        let rest: Vec<_> = l.iter().filter(|(y, _)| y != x).cloned().collect();
        let a = derive_t(k, st, &rest, domain)?;
        Some(apps(h.clone(), [a]))
    })
}

/// `0` as an `Int`.
fn is_int_zero(t: &c::TmTree) -> bool {
    matches!(spine(t), Some(("Int.ofNat", _, args))
        if matches!(args.as_slice(), [c::TmTree::Nat { n }] if n == "0"))
}

/// `0 <= e` on `Int` (`logic.int`): for `Int.ofNat x` by `0 <= x` on
/// `Nat`; for the normal form `Int.subNatNat p n` of a sum or difference
/// of `Nat` operands by the prelude's `Int.subNatNat_nonneg` from `n <= p`
/// on `Nat`; for `c * x` with a natural `c`, and for `x % y`, from
/// `0 <= x`.
fn int_nonneg(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    e: &c::TmTree,
) -> Option<c::TmTree> {
    let goal = prop(st, &apps(konst("Int.le"), [int_zero(), e.clone()]));
    let proof = match spine(e)? {
        ("Int.ofNat", _, args) => {
            let [x] = args.as_slice() else { return None };
            apps(konst("Nat.zero_le'"), [(*x).clone()])
        }
        ("Int.subNatNat", _, args) => {
            let [p, n] = args.as_slice() else { return None };
            let le = nat_le(st, n, p);
            let h = derive(k, st, l, &le)?;
            apps(
                konst("Int.subNatNat_nonneg"),
                [(*p).clone(), (*n).clone(), h],
            )
        }
        ("Int.mul", _, args) => {
            let [c, x] = args.as_slice() else { return None };
            let ("Int.ofNat", _, cs) = spine(c)? else {
                return None;
            };
            let [c] = cs.as_slice() else { return None };
            let h = int_nonneg(k, st, l, x)?;
            apps(
                konst("Int.mul_ofNat_nonneg"),
                [(*c).clone(), (*x).clone(), h],
            )
        }
        ("Int.tmod", _, args) => {
            let [x, y] = args.as_slice() else { return None };
            let h = int_nonneg(k, st, l, x)?;
            apps(konst("Int.tmod_nonneg"), [(*x).clone(), (*y).clone(), h])
        }
        _ => return None,
    };
    has_type(k, st, l, &proof, &goal).then_some(proof)
}

fn int_zero() -> c::TmTree {
    apps(konst("Int.ofNat"), [c::TmTree::Nat { n: "0".into() }])
}

/// How many facts `order` chains through.
const ORDER_DEPTH: u32 = 3;

fn nat_le(st: &mut Store, x: &c::TmTree, y: &c::TmTree) -> c::LogicalTy {
    prop(st, &apps(konst("Nat.le"), [x.clone(), y.clone()]))
}

/// `x <= y` on `Nat` from the prelude's order lemmas (`Nat.lt_le`,
/// `Nat.le_trans`, `Nat.sub_le`, `Nat.le_add`) and the facts in scope:
/// reflexivity, `x - b <= x`, `x <= x + b`, a fact `x <= y` or `x < y`,
/// or a fact `x <= m` (or `x < m`) followed by `m <= y`, through at most
/// `depth` facts; facts include the parts of conjunctions, and a sum
/// `a + b` is also tried as `b + a` (`Nat.le_add_comm`). Each candidate's type is converted to the goal before it
/// is proposed; the checker checks the term again where the hole stands.
fn order(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &c::TmTree,
    y: &c::TmTree,
    depth: u32,
    known: &Facts,
) -> Option<c::TmTree> {
    let goal = nat_le(st, x, y);
    let fits = |st: &mut Store, t: &c::TmTree, u: &c::TmTree| {
        let t = nat_le(st, t, u);
        k.conv(st, l, &t, &goal)
    };
    if fits(st, x, x) {
        return Some(apps(konst("Nat.le.refl"), [x.clone()]));
    }
    if let Some(("Nat.sub", _, args)) = spine(x)
        && let [a, b] = args.as_slice()
        && fits(st, x, a)
    {
        return Some(apps(konst("Nat.sub_le"), [(*a).clone(), (*b).clone()]));
    }
    if let Some(("Nat.add", _, args)) = spine(y)
        && let [a, b] = args.as_slice()
        && fits(st, a, y)
    {
        return Some(apps(konst("Nat.le_add"), [(*a).clone(), (*b).clone()]));
    }
    // Keep the existing order of premises for `x <= m` and `x < m`.
    // Both propositions have the same inductive head and right side.
    // Compare their left operands by conversion, without building two
    // candidate applications for each premise. Strictness is tried second.
    let left = c::tree::id(st, x);
    let succ = c::terms::mk::c(st, "Nat.succ", &[]);
    let strict = c::terms::mk::app(st, succ, left);
    let mut steps = vec![];
    for (h, r#type) in known.iter().rev() {
        let Some(("Nat.le", [], args)) = spine(r#type) else {
            continue;
        };
        let [a, m] = args.as_slice() else {
            continue;
        };
        let a = c::tree::id(st, a);
        if k.same(st, l, &a, &left) {
            steps.push(((*m).clone(), h.clone()));
        } else if k.same(st, l, &a, &strict) {
            // `x < m`, written so or by computation (`len(Cons(_, r))`
            // is `len(r) + 1`)
            steps.push((
                (*m).clone(),
                apps(konst("Nat.lt_le"), [x.clone(), (*m).clone(), h.clone()]),
            ));
        }
    }
    for (m, h) in &steps {
        if fits(st, x, m) {
            return Some(h.clone());
        }
    }
    if depth == 0 {
        return None;
    }
    // `a + b <= y` from `b + a <= y` (`Nat.le_add_comm`): a fact names a
    // sum in the order it was written, the normal form in its own.
    if let Some(("Nat.add", _, args)) = spine(x)
        && let [a, b] = args.as_slice()
        && let swapped = apps(konst("Nat.add"), [(*b).clone(), (*a).clone()])
        && let Some(h) = order(k, st, l, &swapped, y, depth - 1, known)
    {
        return Some(apps(
            konst("Nat.le_add_comm"),
            [(*a).clone(), (*b).clone(), y.clone(), h],
        ));
    }
    for (m, h) in steps {
        if let Some(rest) = order(k, st, l, &m, y, depth - 1, known) {
            return Some(apps(
                konst("Nat.le_trans"),
                [x.clone(), m, y.clone(), h, rest],
            ));
        }
    }
    None
}

/// A comparison `goal`, or its negation, from a fact about its decider:
/// `D x y = true` (or `Bool.not (D x y) = false`) proves it by `D.sound`,
/// and `D x y = false` (or `Bool.not (D x y) = true`) proves its negation
/// by `D.refute`, through the prelude's `Bool.not.false` and
/// `Bool.not.true`.
fn reflect(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let (negated, comparison) = match goal {
        c::TmTree::Pi { domain, body } if **body == konst("False") => (true, &**domain),
        _ => (false, goal),
    };
    let decider = deciders::of(comparison)?;
    let decided = decider.term();
    let is = |t: c::TmTree, b: bool| c::tree::eq(c::tree::bool_ty(), t, bool_const(b));
    // The decider's value, directly or through `Bool.not`.
    let lookup = |st: &mut Store, t: c::TmTree| {
        let goal = c::tree::id(st, &t);
        fact_from(k, st, l, goal, known)
    };
    let h = match lookup(st, is(decided.clone(), !negated)) {
        Some(h) => h,
        None => {
            let not = apps(konst("Bool.not"), [decided.clone()]);
            let h = lookup(st, is(not, negated))?;
            let lemma = if negated {
                "Bool.not.true"
            } else {
                "Bool.not.false"
            };
            apps(konst(lemma), [decided.clone(), h])
        }
    };
    Some(if negated {
        decider.refute(h)
    } else {
        decider.sound(h)
    })
}

/// `D xs = true` from a proof of the proposition `D` decides, by the
/// decider's `complete` lemma, and `d = v` for a connective `d` of `bool`s,
/// from a proof of what it decides or of its negation. For a decider at
/// `false` see [`decider_false`].
fn complete(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let (head, levels, args) = spine(goal)?;
    let ("Eq", [ty, t, _]) = (head, args.as_slice()) else {
        return None;
    };
    if levels != [1] || !matches!(spine(ty), Some(("Bool", _, a)) if a.is_empty()) {
        return None;
    }
    let (_, value) = decided(goal)?;
    if value && let Some((decider, prop)) = deciders::read(k, st, t) {
        let p = derive_t(k, st, l, &prop)?;
        return Some(decider.complete(p));
    }
    if !decisions::is_connective(k, st, t) {
        return None;
    }
    from_decision(k, st, l, t, value)
}

/// `D xs = false` from a proof that the proposition `D` decides does not
/// hold. It searches for that proof, so it comes after the steps that only
/// compute: a rewrite often leaves such a goal between two numerals.
fn decider_false(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let (t, false) = decided(goal)? else {
        return None;
    };
    if decisions::is_connective(k, st, t) {
        return None;
    }
    from_decision(k, st, l, t, false)
}

/// `d = value` from a proof of what that says.
fn from_decision(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    d: &c::TmTree,
    value: bool,
) -> Option<c::TmTree> {
    let decision = decisions::to_prove(k, st, d, value)?;
    let p = derive_t(k, st, l, &decision.said(value))?;
    Some(decision.goal(value, &p))
}

/// An implication `P -> Q` whose `Q` does not mention its premise: `Q`
/// with a proof of `P` in scope, abstracted over it.
fn intro(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let c::TmTree::Pi { domain, body } = goal else {
        return None;
    };
    // A closed negation is the deciders' (`complete`).
    if **body == konst("False") && closed(goal) {
        return None;
    }
    let h = format!("$intro{}", fresh(l, &["$intro"]));
    let mut inner = l.to_vec();
    inner.push((h.clone(), entry(st, domain)));
    // The body may use the hypothesis (`a && b` with `b` needing `a`).
    let body = super::holes::instantiate(body, &c::TmTree::Var { x: h.clone() });
    // a new fact, so the forward step is taken again
    let proof = solve_with_new(k, st, l, &inner, &body)?;
    Some(c::TmTree::Lam {
        domain: domain.clone(),
        body: Box::new(super::binding::var(proof, &h)?),
    })
}

/// `!(b === v)` on a `bool` from the fact `b === !v`, which a branch on a
/// `bool` place knows, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`.
fn bool_branch(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let inner = negation(goal)?;
    let (head, levels, args) = spine(inner)?;
    let ("Eq", [ty, b, v]) = (head, args.as_slice()) else {
        return None;
    };
    if levels != [1] || **ty != c::tree::bool_ty() {
        return None;
    }
    let other = if **v == bool_const(true) {
        false
    } else if **v == bool_const(false) {
        true
    } else {
        return None;
    };
    let h = fact_t(
        k,
        st,
        l,
        &c::tree::eq(c::tree::bool_ty(), (*b).clone(), bool_const(other)),
    )?;
    let lemma = if other {
        "Bool.eq_true.ne"
    } else {
        "Bool.eq_false.ne"
    };
    Some(apps(konst(lemma), [(*b).clone(), h]))
}

/// `!!P` from a proof `p` of `P`: `fun k => k p`. Only where `p` has no
/// binder index to shift under the new one.
fn double_negation(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let p = negation(negation(goal)?)?;
    let proof = derive_t(k, st, l, &p.clone())?;
    if loose_bound(&proof, 0) {
        return None;
    }
    Some(c::TmTree::Lam {
        domain: Box::new(goal_domain(goal)?.clone()),
        body: Box::new(c::tree::app(c::TmTree::Bound { i: 0 }, proof)),
    })
}

/// A goal about a variable whose value a fact gives (`x === c`, `c` with no
/// variable): the goal at `c`, proved by the other procedures, moved back
/// along the fact (`Eq.rec`), as a branch on a `bool` place needs for
/// `!b`.
fn rewrite(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    rewrite_within(k, st, l, goal, REWRITE_DEPTH, known, Leaf::Search)
}

/// How many equations in scope one rewrite may take in turn, each into
/// the payload the one before it gave (`Some(x)` then `x = Left`, a
/// nested pattern's value).
const REWRITE_DEPTH: u32 = 4;

/// How the goal that a rewrite leaves is proved.
#[derive(Clone, Copy)]
enum Leaf {
    /// By any step, where nothing in it can be rewritten again.
    Search,
    /// Only as it stands or by a further rewrite.
    Known,
}

/// [`rewrite`], with `depth` more equations allowed along a payload.
fn rewrite_within(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    depth: u32,
    known: &Facts,
    leaf: Leaf,
) -> Option<c::TmTree> {
    // the terms some equation in scope rewrites
    let rewritten: Vec<&c::TmTree> = known
        .iter()
        .filter_map(|(_, b)| match spine(b) {
            Some(("Eq", [1], args)) if args.len() == 3 => Some(args[1]),
            _ => None,
        })
        .collect();
    for (h, b) in known {
        let Some(("Eq", levels, args)) = spine(b) else {
            continue;
        };
        let [ty, t, v] = args.as_slice() else {
            continue;
        };
        // A proof of P === Q is an ordinary proof value. Only a
        // written rewrite may transport a proof along it (logic.eq.use).
        if levels != [1]
            || matches!(ty, c::TmTree::Sort { u: 0 })
            || occurs(t, v)
            || !occurs(t, goal)
            || closed(t)
        {
            continue;
        }
        // Case analysis can expose a constructor. An equation between
        // arbitrary variables does not give a case to analyze.
        // Bool atoms admit exhaustive case analysis, including a
        // comparison's result (logic.hole.fact).
        if **ty != c::tree::bool_ty() && !case_pattern(k, v) && !only_projected(k, t, goal) {
            continue;
        }
        // an `if` on `t` leaves the goal for one of its own branches, so a
        // chain of these ends
        if let Some((branch, prove)) = in_branch(goal, t, v, h) {
            let Some(p) = derive_t(k, st, l, &branch) else {
                continue;
            };
            return Some(prove(p));
        }
        let Some(body) = abstract_term(goal, t, 1) else {
            continue;
        };
        let Some(open) = abstract_term(goal, t, 0) else {
            continue;
        };
        let at = super::holes::instantiate(&open, v);
        // Along a value that no equation in scope rewrites (a constructor
        // at type variables, a numeral), any derivation of the goal: `t`
        // leaves it and nothing rewritable enters, so a chain of rewrites
        // ends; along one that names a rewritten term (a variant's
        // payload), only reflexivity, `True`, a fact in scope, or a
        // further rewrite of the payload, at most `depth` equations deep,
        // so a chain of rewrites ends.
        let ends = !rewritten.iter().any(|r| occurs(r, v));
        let p = if ends && matches!(leaf, Leaf::Search) {
            derive_t(k, st, l, &at)
        } else {
            reflexivity(k, st, l, &at)
                .or_else(|| trivial(k, st, l, &at))
                .or_else(|| fact_t(k, st, l, &at.clone()))
                .or_else(|| {
                    (depth > 0)
                        .then(|| rewrite_within(k, st, l, &at, depth - 1, known, leaf))
                        .flatten()
                })
        };
        let Some(p) = p else {
            continue;
        };
        return Some(transport(ty, t, v, h, body, p));
    }
    None
}

/// The goal with a logical `if` on `d`, one of whose branches reads its
/// proof of the condition, replaced by the branch that `h : d = v` takes,
/// and what makes a proof of the goal from one of that. Such a branch is a
/// term only while its `if` is on `d`, so the goal cannot be read with `d`
/// alone at `v`. `None` where the goal has no such `if`.
fn in_branch(
    goal: &c::TmTree,
    d: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
) -> Option<(c::TmTree, impl FnOnce(c::TmTree) -> c::TmTree)> {
    use super::holes::{instantiate, shift, unshift};
    if !closed_bool(v) {
        return None;
    }
    let value = *v == bool_const(true);
    let refl = apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), d.clone()]);
    let reads_proof = |arm: &c::TmTree| match arm {
        c::TmTree::Lam { body, .. } => unshift(body, 1).is_none(),
        _ => true,
    };
    let mut found = None;
    super::binding::visit(goal, 0, &mut |u, depth| {
        if found.is_none()
            && let Some(("Bool.rec", [1], args)) = spine(u)
            && let [_, no, yes, on, e] = args.as_slice()
            && *on == d
            && **e == refl
            && (reads_proof(no) || reads_proof(yes))
            && unshift(u, depth).is_some_and(|out| out == *u)
        {
            found = Some(u.clone());
        }
        found.is_some()
    })?;
    let found = found?;
    let (_, _, args) = spine(&found)?;
    let [m, no, yes, ..] = args.as_slice() else {
        return None;
    };
    // the goal, with the `if` its bound variable
    let open = abstract_term(goal, &found, 0)?;
    let taken = c::tree::app((*if value { yes } else { no }).clone(), h.clone());
    let branch = instantiate(&open, &zeta_head(beta_head(taken)));
    // the goal with the `if` on `x` and its proof `e: d = x`, `by` binders in
    let on = |by: u32, x: c::TmTree| {
        let e = c::TmTree::Bound { i: 0 };
        let parts = [shift(m, by), shift(no, by), shift(yes, by), x, e];
        instantiate(&open, &apps(c::tree::c("Bool.rec", &[1]), parts))
    };
    let motive = c::TmTree::Lam {
        domain: Box::new(c::tree::bool_ty()),
        body: Box::new(c::TmTree::Pi {
            domain: Box::new(c::tree::eq(
                c::tree::bool_ty(),
                shift(d, 1),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(on(2, c::TmTree::Bound { i: 1 })),
        }),
    };
    let case = |v: bool, body: c::TmTree| c::TmTree::Lam {
        domain: Box::new(c::tree::eq(c::tree::bool_ty(), d.clone(), bool_const(v))),
        body: Box::new(body),
    };
    let differ = if value {
        "Bool.eq_true.ne"
    } else {
        "Bool.eq_false.ne"
    };
    let falsity = apps(
        konst(differ),
        [shift(d, 1), shift(h, 1), c::TmTree::Bound { i: 0 }],
    );
    let other = case(
        !value,
        apps(
            c::tree::c("False.elim", &[0]),
            [on(1, bool_const(!value)), falsity],
        ),
    );
    let d = d.clone();
    let taken = move |p: c::TmTree| {
        let p = c::TmTree::Lam {
            domain: Box::new(c::tree::eq(
                c::tree::bool_ty(),
                d.clone(),
                bool_const(value),
            )),
            body: Box::new(shift(&p, 1)),
        };
        let (no, yes) = if value { (other, p) } else { (p, other) };
        apps(c::tree::c("Bool.rec", &[0]), [motive, no, yes, d, refl])
    };
    Some((branch, taken))
}

/// `(fun x => b) a ..` with its head redexes reduced.
pub(super) fn beta_head(t: c::TmTree) -> c::TmTree {
    let mut t = t;
    loop {
        let c::TmTree::App { f, a } = &t else {
            return t;
        };
        let f = beta_head((**f).clone());
        match f {
            c::TmTree::Lam { body, .. } => t = super::holes::instantiate(&body, a),
            f => {
                return c::TmTree::App {
                    f: Box::new(f),
                    a: a.clone(),
                };
            }
        }
    }
}

/// `t` occurs in `u`.
pub(super) fn occurs(t: &c::TmTree, u: &c::TmTree) -> bool {
    let mut found = false;
    super::binding::visit(u, 0, &mut |node, depth| {
        if node != t {
            return false;
        }
        found |= *node != c::TmTree::Bound { i: depth };
        true
    })
    .is_some()
        && found
}

/// A proof of `body` at `t` from `p`, a proof of it at `v`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `v = t`, which is `h` turned
/// around by `Eq.rec`. `body` is the motive's body, under the binders of
/// the value (index 1) and of its equation.
pub(super) fn transport(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let eq = |a: c::TmTree, b: c::TmTree| c::tree::eq(ty.clone(), a, b);
    let rec = |motive_eq: c::TmTree,
               motive_body: c::TmTree,
               minor: c::TmTree,
               from: c::TmTree,
               to: c::TmTree,
               h: c::TmTree| {
        let motive = c::TmTree::Lam {
            domain: Box::new(ty.clone()),
            body: Box::new(c::TmTree::Lam {
                domain: Box::new(motive_eq),
                body: Box::new(motive_body),
            }),
        };
        apps(
            c::tree::c("Eq.rec", &[0, 1]),
            [ty.clone(), from, motive, minor, to, h],
        )
    };
    // `v = t`, from `h : t = v`.
    let back = rec(
        eq(t.clone(), c::TmTree::Bound { i: 0 }),
        eq(c::TmTree::Bound { i: 1 }, t.clone()),
        apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), t.clone()]),
        t.clone(),
        v.clone(),
        h.clone(),
    );
    rec(
        eq(v.clone(), c::TmTree::Bound { i: 0 }),
        body,
        p,
        v.clone(),
        t.clone(),
        back,
    )
}

/// A difference of naturals as an `Int`, `Int.subNatNat a b`, is the
/// natural `a - b` where `b <= a` (the prelude's `Int.subNatNat_ofNat`,
/// its side by `linear`): the goal is rewritten there and derived again.
/// Logic writes `a - b` on `Nat` this way; a contract stated over `Int`
/// meets a result computed over `Nat` through it.
fn nat_difference(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let mut found = vec![];
    differences(goal, &mut found);
    for t in found {
        let Some(("Int.subNatNat", _, args)) = spine(&t) else {
            continue;
        };
        let [a, b] = args.as_slice() else {
            continue;
        };
        let le = apps(konst("Nat.le"), [(*b).clone(), (*a).clone()]);
        let Ok(h) = super::linear::prove(k, st, l, &le) else {
            continue;
        };
        let v = apps(
            konst("Int.ofNat"),
            [apps(konst("Nat.sub"), [(*a).clone(), (*b).clone()])],
        );
        let eq = apps(
            konst("Int.subNatNat_ofNat"),
            [(*a).clone(), (*b).clone(), h],
        );
        let (Some(body), Some(open)) = (abstract_term(goal, &t, 1), abstract_term(goal, &t, 0))
        else {
            continue;
        };
        let at = super::holes::instantiate(&open, &v);
        let Some(p) = derive_t(k, st, l, &at) else {
            continue;
        };
        return Some(transport(&konst("Int"), &t, &v, &eq, body, p));
    }
    None
}

/// The `Int.subNatNat a b` terms of `t` that name no binder of `t`.
fn differences(t: &c::TmTree, out: &mut Vec<c::TmTree>) {
    if let Some(("Int.subNatNat", _, args)) = spine(t)
        && args.len() == 2
        && !loose_bound(t, 0)
        && !out.contains(t)
    {
        out.push(t.clone());
    }
    match t {
        c::TmTree::App { f, a } => {
            differences(f, out);
            differences(a, out);
        }
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            differences(domain, out);
            differences(body, out);
        }
        _ => {}
    }
}

/// `logic.match.refine`: a fact that names a variable `x` with a known
/// `x = v`, `v` a constructor applied to terms, is also known at `v`: the
/// goal is that fact at `v`, or the fact at `v` is `False`.
fn refine(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let props: Vec<(&String, Option<c::TmTree>)> =
        l.iter().map(|(x, b)| (x, prop_of(st, b))).collect();
    // every fact at each value an equation in scope fixes, with its proof;
    // compared with the goal, and with `False`, in one pass each
    let mut refined: Vec<(c::TmTree, c::TmTree)> = vec![];
    for (h, b) in props.iter().rev() {
        let Some(r#type) = b else {
            continue;
        };
        let Some(("Eq", levels, args)) = spine(r#type) else {
            continue;
        };
        let [ty, c::TmTree::Var { x }, v] = args.as_slice() else {
            continue;
        };
        if levels != [1] || v.any_var(&|y| y == x) || !case_pattern(k, v) {
            continue;
        }
        for (g, f) in props.iter().rev() {
            let Some(f) = f else {
                continue;
            };
            if g == h || !f.any_var(&|y| y == x) {
                continue;
            }
            let Some(body) = abstract_var(f, x, 1) else {
                continue;
            };
            let at = f.subst(&[(x.clone(), (*v).clone())]);
            let var = c::TmTree::Var { x: x.clone() };
            let p = forward(
                ty,
                &var,
                v,
                &c::TmTree::Var { x: (*h).clone() },
                body,
                c::TmTree::Var { x: (*g).clone() },
            );
            refined.push((at, p));
        }
    }
    if refined.is_empty() {
        return None;
    }
    let ats: Vec<&c::TmTree> = refined.iter().map(|(at, _)| at).collect();
    if let Some(i) = first_same(k, st, l, goal, &ats) {
        return Some(refined.swap_remove(i).1);
    }
    let i = first_same(k, st, l, &konst("False"), &ats)?;
    Some(apps(
        c::tree::c("False.elim", &[0]),
        [goal.clone(), refined.swap_remove(i).1],
    ))
}

/// The conjuncts of `t`, proved from `p`, each with its proof.
fn split_and(p: c::TmTree, t: &c::TmTree, out: &mut Vec<(c::TmTree, c::TmTree)>) {
    if let Some(("And", _, args)) = spine(t)
        && let &[a, b] = args.as_slice()
    {
        let (a, b) = (a.clone(), b.clone());
        let part = |side: &str| apps(konst(side), [a.clone(), b.clone(), p.clone()]);
        split_and(part("And.left"), &a, out);
        split_and(part("And.right"), &b, out);
    } else {
        out.push((p, t.clone()));
    }
}

/// The fact `f`, proved by `g`, at the constructor's value `v` of each
/// variable `x` whose model it reads that a fact `x = v` of `known` gives
/// (`logic.match.refine`: the substitution is `forward` along `x = v`):
/// the arm's value read into what a call's `gives` stated of its result.
/// `None` if it reads none.
fn case_value_of(
    known: &[(c::TmTree, c::TmTree)],
    g: &c::TmTree,
    f: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree)> {
    let (mut g, mut f) = (g.clone(), f.clone());
    let mut changed = false;
    for (h, b) in known {
        let Some(("Eq", [1], args)) = spine(b) else {
            continue;
        };
        let [ty, c::TmTree::Var { x }, v] = args.as_slice() else {
            continue;
        };
        if v.any_var(&|y| y == x) || !constructor_headed(v) || !model_of_var(&f, x) {
            continue;
        }
        let Some(body) = abstract_var(&f, x, 1) else {
            continue;
        };
        let var = c::TmTree::Var { x: x.clone() };
        g = forward(ty, &var, v, h, body, g);
        f = f.subst(&[(x.clone(), (*v).clone())]);
        changed = true;
    }
    changed.then_some((g, f))
}

/// Whether `t` reads the model of the variable `x`, `M[x]`: what a fact
/// about a value the program matched on states (a call's `gives`).
fn model_of_var(t: &c::TmTree, x: &str) -> bool {
    match t {
        c::TmTree::Model { t, .. } | c::TmTree::Cases { t, .. } => {
            matches!(&**t, c::TmTree::Var { x: y } if y == x)
        }
        c::TmTree::App { f, a } => model_of_var(f, x) || model_of_var(a, x),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            model_of_var(domain, x) || model_of_var(body, x)
        }
        c::TmTree::LetE { ty, value, body } => {
            model_of_var(ty, x) || model_of_var(value, x) || model_of_var(body, x)
        }
        c::TmTree::Field { t, .. } => model_of_var(t, x),
        c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => {
            values.iter().any(|v| model_of_var(v, x))
        }
        _ => false,
    }
}

/// An equality between records entails the equality of corresponding
/// fields (logic.hole.fact). Restrict substitution to those projections.
/// In particular a second, bare occurrence must not travel with a field.
fn only_projected(k: &c::kernel::Kernel<'_>, t: &c::TmTree, goal: &c::TmTree) -> bool {
    use c::TmTree as T;
    match goal {
        T::Field { t: base, .. } if **base == *t => true,
        T::App { f, a } if goal != t => {
            if **a == *t {
                // Logical records project with a one-constructor recursor.
                // The arm must simply select a field, not compute a result.
                let Some((rec, [1], args)) = spine(f) else {
                    return false;
                };
                let Some(name) = rec.strip_suffix(".rec") else {
                    return false;
                };
                let Some(ind) = k.inductives().find(|ind| ind.name == name) else {
                    return false;
                };
                if ind.ctors.len() != 1 || args.len() != ind.params as usize + 2 || occurs(t, f) {
                    return false;
                }
                let mut arm = args[ind.params as usize + 1];
                let mut fields = 0;
                while let T::Lam { body, .. } = arm {
                    fields += 1;
                    arm = body;
                }
                matches!(arm, T::Bound { i } if *i < fields)
            } else {
                only_projected(k, t, f) && only_projected(k, t, a)
            }
        }
        _ => !occurs(t, goal),
    }
}

/// Distinguish a pattern from an arbitrary constant application. In
/// particular, knowing x = f(y) never opens f or installs a rewrite.
fn case_pattern(k: &c::kernel::Kernel<'_>, v: &c::TmTree) -> bool {
    use c::TmTree as T;
    if matches!(v, T::Record { .. } | T::Variant { .. } | T::Nat { .. }) {
        return true;
    }
    let Some((name, _, args)) = spine(v) else {
        return false;
    };
    match name {
        "Bool.true" | "Bool.false" | "Nat.zero" => args.is_empty(),
        "Nat.succ" | "Int.ofNat" | "Int.negSucc" => args.len() == 1,
        _ => k
            .inductives()
            .any(|ind| ind.ctors.iter().any(|ctor| ctor.name == name)),
    }
}

/// A struct or variant value, or a constant applied to terms.
fn constructor_headed(v: &c::TmTree) -> bool {
    let mut head = v;
    while let c::TmTree::App { f, .. } = head {
        head = f;
    }
    matches!(
        head,
        c::TmTree::Const { .. } | c::TmTree::Record { .. } | c::TmTree::Variant { .. }
    )
}

/// A proof of `body` at `v` from `p`, a proof of it at `t`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `h`.
pub(super) fn forward(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let motive = c::TmTree::Lam {
        domain: Box::new(ty.clone()),
        body: Box::new(c::TmTree::Lam {
            domain: Box::new(c::tree::eq(
                ty.clone(),
                t.clone(),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(body),
        }),
    };
    apps(
        c::tree::c("Eq.rec", &[0, 1]),
        [ty.clone(), t.clone(), motive, p, v.clone(), h.clone()],
    )
}

/// A goal that converts to `True`.
fn trivial(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, goal);
    let t = prop(st, &konst("True"));
    k.conv(st, l, &a, &t).then(|| konst("True.intro"))
}

/// The facts `t = v` with `v` closed, each with its type and proof: an
/// equation, or a `bool` place's test.
fn equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree, c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        let h = c::TmTree::Var { x: h.clone() };
        match prop_of(st, b) {
            Some(c::TmTree::IsBool { t, value }) => {
                // The decider of an equation at `true` is also the equation,
                // by the decider's `sound` lemma.
                if value
                    && let Some((decider, prop)) = deciders::read(k, st, &t)
                    && let Some([ty, x, y]) = equation_of(&prop)
                    && closed(y)
                {
                    let sound = decider.sound(h.clone());
                    out.push((ty.clone(), x.clone(), y.clone(), sound));
                }
                out.push((konst("Bool"), (*t).clone(), bool_const(value), h))
            }
            Some(r#type) => {
                if let Some(("Eq", levels, args)) = spine(&r#type)
                    && levels == [1]
                    && let [ty, t, v] = args.as_slice()
                    && closed(v)
                {
                    out.push(((*ty).clone(), (*t).clone(), (*v).clone(), h));
                }
            }
            _ => {}
        }
    }
    out
}

/// `C t1 .. tn = C v1 .. vn` where the goal's left side converts to
/// `C t1 .. tn`: each `vi` that a fact `ti = vi` gives is replaced by its
/// `ti`, the others kept, and the facts transport `C v1 .. vn = C v1 .. vn`
/// to it one at a time. A struct's model meets a pattern with literal
/// fields this way (`ops.match.named`).
fn congruence(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [ty, _, rhs] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    let mut parts = vec![];
    let mut head = *rhs;
    while let c::TmTree::App { f, a } = head {
        parts.push((**a).clone());
        head = f;
    }
    if !matches!(head, c::TmTree::Const { .. }) || parts.is_empty() {
        return None;
    }
    parts.reverse();
    let facts = equations(k, st, l);
    let mut state = parts.clone();
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*rhs).clone()]);
    let mut any = false;
    for i in 0..parts.len() {
        let Some((fty, t, v, h)) = facts
            .iter()
            .find(|f| f.1 != parts[i] && same(k, st, l, &f.2, &parts[i]))
        else {
            continue;
        };
        let mut with = state.clone();
        with[i] = c::TmTree::Bound { i: 1 };
        let body = c::tree::eq((*ty).clone(), apps(head.clone(), with), (*rhs).clone());
        proof = transport(fty, t, v, h, body, proof);
        state[i] = t.clone();
        any = true;
    }
    if !any {
        return None;
    }
    let unfolded = prop(
        st,
        &c::tree::eq((*ty).clone(), apps(head.clone(), state), (*rhs).clone()),
    );
    let a = prop(st, goal);
    k.conv(st, l, &a, &unfolded).then_some(proof)
}

/// `t` with the variable `x` replaced by the binder index `depth` (counted
/// from where `t` stands), shifting under `t`'s own binders; `None` where
/// `t` has a form this walk does not look into.
pub(super) fn abstract_var(t: &c::TmTree, x: &str, depth: u32) -> Option<c::TmTree> {
    abstract_term(t, &c::TmTree::Var { x: x.to_string() }, depth)
}

/// `t` with each occurrence of `target`, a term with no loose binder,
/// replaced by the binder `depth`.
pub(super) fn abstract_term(t: &c::TmTree, target: &c::TmTree, depth: u32) -> Option<c::TmTree> {
    super::binding::bind(t.clone(), &|u| (u == target).then_some(depth))
}

/// `P` of `P -> False`.
pub(super) fn negation(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Pi { domain, body } if **body == konst("False") => Some(domain),
        _ => None,
    }
}

fn goal_domain(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Pi { domain, .. } => Some(domain),
        _ => None,
    }
}

/// `t` mentions a binder index `depth` or more, or has a form this walk
/// does not look into.
fn loose_bound(t: &c::TmTree, depth: u32) -> bool {
    match t {
        c::TmTree::Bound { i } => *i >= depth,
        c::TmTree::Var { .. }
        | c::TmTree::Const { .. }
        | c::TmTree::Nat { .. }
        | c::TmTree::Sort { .. } => false,
        c::TmTree::App { f, a } => loose_bound(f, depth) || loose_bound(a, depth),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            loose_bound(domain, depth) || loose_bound(body, depth + 1)
        }
        _ => true,
    }
}

pub(super) fn bool_const(b: bool) -> c::TmTree {
    konst(if b { "Bool.true" } else { "Bool.false" })
}

/// No local and no hole: the goal's truth does not depend on the run.
fn closed(t: &c::TmTree) -> bool {
    !t.any_var(&|_| true) && t.holes().is_empty()
}

pub(super) fn konst(name: &str) -> c::TmTree {
    c::tree::c(name, &[])
}

/// The head constant of `t` and its arguments.
pub(super) fn spine(t: &c::TmTree) -> Option<(&str, &[u32], Vec<&c::TmTree>)> {
    let mut args = Vec::new();
    let mut f = t;
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::TmTree::Const { name, levels } => Some((name, levels, args)),
        _ => None,
    }
}

/// The goal under the opened match facts. A fact that is a `match` on
/// a value the enclosing cases matched (a relation's body, read on
/// `self` where `self` is `V(a0, a1)`) is moved to that value and
/// restated as the arm it computes to, by iota alone: no definition is
/// opened (`logic.hole.fact`). The restated fact's proof is the moved
/// fact, which conversion accepts. A match still stuck on a value
/// computes nothing. One round only: opened facts are not opened again.
fn open_matches(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    if l.iter().any(|(x, _)| x.starts_with("$open.")) {
        return None;
    }
    let mut opened = Vec::new();
    // the values the enclosing cases matched (`self` is `V(a0, a1)`)
    let eqs = case_values(st, l);
    for (x, a) in l {
        let Some(p) = prop_of(st, a) else { continue };
        if !spine(&p).is_some_and(|(h, _, _)| h.ends_with(".rec")) {
            continue;
        }
        let (p, pf) = along_values(&p, c::tree::var(x), &eqs);
        let mut t = p.clone();
        while spine(&t).is_some_and(|(h, _, _)| h.ends_with(".rec"))
            && let Some(r) = reduce_head(k, st, l, &t)
        {
            t = r;
        }
        // a snapshot's payload, read off the pair it is written as
        let t = pair_parts(&t);
        // a match left stuck on its value does not compute
        if (t != p || pf != c::tree::var(x))
            && !spine(&t).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        {
            opened.push((format!("$open.{}", opened.len()), t, pf));
        }
    }
    if opened.is_empty() {
        return None;
    }
    let mut inner = l.to_vec();
    for (x, f, _) in &opened {
        inner.push((x.clone(), prop(st, f)));
    }
    let mut p = solve_t(k, st, &inner, goal)?;
    for (x, f, pf) in opened.iter().rev() {
        p = c::TmTree::LetE {
            ty: Box::new(f.clone()),
            value: Box::new(pf.clone()),
            body: Box::new(super::binding::var(p, x)?),
        };
    }
    Some(p)
}

/// `t` with each `PSigma.fst`/`PSigma.snd` of a written pair read as the
/// part it projects (iota on the pair; conversion agrees).
fn pair_parts(t: &c::TmTree) -> c::TmTree {
    let t = match t {
        c::TmTree::App { f, a } => c::TmTree::App {
            f: Box::new(pair_parts(f)),
            a: Box::new(pair_parts(a)),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: Box::new(pair_parts(domain)),
            body: Box::new(pair_parts(body)),
        },
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: Box::new(pair_parts(domain)),
            body: Box::new(pair_parts(body)),
        },
        t => return t.clone(),
    };
    if let Some((which @ ("PSigma.fst" | "PSigma.snd"), _, args)) = spine(&t)
        && let [_, _, m] = args.as_slice()
        && let Some(("PSigma.mk", _, parts)) = spine(m)
        && let [_, _, x, y] = parts.as_slice()
    {
        return if which == "PSigma.fst" {
            (*x).clone()
        } else {
            (*y).clone()
        };
    }
    t
}

/// `p`, with proof `pf`, moved along the equations `eqs` it names, as
/// [`along`] moves a fact; an equation whose value sits inside a proof is
/// left alone.
fn along_values(p: &c::TmTree, pf: c::TmTree, eqs: &[Equation]) -> (c::TmTree, c::TmTree) {
    let (mut cur, mut pf) = (p.clone(), pf);
    for _ in 0..eqs.len() {
        let mut again = false;
        for e in eqs {
            let Some(at) = abstract_outside_proofs(&cur, &e.call, 0) else {
                continue;
            };
            if at == cur {
                continue;
            }
            let Some(body) = abstract_outside_proofs(&cur, &e.call, 1) else {
                continue;
            };
            pf = forward(&e.ty, &e.call, &e.to, &e.h, body, pf);
            cur = super::holes::instantiate(&at, &e.to);
            again = true;
        }
        if !again {
            break;
        }
    }
    (cur, pf)
}

/// `Eq.refl.{1} Bool b`, the certificate that a decider returned `b`.
fn decided_as(b: bool) -> c::TmTree {
    apps(
        c::tree::c("Eq.refl", &[1]),
        [c::tree::bool_ty(), bool_const(b)],
    )
}

/// During elaboration, parameters can still be de Bruijn indices.
/// Ordinary search sees them only after opening those binders.
fn closed_computation(goal: &c::TmTree) -> bool {
    let mut open = false;
    let read = super::binding::visit(goal, 0, &mut |u, depth| {
        open |= matches!(u, c::TmTree::Bound { i } if *i >= depth);
        open
    });
    read.is_some() && !open && closed(goal)
}

/// What evaluation says of a goal, where only the prelude is known.
pub(super) enum Computed {
    Proof(c::TmTree),
    No,
    /// The goal names the program's own logic: [`computed`] tells, once that
    /// is admitted.
    Later,
}

/// `logic.prove.procedure`: the caller supplies the proposition after
/// explicit rewrites. Computation uses no local facts or proof search.
/// Core still checks the final proof after filling the current-value slots.
pub(super) fn by_compute(goal: &c::TmTree) -> Computed {
    // Share one prelude environment across all the closed alternatives.
    let mut environment = None;
    let mut later = false;
    let proof = compute_branch(goal, &mut |claim, proof| {
        let (st, admission) = environment.get_or_insert_with(|| {
            let mut st = Box::new(c::new_store());
            let admission = c::kernel::Admission::new_after(&mut st, c::prelude(), c::prelude());
            (st, admission)
        });
        let expected = prop(st, claim);
        let k = admission.view();
        if has_type(k, st, &[], proof, &expected) {
            return true;
        }
        // Client constants are unknown in the prelude. Only a proposition
        // that checks here has its answer here.
        let sort = prop(st, &c::TmTree::Sort { u: 0 });
        later |= !has_type(k, st, &[], claim, &sort);
        false
    });
    match proof {
        _ if later => Computed::Later,
        Some(proof) => Computed::Proof(proof),
        None => Computed::No,
    }
}

/// [`by_compute`] where the program's logic is admitted.
fn computed(k: &c::kernel::Kernel<'_>, st: &mut Store, goal: &c::TmTree) -> Option<c::TmTree> {
    compute_branch(goal, &mut |claim, proof| {
        let claim = prop(st, claim);
        has_type(k, st, &[], proof, &claim)
    })
}

/// The proof of `goal` that evaluation gives, by its parts. `verify` says
/// whether a term proves a closed part.
fn compute_branch(
    goal: &c::TmTree,
    verify: &mut impl FnMut(&c::TmTree, &c::TmTree) -> bool,
) -> Option<c::TmTree> {
    if closed_computation(goal)
        && let Some(t) = compute(goal)
    {
        return verify(goal, &t).then_some(t);
    }
    let (head, levels, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("Eq", [ty, x, y]) if super::opening::same_site(x, y) => Some(apps(
            c::tree::c("Eq.refl", levels),
            [(*ty).clone(), (*x).clone()],
        )),
        ("Nat.le", [x, y]) if super::opening::same_site(x, y) => {
            Some(c::tree::app(konst("Nat.le.refl"), (*x).clone()))
        }
        ("And", [p, q]) => Some(apps(
            konst("And.intro"),
            [
                (*p).clone(),
                (*q).clone(),
                compute_branch(p, verify)?,
                compute_branch(q, verify)?,
            ],
        )),
        ("Or", [p, q]) => {
            let (intro, proof) = match compute_branch(p, verify) {
                Some(left) => ("Or.inl", left),
                None => ("Or.inr", compute_branch(q, verify)?),
            };
            Some(apps(konst(intro), [(*p).clone(), (*q).clone(), proof]))
        }
        _ => None,
    }
}

/// A proof of the closed proposition `goal` by its deciders, when the
/// prelude has one for its form: `True`, `And`, a comparison
/// ([`deciders::of`]), the value of a `bool`, and the negation of a
/// comparison, by the decider's `refute` lemma at `false`.
fn compute(goal: &c::TmTree) -> Option<c::TmTree> {
    if let c::TmTree::Pi { domain, body } = goal
        && **body == konst("False")
    {
        return Some(deciders::of(domain)?.refute(decided_as(false)));
    }
    if let Some(decider) = deciders::of(goal) {
        return Some(decider.sound(decided_as(true)));
    }
    let (head, _, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("True", []) => Some(konst("True.intro")),
        ("Eq", [ty, _, value]) if **ty == konst("Bool") => Some(apps(
            c::tree::c("Eq.refl", &[1]),
            [(*ty).clone(), (*value).clone()],
        )),
        ("And", [p, q]) => Some(apps(
            konst("And.intro"),
            [(*p).clone(), (*q).clone(), compute(p)?, compute(q)?],
        )),
        _ => None,
    }
}

/// Marks, in the facts of a search, that a side of a fact is being tested
/// (`logic.hole.ruled-out`), which looks for `False` without testing the
/// sides of further facts. It has the type `Nat`, so no proof can use it.
const TESTED: &str = "$tested";

/// Whether the search under `l` tests a side of a fact.
fn testing(l: &[(String, c::LogicalTy)]) -> bool {
    l.iter().rev().any(|(x, _)| x == TESTED)
}

/// What is asked of one side of a fact that has two, its case among the
/// facts: that it contradicts the others, or the goal.
#[derive(Clone, Copy)]
enum Ask {
    Contradiction,
    Goal,
}

impl Ask {
    /// The goal under `inner`, which is `l` and one case of a fact of it:
    /// from `False`, or by the search itself.
    fn answer(
        self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        inner: &[(String, c::LogicalTy)],
        goal: &c::TmTree,
    ) -> Option<c::TmTree> {
        match self {
            Ask::Goal => solve_with_new(k, st, l, inner, goal),
            Ask::Contradiction => {
                let mut inner = inner.to_vec();
                inner.push((TESTED.into(), prop(st, &konst("Nat"))));
                let p = solve_with_new(k, st, l, &inner, &konst("False"))?;
                Some(apps(c::tree::c("False.elim", &[0]), [goal.clone(), p]))
            }
        }
    }
}

/// How a fact that has two sides is used.
#[derive(Clone, Copy)]
enum Use {
    /// By the side that is left where the other facts rule one out.
    SideLeft,
    /// By cases, which a hole does not do: only to tell the programmer that
    /// they would prove the goal ([`split_needed`]).
    EachSide,
}

/// What a fact that has two sides gives: `None` where both are open, and
/// otherwise the search for the goal in the side that is left. That search
/// has everything the facts say, so where it fails no further fact is
/// taken apart.
type Taken<T> = Option<Option<T>>;

/// The two cases of a fact, `false` and `true`, where the other facts rule
/// one of them out (`logic.hole.ruled-out`). The goal is searched for in
/// the case that is left and nowhere else, so a fact with two open sides
/// proves nothing here.
fn ruled_out(
    st: &mut Store,
    sides: Use,
    mut case: impl FnMut(&mut Store, bool, Ask) -> Option<c::TmTree>,
) -> Taken<(c::TmTree, c::TmTree)> {
    if let Use::EachSide = sides {
        let no = case(st, false, Ask::Goal)?;
        return Some(Some((no, case(st, true, Ask::Goal)?)));
    }
    if let Some(no) = case(st, false, Ask::Contradiction) {
        return Some(case(st, true, Ask::Goal).map(|yes| (no, yes)));
    }
    let yes = case(st, true, Ask::Contradiction)?;
    Some(case(st, false, Ask::Goal).map(|no| (no, yes)))
}

/// `l` with the fact `h` set aside where it is a hypothesis: another entry
/// may mention it. A part of one stays: the other parts are facts too.
fn without(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    h: &c::TmTree,
) -> Vec<(String, c::LogicalTy)> {
    l.iter()
        .map(|(y, a)| {
            let used = matches!(h, c::TmTree::Var { x } if x == y);
            let a = if used { set_aside(st, a) } else { a.clone() };
            (y.clone(), a)
        })
        .collect()
}

/// Whether `l` has a branch `fun e: d = v => P` of a logical `if`, which
/// [`cases`] leaves there: the condition's value and `P` under it.
fn taken(st: &Store, l: &[(String, c::LogicalTy)], branch: &c::TmTree) -> bool {
    let c::TmTree::Lam { domain, body } = branch else {
        return false;
    };
    l.windows(2).any(|pair| {
        let [(x, condition), (_, fact)] = pair else {
            return false;
        };
        prop_of(st, condition).is_some_and(|t| t == **domain)
            && prop_of(st, fact).is_some_and(|t| {
                t == super::holes::instantiate(body, &c::TmTree::Var { x: x.clone() })
            })
    })
}

/// The goal from a fact that is a logical `if` (`logic.if`), one of whose
/// branches the other facts rule out (`logic.hole.ruled-out`): the fact
/// `h : Bool.rec M F T c (refl c)` (the `if` on the decider `c`, each
/// branch under the decision) gives, in each case of `c`, that branch's
/// proposition and the decision, in place of `h`.
fn cases(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
    sides: Use,
) -> Taken<c::TmTree> {
    use super::holes::shift;
    for (h, r#type) in known {
        let Some(("Bool.rec", [1], _)) = spine(r#type) else {
            continue;
        };
        // the fact at the values the program matched its results on
        let (fact, r#type) =
            case_value_of(known, h, r#type).unwrap_or_else(|| (h.clone(), r#type.clone()));
        let Some(("Bool.rec", [1], args)) = spine(&r#type) else {
            continue;
        };
        let [m, f, t, d, e] = args.as_slice() else {
            continue;
        };
        if [f, t].into_iter().any(|branch| taken(st, l, branch)) {
            continue;
        }
        let rest = without(st, l, h);
        // The case of `d` at `b`, from its branch `fun e: d = b => P`.
        let branch = |st: &mut Store, value: bool, ask: Ask| -> Option<c::TmTree> {
            let c::TmTree::Lam { domain, body } = (if value { t } else { f }) else {
                return None;
            };
            let n = fresh(l, &["$case", "$fact"]);
            let (x, y) = (format!("$case{n}"), format!("$fact{n}"));
            let fact = super::holes::instantiate(body, &c::TmTree::Var { x: x.clone() });
            let mut inner = rest.clone();
            inner.push((x.clone(), prop(st, domain)));
            inner.push((y.clone(), prop(st, &fact)));
            // each field of an equation of the case between values of one
            // constructor, which the facts after it may need
            let mut fact_parts = vec![];
            split_and(c::TmTree::Var { x: y.clone() }, &fact, &mut fact_parts);
            // only an equation with a constructor written on one side
            fact_parts.retain(|(_, t)| {
                matches!(spine(t), Some(("Eq", [1], args))
                    if args.len() == 3 && (constructor_headed(args[1]) || constructor_headed(args[2])))
            });
            let fields = injections_of(k, st, &inner, &fact_parts);
            let names: Vec<String> = (0..fields.len()).map(|i| format!("{y}.{i}")).collect();
            for (z, (_, q)) in names.iter().zip(&fields) {
                inner.push((z.clone(), prop(st, q)));
            }
            let p = apply_facts(ask.answer(k, st, l, &inner, goal)?, names, fields)?;
            let under = c::TmTree::Lam {
                domain: Box::new(fact),
                body: Box::new(super::binding::var(p, &y)?),
            };
            Some(c::TmTree::Lam {
                domain: domain.clone(),
                body: Box::new(super::binding::var(under, &x)?),
            })
        };
        let Some(found) = ruled_out(st, sides, branch) else {
            continue;
        };
        let Some((no, yes)) = found else {
            return Some(None);
        };
        // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e -> goal`
        let motive = c::TmTree::Lam {
            domain: Box::new(c::tree::bool_ty()),
            body: Box::new(c::TmTree::Pi {
                domain: Box::new(c::tree::eq(
                    c::tree::bool_ty(),
                    shift(d, 1),
                    c::TmTree::Bound { i: 0 },
                )),
                body: Box::new(c::TmTree::Pi {
                    domain: Box::new(apps(
                        c::tree::c("Bool.rec", &[1]),
                        [
                            shift(m, 2),
                            shift(f, 2),
                            shift(t, 2),
                            c::TmTree::Bound { i: 1 },
                            c::TmTree::Bound { i: 0 },
                        ],
                    )),
                    body: Box::new(shift(goal, 3)),
                }),
            }),
        };
        let proof = apps(
            c::tree::c("Bool.rec", &[0]),
            [motive, no, yes, (*d).clone(), (*e).clone(), fact],
        );
        return Some(Some(proof));
    }
    None
}

/// The goal from a disjunction in scope, `h : P || Q`, one of whose sides
/// the other facts rule out (`logic.hole.ruled-out`): from the other side
/// in place of `h` (`Or.elim`). A disjunction one of whose sides is already
/// in scope is left alone: that side adds nothing, and a disjunction
/// derived again from it (forward from the facts the case keeps) would be
/// taken apart again without end.
fn or_cases(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
    sides: Use,
) -> Taken<c::TmTree> {
    for (either, u) in known.iter().rev() {
        let Some(("Or", _, args)) = spine(u) else {
            continue;
        };
        let [p, q] = args.as_slice() else {
            continue;
        };
        let rest = without(st, l, either);
        if [p, q].into_iter().any(|side| {
            let a = prop(st, side);
            fact(k, st, &rest, &a).is_some()
        }) {
            continue;
        }
        let case = |st: &mut Store, second: bool, ask: Ask| -> Option<c::TmTree> {
            let side: &c::TmTree = if second { q } else { p };
            let h = format!("$side{}", fresh(l, &["$side"]));
            let mut inner = rest.clone();
            inner.push((h.clone(), prop(st, side)));
            let proof = ask.answer(k, st, l, &inner, goal)?;
            Some(c::TmTree::Lam {
                domain: Box::new(side.clone()),
                body: Box::new(super::binding::var(proof, &h)?),
            })
        };
        let Some(found) = ruled_out(st, sides, case) else {
            continue;
        };
        return Some(found.map(|(left, right)| {
            apps(
                konst("Or.elim"),
                [
                    (*p).clone(),
                    (*q).clone(),
                    goal.clone(),
                    either.clone(),
                    left,
                    right,
                ],
            )
        }));
    }
    None
}

/// The fact whose two cases would each prove the goal, where a hole fails
/// for that reason: a hole does not try two cases (`logic.hole.ruled-out`).
fn split_needed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let known = facts(k, st, l);
    let split = known.iter().find(|&fact| {
        let one = std::slice::from_ref(fact);
        cases(k, st, l, goal, one, Use::EachSide).is_some()
            || or_cases(k, st, l, goal, one, Use::EachSide).is_some()
    });
    split.map(|(h, _)| h.clone())
}

/// What the program can write where [`split_needed`] finds `fact`.
/// `names` has the program's name of each local that goes by another here.
pub(super) fn split_advice(fact: &c::TmTree, names: &[(String, String)]) -> String {
    let named = match fact {
        c::TmTree::Var { x } => match names.iter().find(|(local, _)| local == x) {
            Some((_, name)) => Some(name),
            None => (!x.contains('$')).then_some(x),
        },
        _ => None,
    };
    let fact = named.map_or("a fact in scope".to_owned(), |x| format!("the fact `{x}`"));
    format!(
        "it holds in each case of {fact}, but `_` does not try two cases; \
         write an `if` on the condition of that fact, or a `match` on it where it is \
         a `||`, with the proof in each branch"
    )
}

/// A goal `X = Y` on `Bool` at the value of a `Bool` atom `b` of `X` or
/// `Y` that a fact in scope states something of (`b = true` in it, or `b`
/// under the connectives of a fact `Z = true`) and that no fact decides
/// yet, where the facts rule its other value out (`logic.hole.ruled-out`):
/// `Bool.rec` at `fun x => b = x -> F[x] -> goal[x]` and `Eq.refl b`, the
/// connective facts `F` over `b` carried at its value, where they compute.
/// `a == b` on `bool` is read from its decider `!(a ^ b)`
/// (`core.check.prim`).
/// A disjunction `P || Q` at the value of a `Bool` atom of a `bool` fact in
/// scope, the facts that mention it carried along at its value
/// (`Bool.rec` at `fun x => b = x -> F[x] -> goal`).
fn bool_split(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Taken<c::TmTree> {
    fn atoms<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
        match spine(t) {
            Some(("Bool.not" | "Bool.and" | "Bool.or" | "Bool.xor", _, args)) => {
                for a in args {
                    atoms(a, out);
                }
            }
            Some(("Bool.true" | "Bool.false", _, _)) => {}
            _ => {
                if !out.contains(&t) {
                    out.push(t)
                }
            }
        }
    }
    // `X = Y` on `Bool`: a fact of the connectives over atoms, which each
    // case of an atom carries at its value
    fn connective_fact(u: &c::TmTree) -> Option<(&c::TmTree, &c::TmTree)> {
        let Some(("Eq", [1], args)) = spine(u) else {
            return None;
        };
        let [ty, x, y] = args.as_slice() else {
            return None;
        };
        (**ty == c::tree::bool_ty()).then_some((*x, *y))
    }
    // A `bool` equation splits on its own atoms; a disjunction on the
    // atoms of a `bool` fact, whose cases each decide one side.
    let mut found = vec![];
    let disjunction = matches!(spine(goal), Some(("Or", _, _)));
    match spine(goal) {
        Some(("Eq", [1], args)) if args.len() == 3 && *args[0] == c::tree::bool_ty() => {
            atoms(args[1], &mut found);
            atoms(args[2], &mut found);
        }
        Some(("Or", _, args)) if args.len() == 2 => {
            for (_, u) in known {
                if let Some(("Eq", [1], args)) = spine(u)
                    && let [ty, x, v] = args.as_slice()
                    && **ty == c::tree::bool_ty()
                    && matches!(spine(v), Some(("Bool.true" | "Bool.false", _, _)))
                {
                    atoms(x, &mut found);
                }
            }
        }
        _ => return None,
    }
    let is = |b: &c::TmTree, v: bool| c::tree::eq(c::tree::bool_ty(), b.clone(), bool_const(v));
    // an atom among a connective fact's atoms
    let in_connective = |b: &c::TmTree, u: &c::TmTree| {
        connective_fact(u).is_some_and(|(x, y)| {
            let mut xs = vec![];
            atoms(x, &mut xs);
            atoms(y, &mut xs);
            xs.contains(&b)
        })
    };
    let mut open = found.into_iter().filter(|b| {
        let (yes, no) = (is(b, true), is(b, false));
        let constant = |t: &c::TmTree| matches!(spine(t), Some(("Bool.true" | "Bool.false", _, _)));
        let decides = |u: &c::TmTree| {
            *u == yes
                || *u == no
                || connective_fact(u)
                    .is_some_and(|(x, y)| x == *b && constant(y) || y == *b && constant(x))
        };
        !known.iter().any(|(_, u)| decides(u))
            && (disjunction
                || known
                    .iter()
                    .any(|(_, u)| occurs(&yes, u) || in_connective(b, u)))
    });
    // For a disjunction, the facts that mention `b` are taken along at its
    // value, so `a || c` reads `c` alone; for an equation, the connective
    // facts over it, which then compute.
    open.find_map(|b| {
        let carried = known
            .iter()
            .filter(|(_, u)| {
                if disjunction {
                    occurs(b, u)
                } else {
                    in_connective(b, u)
                }
            })
            .cloned()
            .collect();
        at_value(k, st, l, goal, b, carried)
    })
}

/// The goal at the value of the `Bool` atom `b`, whose other value the
/// facts rule out: `Bool.rec` at `fun x => b = x -> F[x] -> goal[x]` and
/// `Eq.refl b`, where `carried` are the facts `F` with their proofs.
fn at_value(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    b: &c::TmTree,
    carried: Vec<(c::TmTree, c::TmTree)>,
) -> Taken<c::TmTree> {
    // at `b`'s value, with the connectives whose operands are then all
    // constants computed (the kernel's conversion unfolds them)
    let at = |u: &c::TmTree, v: &c::TmTree| -> Option<c::TmTree> {
        Some(fold_bool(&super::holes::instantiate(
            &abstract_term(u, b, 0)?,
            v,
        )))
    };
    // `b = v -> F1[v] -> .. -> goal`, its hypotheses named `names`.
    let premises = |v: &c::TmTree| -> Option<Vec<c::TmTree>> {
        let mut ps = vec![c::tree::eq(c::tree::bool_ty(), b.clone(), v.clone())];
        for (_, u) in &carried {
            ps.push(at(u, v)?);
        }
        Some(ps)
    };
    let close = |ps: &[c::TmTree],
                 names: &[String],
                 mut body: c::TmTree,
                 binder: bool|
     -> Option<c::TmTree> {
        for (p, x) in ps.iter().zip(names).rev() {
            let inner = super::binding::var(body, x)?;
            body = if binder {
                c::TmTree::Lam {
                    domain: Box::new(p.clone()),
                    body: Box::new(inner),
                }
            } else {
                c::TmTree::Pi {
                    domain: Box::new(p.clone()),
                    body: Box::new(inner),
                }
            };
        }
        Some(body)
    };
    let n = fresh(l, &["$split"]);
    let names: Vec<String> = (0..=carried.len())
        .map(|i| format!("$split{n}.{i}"))
        .collect();
    let branch = |st: &mut Store, v: bool, ask: Ask| -> Option<c::TmTree> {
        let ps = premises(&bool_const(v))?;
        let mut inner = l.to_vec();
        for (x, p) in names.iter().zip(&ps) {
            inner.push((x.clone(), prop(st, p)));
        }
        let p = ask.answer(k, st, l, &inner, &at(goal, &bool_const(v))?)?;
        close(&ps, &names, p, true)
    };
    let Some((no, yes)) = ruled_out(st, Use::SideLeft, branch)? else {
        return Some(None);
    };
    // `fun x: Bool => b = x -> F1[x] -> .. -> goal`
    let x = format!("$split{n}.x");
    let motive_body = close(
        &premises(&c::TmTree::Var { x: x.clone() })?,
        &names,
        at(goal, &c::TmTree::Var { x: x.clone() })?,
        false,
    )?;
    let motive = c::TmTree::Lam {
        domain: Box::new(c::tree::bool_ty()),
        body: Box::new(super::binding::var(motive_body, &x)?),
    };
    let refl = apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), b.clone()]);
    Some(Some(apps(
        c::tree::c("Bool.rec", &[0]),
        [motive, no, yes, b.clone(), refl]
            .into_iter()
            .chain(carried.iter().map(|(h, _)| h.clone())),
    )))
}

/// `t` with each `Bool.not`, `Bool.and`, `Bool.or` and `Bool.xor` whose
/// operands are constants replaced by its value, innermost first.
fn fold_bool(t: &c::TmTree) -> c::TmTree {
    let c::TmTree::App { f, a } = t else {
        return t.clone();
    };
    let t = c::tree::app(fold_bool(f), fold_bool(a));
    let constant = |x: &c::TmTree| match spine(x) {
        Some(("Bool.true", _, a)) if a.is_empty() => Some(true),
        Some(("Bool.false", _, a)) if a.is_empty() => Some(false),
        _ => None,
    };
    let value = match spine(&t) {
        Some(("Bool.not", _, args)) if args.len() == 1 => constant(args[0]).map(|x| !x),
        Some((op @ ("Bool.and" | "Bool.or" | "Bool.xor"), _, args)) if args.len() == 2 => {
            match (constant(args[0]), constant(args[1])) {
                (Some(x), Some(y)) => Some(match op {
                    "Bool.and" => x && y,
                    "Bool.or" => x || y,
                    _ => x != y,
                }),
                _ => None,
            }
        }
        _ => None,
    };
    value.map_or(t, bool_const)
}

/// `!(p && q)` from `!p`, else from `!q`: `fun h => n (And.left h)`.
fn not_both(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let c::TmTree::Pi { domain, body } = goal else {
        return None;
    };
    if **body != konst("False") {
        return None;
    }
    let Some(("And", _, args)) = spine(domain) else {
        return None;
    };
    let [p, q] = args.as_slice() else {
        return None;
    };
    let not = |t: &c::TmTree| c::TmTree::Pi {
        domain: Box::new(t.clone()),
        body: Box::new(konst("False")),
    };
    let (side, n) = match derive_t(k, st, l, &not(p)) {
        Some(n) => ("And.left", n),
        None => ("And.right", derive_t(k, st, l, &not(q))?),
    };
    let part = apps(
        konst(side),
        [(*p).clone(), (*q).clone(), c::TmTree::Bound { i: 0 }],
    );
    Some(c::TmTree::Lam {
        domain: domain.clone(),
        body: Box::new(c::tree::app(super::holes::shift(&n, 1), part)),
    })
}

/// Any goal from facts `n : P -> False` and `p : P` both in scope (the
/// negation of a comparison its decider refuted, and the comparison).
/// A value whose head reduction (no unfolding) is a constructor of an
/// inductive type of the program, at its parameters and fields.
struct CtorValue<'p> {
    ind: &'p proverb_core::proof_kernel::Inductive,
    ctor: usize,
    params: Vec<c::TmTree>,
    fields: Vec<c::TmTree>,
    /// the fields as written, where the value was written as this
    /// constructor applied: what an equation of a field states
    written: Option<Vec<c::TmTree>>,
}

impl<'p> CtorValue<'p> {
    fn of(
        k: &c::kernel::Kernel<'p>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        t: &c::TmTree,
    ) -> Option<Self> {
        let as_written = t;
        let t = reduce_head(k, st, l, t).unwrap_or_else(|| t.clone());
        let (name, _, args) = spine(&t)?;
        let (ind, ctor, n) = k.inductives().find_map(|ind| {
            let ctor = ind.ctors.iter().position(|c| c.name == name)?;
            let n = ind.params as usize;
            (args.len() >= n).then_some((ind, ctor, n))
        })?;
        let params = args[..n].iter().map(|a| (*a).clone()).collect();
        let fields: Vec<c::TmTree> = args[n..].iter().map(|a| reduced(k, st, l, a)).collect();
        let written = spine(as_written)
            .filter(|(w, _, wargs)| *w == name && wargs.len() == n + fields.len())
            .map(|(_, _, wargs)| wargs[n..].iter().map(|a| (*a).clone()).collect());
        Some(CtorValue {
            ind,
            ctor,
            params,
            fields,
            written,
        })
    }

    /// The constructor `j`'s field types at the parameters, each under the
    /// fields before it, and how many fields are recursive; `None` for a
    /// recursive field under arguments.
    fn telescope(&self, j: usize) -> Option<(Vec<c::TmTree>, usize)> {
        let mut t = c::tree::embed(&self.ind.ctors[j].r#type);
        // Count recursive fields on the declaration. Substituting first
        // would make the parameter of Option<Option<T>> look recursive.
        let mut declared = &t;
        for _ in &self.params {
            let c::TmTree::Pi { body, .. } = declared else {
                return None;
            };
            declared = body;
        }
        let mut recursive = 0;
        let me = konst(&self.ind.name);
        while let c::TmTree::Pi { domain, body } = declared {
            if spine(domain).is_some_and(|(n, _, _)| n == self.ind.name) {
                recursive += 1;
            } else if occurs(&me, domain) {
                return None;
            }
            declared = body;
        }
        for a in &self.params {
            let c::TmTree::Pi { body, .. } = t else {
                return None;
            };
            t = super::holes::instantiate(&body, a);
        }
        let mut fields = vec![];
        while let c::TmTree::Pi { domain, body } = t {
            fields.push(*domain);
            t = *body;
        }
        Some((fields, recursive))
    }

    /// `fun z _ => T.rec params (fun _ => Prop) minors z` under the two
    /// binders of [`forward`]'s motive: a proposition about `z` by its
    /// constructor, `at(j, fields)` for constructor `j`'s fields (bound
    /// variables, the last field innermost) and `True` for the others
    /// when `only` names one.
    fn by_cases(
        &self,
        at: impl Fn(usize, usize) -> c::TmTree,
        only: Option<usize>,
    ) -> Option<c::TmTree> {
        let mut minors = vec![];
        for j in 0..self.ind.ctors.len() {
            let (fields, recursive) = self.telescope(j)?;
            let mut m = match only {
                Some(o) if o != j => konst("True"),
                _ => {
                    // under the fields and the recursive hypotheses
                    let shifted = at(j, fields.len());
                    super::holes::shift(&shifted, recursive as u32)
                }
            };
            for _ in 0..recursive {
                m = c::TmTree::Lam {
                    domain: Box::new(c::TmTree::Sort { u: 0 }),
                    body: Box::new(m),
                };
            }
            for f in fields.into_iter().rev() {
                m = c::TmTree::Lam {
                    domain: Box::new(f),
                    body: Box::new(m),
                };
            }
            minors.push(m);
        }
        let self_ty = apps(konst(&self.ind.name), self.params.iter().cloned());
        let motive = c::TmTree::Lam {
            domain: Box::new(self_ty),
            body: Box::new(c::TmTree::Sort { u: 0 }),
        };
        Some(apps(
            c::tree::c(&format!("{}.rec", self.ind.name), &[1]),
            self.params
                .iter()
                .cloned()
                .chain([motive])
                .chain(minors)
                .chain([c::TmTree::Bound { i: 1 }]),
        ))
    }
}

/// `t` with its head reduced (no unfolding) and its arguments in turn:
/// a field of a value read back from its encoding (`PSigma.fst (..)`).
fn reduced(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> c::TmTree {
    let t = reduce_head(k, st, l, t).unwrap_or_else(|| t.clone());
    match t {
        c::TmTree::App { f, a } => c::tree::app(reduced(k, st, l, &f), reduced(k, st, l, &a)),
        t => t,
    }
}

/// Whether `t` names a variable bound outside it.
fn has_loose(t: &c::TmTree) -> bool {
    super::holes::unshift(t, u32::MAX).is_none()
}

/// The equations among the facts `known` of type `Eq ty x y` whose sides
/// are constructor values of one inductive type.
fn constructor_equations_of<'p>(
    k: &c::kernel::Kernel<'p>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(
    c::TmTree,
    c::TmTree,
    c::TmTree,
    c::TmTree,
    CtorValue<'p>,
    CtorValue<'p>,
)> {
    let mut out = vec![];
    for (h, b) in known {
        let Some(("Eq", [1], args)) = spine(b) else {
            continue;
        };
        let [ty, x, y] = args.as_slice() else {
            continue;
        };
        let cx = CtorValue::of(k, st, l, x);
        let cy = CtorValue::of(k, st, l, y);
        if let (Some(cx), Some(cy)) = (cx, cy)
            && std::ptr::eq(cx.ind, cy.ind)
        {
            out.push((h.clone(), (*ty).clone(), (*x).clone(), (*y).clone(), cx, cy));
        }
    }
    out
}

/// `False` from an equation in scope between two different constructors
/// of one inductive type (after head reduction, no unfolding): along it,
/// `T.rec` at `fun _ => Prop` with `True` at the left constructor and
/// `False` at every other turns `True.intro` into a proof of `False`.
fn constructors_differ(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    if *goal != konst("False") {
        return None;
    }
    if let Some(p) = variants_differ(known) {
        return Some(p);
    }
    for (h, ty, x, y, cx, cy) in constructor_equations_of(k, st, l, known) {
        if cx.ctor == cy.ctor {
            continue;
        }
        let left = cx.ctor;
        let Some(motive) =
            cx.by_cases(|j, _| konst(if j == left { "True" } else { "False" }), None)
        else {
            continue;
        };
        return Some(forward(&ty, &x, &y, &h, motive, konst("True.intro")));
    }
    None
}

/// `False` from an equation of two written variants of one enum snapshot
/// that differ at some variant, `V(..)` against `W(..)` or, through equal
/// variants, inside a payload (`Item(Ready(..)) = Item(Later(..))`): the
/// decision whether a value has the left side's variants down to that
/// point, `cases` into `Bool` (as `Kernel::is_variant` states one), is
/// `true` at the left side, so also at the right, where it computes
/// `false`; the prelude's `Bool.eq_false.ne` refutes the two.
fn variants_differ(known: &[(c::TmTree, c::TmTree)]) -> Option<c::TmTree> {
    for (h, b) in known {
        let Some(("Eq", [1], args)) = spine(b) else {
            continue;
        };
        let [ty, x, y] = args.as_slice() else {
            continue;
        };
        if variant_decider(x, y, c::TmTree::Bound { i: 0 }).is_none() {
            continue;
        }
        let decide = |t: c::TmTree| variant_decider(x, y, t).expect("the sides differ");
        let at = |t: c::TmTree| c::tree::eq(c::tree::bool_ty(), decide(t), konst("Bool.true"));
        let refl = apps(
            c::tree::c("Eq.refl", &[1]),
            [c::tree::bool_ty(), konst("Bool.true")],
        );
        let is_left = forward(ty, x, y, h, at(c::TmTree::Bound { i: 1 }), refl);
        let not_left = apps(
            c::tree::c("Eq.refl", &[1]),
            [c::tree::bool_ty(), konst("Bool.false")],
        );
        return Some(apps(
            konst("Bool.eq_false.ne"),
            [decide((*y).clone()), not_left, is_left],
        ));
    }
    None
}

/// For written variants `x` and `y` that differ at a variant, the `Bool`
/// decision at `z` whether `z` has `x`'s variants along the way to that
/// point: `true` at `x`, `false` at `y`. `None` where no such point is
/// written out.
fn variant_decider(x: &c::TmTree, y: &c::TmTree, z: c::TmTree) -> Option<c::TmTree> {
    let (
        c::TmTree::Variant {
            s: s @ c::ShapeTree::Enum { variants, .. },
            v: left,
            values: xs,
        },
        c::TmTree::Variant {
            v: right,
            values: ys,
            ..
        },
    ) = (x, y)
    else {
        return None;
    };
    // under the payload's binders, the decision for the component that
    // differs; `true` alone where the variants already differ
    let inner = if left != right {
        konst("Bool.true")
    } else {
        let k = xs.len() as u32;
        xs.iter().zip(ys).enumerate().find_map(|(i, (a, b))| {
            variant_decider(
                a,
                b,
                c::TmTree::Bound {
                    i: k - 1 - i as u32,
                },
            )
        })?
    };
    let arms = variants
        .iter()
        .map(|(w, payload)| {
            let fields = match payload {
                c::ShapeTree::Record { fields, .. } => fields.as_slice(),
                _ => &[],
            };
            let body = if w == left {
                inner.clone()
            } else {
                konst("Bool.false")
            };
            fields.iter().rev().fold(body, |body, (_, f)| {
                c::tree::lam(c::TmTree::ShapeTy { s: f.clone() }, body)
            })
        })
        .collect();
    Some(c::TmTree::Cases {
        s: s.clone(),
        t: Box::new(z),
        r: Box::new(c::tree::lam(
            c::TmTree::ShapeTy { s: s.clone() },
            c::tree::bool_ty(),
        )),
        u: 1,
        arms,
    })
}

/// [`cases_along`] where a fact `x = v` gives the scrutinee's value (`s`
/// is `x` or its model): the fact `f` and the goal at `v`, where each is
/// its case, `f -> goal` there by the whole search, and the goal at `x`
/// along `v = x`.
fn known_case(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    (goal, goal_args): (&c::TmTree, &[c::TmTree]),
    scrutinee: &c::TmTree,
    (h, f, fact_args): (&c::TmTree, &c::TmTree, &[c::TmTree]),
) -> Option<c::TmTree> {
    let x = match scrutinee {
        c::TmTree::Var { x } => x,
        c::TmTree::Model { t, .. } | c::TmTree::Cases { t, .. } => match &**t {
            c::TmTree::Var { x } => x,
            _ => return None,
        },
        _ => return None,
    };
    let var = c::TmTree::Var { x: x.clone() };
    for (e, b) in facts(k, st, l) {
        let Some(("Eq", [1], args)) = spine(&b) else {
            continue;
        };
        let [ty, c::TmTree::Var { x: y }, v] = args.as_slice() else {
            continue;
        };
        // a variant without fields: its case is the argument at its
        // position, as the recursor reduces
        let c::TmTree::Variant {
            s: c::ShapeTree::Enum { variants, .. },
            v: name,
            values,
        } = v
        else {
            continue;
        };
        if y != x || !values.is_empty() || variants.len() + 2 != goal_args.len() {
            continue;
        }
        let Some(i) = variants.iter().position(|(n, _)| n == name) else {
            continue;
        };
        let (ty, v) = ((*ty).clone(), (*v).clone());
        let implication = c::TmTree::Pi {
            domain: Box::new(fact_args[1 + i].clone()),
            body: Box::new(goal_args[1 + i].clone()),
        };
        let q = solve_t(k, st, l, &implication)?;
        let fact_at = forward(&ty, &var, &v, &e, abstract_var(f, x, 1)?, h.clone());
        let goal_at = apps(q, [fact_at]);
        // `v = x` from `x = v`
        let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), var.clone()]);
        let symm = c::tree::eq(ty.clone(), c::TmTree::Bound { i: 1 }, var.clone());
        let back = forward(&ty, &var, &v, &e, symm, refl);
        return Some(forward(
            &ty,
            &v,
            &var,
            &back,
            abstract_var(goal, x, 1)?,
            goal_at,
        ));
    }
    None
}

/// A goal that matches on a value `s` by cases, `X.rec M g.. s`, from a
/// fact that matches on the same `s`, `X.rec M f.. s`: case by case,
/// `f -> g` by the whole search, and the cases joined by `X.rec` with the
/// motive `fun x => X.rec M f.. x -> X.rec M g.. x`, applied to the fact.
/// Only for propositions by cases (`M` is `fun _ => Prop`) and cases that bind no fields (an
/// `Ordering`, say): `match r { Equal => .., _ => .. }` gives.
fn cases_along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let (name, levels, args) = spine(goal)?;
    if !name.ends_with(".rec") || args.len() < 3 {
        return None;
    }
    let plain = |args: &[&c::TmTree]| {
        let c::TmTree::Lam { body, .. } = args[0] else {
            return false;
        };
        **body == c::TmTree::Sort { u: 0 }
            && args[1..]
                .iter()
                .all(|a| !matches!(a, c::TmTree::Lam { .. }) && !has_loose_at(a))
    };
    if !plain(&args) {
        return None;
    }
    let (name, levels) = (name.to_string(), levels.to_vec());
    let goal_args: Vec<c::TmTree> = args.iter().map(|a| (*a).clone()).collect();
    let n = goal_args.len();
    let scrutinee = goal_args[n - 1].clone();
    let c::TmTree::Lam { domain, .. } = &goal_args[0] else {
        return None;
    };
    let domain = (**domain).clone();
    for (h, f) in known {
        let Some((fname, flevels, fargs)) = spine(f) else {
            continue;
        };
        if fname != name || fargs.len() != n || *fargs[n - 1] != scrutinee || !plain(&fargs) {
            continue;
        }
        let (fname, flevels) = (fname.to_string(), flevels.to_vec());
        let fact_args: Vec<c::TmTree> = fargs.iter().map(|a| (*a).clone()).collect();
        // the scrutinee's value known by a fact: only its case
        if let Some(p) = known_case(k, st, l, (goal, &goal_args), &scrutinee, (h, f, &fact_args)) {
            return Some(p);
        }
        let mut cases = vec![];
        for i in 1..n - 1 {
            let implication = c::TmTree::Pi {
                domain: Box::new(fact_args[i].clone()),
                body: Box::new(goal_args[i].clone()),
            };
            match solve_t(k, st, l, &implication) {
                Some(p) => cases.push(p),
                None => break,
            }
        }
        if cases.len() != n - 2 {
            continue;
        }
        let at = |f: &str, lv: &[u32], args: &[c::TmTree], x: c::TmTree| {
            let mut t = c::tree::c(f, lv);
            for a in &args[..n - 1] {
                t = apps(t, [a.clone()]);
            }
            apps(t, [x])
        };
        let motive = c::TmTree::Lam {
            domain: Box::new(domain.clone()),
            body: Box::new(c::TmTree::Pi {
                domain: Box::new(at(&fname, &flevels, &fact_args, c::TmTree::Bound { i: 0 })),
                body: Box::new(at(&name, &levels, &goal_args, c::TmTree::Bound { i: 1 })),
            }),
        };
        // the goal's `X.rec` computes a proposition (its motive is
        // constant at `Prop`, level 1); this one proves one (level 0)
        let mut proof = apps(c::tree::c(&name, &[0]), [motive]);
        for p in cases {
            proof = apps(proof, [p]);
        }
        let proof = apps(proof, [scrutinee, h.clone()]);
        return Some(proof);
    }
    None
}

/// The field equations of the equations in scope between values of one
/// constructor, each with its proof: field `i` of `C xs = C ys` is
/// `xs_i = ys_i`, along the equation from `Eq.refl xs_i` at the motive
/// that is `xs_i = z_i` at `C`'s fields `z` (and `True` elsewhere).
fn injections_of(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (h, ty, x, y, cx, cy) in constructor_equations_of(k, st, l, known) {
        if cx.ctor != cy.ctor {
            continue;
        }
        let Some((tys, _)) = cx.telescope(cx.ctor) else {
            continue;
        };
        for (i, fty) in tys.iter().enumerate() {
            let (xi, yi) = (&cx.fields[i], &cy.fields[i]);
            // a field type that depends on earlier fields is left alone
            if xi == yi || has_loose(fty) {
                continue;
            }
            let fty = fty.clone();
            let Some(motive) = cx.by_cases(
                |_, k| {
                    // under the fields (field i is bound k - 1 - i) and
                    // the motive's two binders
                    c::tree::eq(
                        fty.clone(),
                        xi.clone(),
                        c::TmTree::Bound {
                            i: (k - 1 - i) as u32,
                        },
                    )
                },
                Some(cx.ctor),
            ) else {
                continue;
            };
            let refl = apps(c::tree::c("Eq.refl", &[1]), [fty.clone(), xi.clone()]);
            // stated at the fields as written where they were, so that the
            // equation meets the other facts about them: a written value's
            // head is the constructor already, so its written and reduced
            // fields differ only by `reduced`, and the kernel accepts the
            // proof by conversion
            let side = |v: &CtorValue<'_>, r: &c::TmTree| {
                v.written
                    .as_ref()
                    .map_or_else(|| r.clone(), |w| w[i].clone())
            };
            out.push((
                forward(&ty, &x, &y, &h, motive, refl),
                c::tree::eq(fty, side(&cx, xi), side(&cy, yi)),
            ));
        }
    }
    out
}

/// `C xs = C ys` (after head reduction) from each field's equation,
/// derived: `Eq.rec` along each field's proof in turn from `Eq.refl`.
fn same_constructor(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let Some(("Eq", [1], args)) = spine(goal) else {
        return None;
    };
    let [ty, x, y] = args.as_slice() else {
        return None;
    };
    let cx = CtorValue::of(k, st, l, x)?;
    let cy = CtorValue::of(k, st, l, y)?;
    if !std::ptr::eq(cx.ind, cy.ind) || cx.ctor != cy.ctor {
        return None;
    }
    let (tys, _) = cx.telescope(cx.ctor)?;
    if tys.iter().any(has_loose) || !cx.fields.iter().zip(&cy.fields).any(|(a, b)| a != b) {
        return None;
    }
    let ctor = konst(&cx.ind.ctors[cx.ctor].name);
    let made = |fields: Vec<c::TmTree>| apps(ctor.clone(), cx.params.iter().cloned().chain(fields));
    // `x = C ys_<i xs_>=i`, from `Eq.refl x` (x converts to `C xs`)
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]);
    for i in 0..tys.len() {
        let (xi, yi) = (&cx.fields[i], &cy.fields[i]);
        if xi == yi {
            continue;
        }
        let p = derive_t(
            k,
            st,
            l,
            &c::tree::eq(tys[i].clone(), xi.clone(), yi.clone()),
        )?;
        let fields: Vec<c::TmTree> = (0..tys.len())
            .map(|j| match j.cmp(&i) {
                std::cmp::Ordering::Less => cy.fields[j].clone(),
                std::cmp::Ordering::Equal => c::TmTree::Bound { i: 1 },
                std::cmp::Ordering::Greater => cx.fields[j].clone(),
            })
            .collect();
        let body = c::tree::eq((*ty).clone(), (*x).clone(), made(fields));
        proof = forward(&tys[i], xi, yi, &p, body, proof);
    }
    Some(proof)
}

/// A record value written out (after head reduction): its shape and
/// field values.
fn record_value(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<(c::ShapeTree, Vec<c::TmTree>)> {
    // a tuple's model is the tuple of its components' models
    // (`core.model.tuple`, as the kernel reads it)
    if let c::TmTree::Model { t: inner, r } = t
        && let c::TmTree::ShapeTy { s } = &**r
        && let c::ShapeTree::Record { name, fields } = s
        && name == "()"
    {
        let values = fields
            .iter()
            .map(|(f, fs)| {
                let field = c::TmTree::Field {
                    t: inner.clone(),
                    f: f.clone(),
                };
                let m = c::TmTree::Model {
                    t: Box::new(field.clone()),
                    r: Box::new(field_type(fs)),
                };
                // as the facts state it: the model the kernel reads (a
                // type parameter's model function applied, say), with the
                // component written as a field again
                let (mid, fid) = (c::tree::id(st, &m), c::tree::id(st, &field));
                match (k.as_read(st, l, &mid), k.as_read(st, l, &fid)) {
                    (Some(r), Some(fr)) => {
                        let (r, fr) = (c::tree::tree(st, r), c::tree::tree(st, fr));
                        match abstract_term(&r, &fr, 0) {
                            Some(a) if !has_loose_at(&r) => super::holes::instantiate(&a, &field),
                            _ => m,
                        }
                    }
                    _ => m,
                }
            })
            .collect();
        return Some((s.clone(), values));
    }
    match reduce_head(k, st, l, t).unwrap_or_else(|| t.clone()) {
        c::TmTree::Record { s, values } => Some((s, values)),
        _ => None,
    }
}

/// Whether `t` has a loose bound variable.
fn has_loose_at(t: &c::TmTree) -> bool {
    super::holes::unshift(t, u32::MAX).is_none()
}

/// The type of a record field of shape `s`.
fn field_type(s: &c::ShapeTree) -> c::TmTree {
    match s {
        c::ShapeTree::Scalar { r#type } => (**r#type).clone(),
        s => c::TmTree::ShapeTy { s: s.clone() },
    }
}

/// The fields of a record shape, by name and type.
fn record_fields_of(s: &c::ShapeTree, n: usize) -> Option<Vec<(String, c::TmTree)>> {
    match s {
        c::ShapeTree::Record { fields, .. } if fields.len() == n => Some(
            fields
                .iter()
                .map(|(f, s)| (f.clone(), field_type(s)))
                .collect(),
        ),
        _ => None,
    }
}

/// `x = y` between two values of one record shape (a tuple's model, say)
/// from each field's equation: `Eq.rec` along each field's proof in turn
/// from `Eq.refl x`, as [`same_constructor`] does for a constructor.
fn same_record(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let Some(("Eq", [1], args)) = spine(goal) else {
        return None;
    };
    let [ty, x, y] = args.as_slice() else {
        return None;
    };
    let (sx, xs) = record_value(k, st, l, x)?;
    let (sy, ys) = record_value(k, st, l, y)?;
    if sx != sy || xs.len() != ys.len() || xs == ys {
        return None;
    }
    let fields = record_fields_of(&sx, xs.len())?;
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]);
    for i in 0..xs.len() {
        if xs[i] == ys[i] {
            continue;
        }
        let fty = &fields[i].1;
        // each field by a fact as it stands, else by the whole search: its
        // facts are often halves of the components' `<==>` gives
        let field = c::tree::eq(fty.clone(), xs[i].clone(), ys[i].clone());
        let p = match known.iter().find(|(_, t)| *t == field) {
            Some((h, _)) => h.clone(),
            None => solve_t(k, st, l, &field)?,
        };
        let values: Vec<c::TmTree> = (0..xs.len())
            .map(|j| match j.cmp(&i) {
                std::cmp::Ordering::Less => ys[j].clone(),
                std::cmp::Ordering::Equal => c::TmTree::Bound { i: 1 },
                std::cmp::Ordering::Greater => xs[j].clone(),
            })
            .collect();
        let made = c::TmTree::Record {
            s: sx.clone(),
            values,
        };
        let body = c::tree::eq((*ty).clone(), (*x).clone(), made);
        proof = forward(fty, &xs[i], &ys[i], &p, body, proof);
    }
    Some(proof)
}

/// The field equations of the equations in scope between values of one
/// record shape: field `f` of `x = y` is `x.f = y.f`, along the equation
/// from `Eq.refl x.f`.
fn record_fields_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (h, b) in known {
        let Some(("Eq", [1], args)) = spine(b) else {
            continue;
        };
        let [ty, x, y] = args.as_slice() else {
            continue;
        };
        let Some((sx, xs)) = record_value(k, st, l, x) else {
            continue;
        };
        let Some((sy, ys)) = record_value(k, st, l, y) else {
            continue;
        };
        if sx != sy || xs.len() != ys.len() {
            continue;
        }
        let Some(fields) = record_fields_of(&sx, xs.len()) else {
            continue;
        };
        for (i, (f, fty)) in fields.into_iter().enumerate() {
            if xs[i] == ys[i] {
                continue;
            }
            let body = c::tree::eq(
                fty.clone(),
                xs[i].clone(),
                c::TmTree::Field {
                    t: Box::new(c::TmTree::Bound { i: 1 }),
                    f,
                },
            );
            let refl = apps(c::tree::c("Eq.refl", &[1]), [fty.clone(), xs[i].clone()]);
            out.push((
                forward(ty, x, y, h, body, refl),
                c::tree::eq(fty, xs[i].clone(), ys[i].clone()),
            ));
        }
    }
    out
}

/// `False` from a fact that is a closed comparison its decider refutes,
/// or an implication from a fact in scope to one (the half of a `<==>`
/// whose other side the facts decide): the decider's `refute` lemma at
/// `Eq.refl false`, which the kernel checks by computing
/// (`logic.hole.compute`).
fn refuted(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Option<c::TmTree> {
    let falsity = prop(st, &konst("False"));
    for (h, u) in known {
        let (h, p) = match u {
            c::TmTree::Pi { domain, body } => {
                let Some(q) = super::holes::unshift(body, 1) else {
                    continue;
                };
                if !closed(&q) || deciders::of(&q).is_none() {
                    continue;
                }
                let Some(a) = premise_fact(k, st, l, domain, known) else {
                    continue;
                };
                (apps(h.clone(), [a]), q)
            }
            u if closed(u) && deciders::of(u).is_some() => (h.clone(), u.clone()),
            _ => continue,
        };
        let not = c::TmTree::Pi {
            domain: Box::new(p),
            body: Box::new(konst("False")),
        };
        let Some(r) = compute(&not) else {
            continue;
        };
        let proof = apps(r, [h]);
        if has_type(k, st, l, &proof, &falsity) {
            return Some(proof);
        }
    }
    None
}

/// Any goal from contradictory facts in scope: `False` from a comparison
/// that computes to its negation ([`refuted`]), and any other goal from
/// that and what the steps for `False` find ([`contradiction`],
/// [`constructors_differ`]) by `False.elim`.
fn ex_falso(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let falsity = konst("False");
    // directly, so that this step, tried at every goal, never searches
    if *goal == falsity {
        return false_fact(k, st, l, known).or_else(|| refuted(k, st, l, known));
    }
    let p = false_fact(k, st, l, known)
        .or_else(|| decided_both_ways(k, st, l, true, known))
        .or_else(|| constructors_differ(k, st, l, &falsity, known))
        .or_else(|| refuted(k, st, l, known))?;
    Some(apps(c::tree::c("False.elim", &[0]), [goal.clone(), p]))
}

/// A known fact that is `False`, or a `match` on a known value whose arm
/// there is (iota, unfolding no definition): a fact a catch-all arm's
/// refinement leaves of what an earlier arm would have matched
/// (`logic.match.rest`).
fn false_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Option<c::TmTree> {
    let falsity = konst("False");
    for (p, t) in known {
        if *t == falsity {
            return Some(p.clone());
        }
        if reduces_to_false(k, st, l, t) {
            return Some(p.clone());
        }
    }
    None
}

/// Whether `t`, its `let`s read through, is a `match` on a known value
/// whose arm there is `False` (iota, unfolding no definition).
fn reduces_to_false(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> bool {
    let mut t = t.clone();
    while let c::TmTree::LetE { value, body, .. } = &t {
        t = super::holes::instantiate(body, value);
    }
    spine(&t).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        && reduce_head(k, st, l, &t).is_some_and(|r| r == konst("False"))
}

fn absurd(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    for (n, b) in known {
        let Some(p) = negation(b) else {
            continue;
        };
        let Some(proof) = premise_fact(k, st, l, p, known) else {
            continue;
        };
        let falsity = c::tree::app(n.clone(), proof);
        if *goal == konst("False") {
            return Some(falsity);
        }
        return Some(apps(
            c::tree::c("False.elim", &[0]),
            [goal.clone(), falsity],
        ));
    }
    None
}

#[test]
fn abstraction_counts_record_fields_but_not_enum_alternatives() {
    use c::{ShapeTree as S, TmTree as T};
    let target = c::tree::var("P");
    let proof = |prop: T| S::Proof {
        prop: Box::new(prop),
    };
    let shape = |before: T, after: T| {
        let x = S::Scalar {
            r#type: Box::new(T::Bound { i: 0 }),
        };
        let variants = ["A", "B"].map(|name| {
            let fields = vec![("x".into(), x.clone()), ("p".into(), proof(after.clone()))];
            (
                name.into(),
                S::Record {
                    name: name.into(),
                    fields,
                },
            )
        });
        let choice = S::Enum {
            name: "Choice".into(),
            variants: variants.into(),
        };
        T::ShapeTy {
            s: S::Record {
                name: "Outer".into(),
                fields: vec![("first".into(), proof(before)), ("next".into(), choice)],
            },
        }
    };
    // Both alternatives see the outer first field and their own x.
    // The existing reference to the first field keeps its binder.
    assert_eq!(
        abstract_term(&shape(target.clone(), target.clone()), &target, 1),
        Some(shape(T::Bound { i: 1 }, T::Bound { i: 3 })),
    );
    // A match already equal to its replacement is not an occurrence.
    let bound = |i| T::Bound { i };
    assert!(!occurs(&bound(2), &shape(target.clone(), bound(2))));
    assert!(occurs(&bound(1), &shape(target, bound(1))));
}

/// Read a fact at a constructor already fixed by the context. This
/// fallback never introduces a branch or guesses a constructor.
fn read_known_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    plans: Option<&super::linear::Plans>,
) -> Option<c::TmTree> {
    // a fact that opens with a definition (a match on a value it names)
    // is read with it
    let props: Vec<(String, c::TmTree)> = l
        .iter()
        .filter(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }))
        .filter_map(|(x, b)| Some((x.clone(), zeta_head(prop_of(st, b)?))))
        .collect();
    known_values_read(k, st, l, goal, plans).or_else(|| returned_match(k, st, l, goal, &props))
}

/// A written match may be on a call result. For example, replace gives
/// M[result] = M[old]. Transport just the match predicate on M[old]
/// across that one equation. No equality closure or recursive search.
fn returned_match(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    props: &[(String, c::TmTree)],
) -> Option<c::TmTree> {
    use c::TmTree as T;
    let selector = match spine(goal) {
        Some(("Eq", [1], a)) => match a.as_slice() {
            [_, T::Cases { t, .. }, b] if **b == bool_const(true) => Some(t.as_ref()),
            _ => None,
        },
        _ => None,
    };
    let known = facts(k, st, l);
    let wanted = prop(st, goal);
    for (name, fact) in props {
        let Some((rec, [1], args)) = spine(fact) else {
            continue;
        };
        // A generic enum maps its payloads with explicit cases. The
        // resulting certificate is checked against the original goal.
        let Some(model @ (T::Model { t, .. } | T::Cases { t, .. })) = args.last().copied() else {
            continue;
        };
        if !rec.ends_with(".rec") {
            continue;
        }
        let proof = c::tree::var(name);
        if selector == Some(t.as_ref())
            && let Some(p) = tag_certificate(goal, fact, proof.clone())
            && has_type(k, st, l, &p, &wanted)
        {
            return Some(p);
        }
        for (h, eq) in &known {
            let Some(("Eq", [1], a)) = spine(eq) else {
                continue;
            };
            let &[ty, left, right] = a.as_slice() else {
                continue;
            };
            let new = beta_head(left.clone());
            let (T::Model { t: result, .. } | T::Cases { t: result, .. }) = &new else {
                continue;
            };
            if !same(k, st, l, &beta_head(right.clone()), model) || new == *model {
                continue;
            }
            let pred = abstract_term(fact, model, 0)?;
            let moved = super::holes::instantiate(&pred, &new);
            let p = transport(
                ty,
                left,
                right,
                h,
                abstract_term(fact, model, 1)?,
                proof.clone(),
            );
            if selector == Some(result.as_ref())
                && let Some(q) = tag_certificate(goal, &moved, p.clone())
                && has_type(k, st, l, &q, &wanted)
            {
                return Some(q);
            }
            if let Some((q, _)) = known_values(&known, &p, &moved)
                && has_type(k, st, l, &q, &wanted)
            {
                return Some(q);
            }
        }
    }
    None
}

/// A source union match selects one variant using a proof of its tag.
/// The source predicate reads the model and Core reads the snapshot.
/// Reuse the written tag test with identity proofs in place of its
/// boolean literals. No arm is searched. The kernel checks that the
/// given predicate really is that same test, including every payload.
fn tag_certificate(goal: &c::TmTree, fact: &c::TmTree, proof: c::TmTree) -> Option<c::TmTree> {
    use c::TmTree as T;
    fn identity(arm: &T) -> Option<T> {
        if let T::Lam { domain, body } = arm {
            return Some(c::tree::lam((**domain).clone(), identity(body)?));
        }
        if *arm != bool_const(true) && *arm != bool_const(false) {
            return None;
        }
        Some(c::tree::lam(
            c::tree::eq(konst("Bool"), arm.clone(), bool_const(true)),
            T::Bound { i: 0 },
        ))
    }
    let (_, _, args) = spine(goal)?;
    let T::Cases { s, t, arms, .. } = args[1] else {
        return None;
    };
    let T::Var { x } = t.as_ref() else {
        return None;
    };
    let family = c::tree::lam(
        T::ShapeTy { s: s.clone() },
        T::Pi {
            domain: Box::new(abstract_var(fact, x, 0)?),
            body: Box::new(abstract_var(goal, x, 1)?),
        },
    );
    let tag = T::Cases {
        s: s.clone(),
        t: t.clone(),
        r: Box::new(family),
        u: 0,
        arms: arms.iter().map(identity).collect::<Option<_>>()?,
    };
    Some(c::tree::app(tag, proof))
}

/// `t` with each model and case analysis of a value written out computed
/// (its head reduced): what a fact at a variant says of it.
fn computed_values(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> c::TmTree {
    let written = |u: &c::TmTree| matches!(u, c::TmTree::Variant { .. } | c::TmTree::Record { .. });
    let t = zeta_head(beta_head(t.clone()));
    match &t {
        c::TmTree::Model { t: v, .. } | c::TmTree::Cases { t: v, .. } if written(v) => {
            match reduce_head(k, st, l, &t) {
                Some(r) if r != t => computed_values(k, st, l, &r),
                _ => t,
            }
        }
        c::TmTree::App { f, a } => {
            let (f, a) = (computed_values(k, st, l, f), computed_values(k, st, l, a));
            let t = beta_head(c::TmTree::App {
                f: Box::new(f),
                a: Box::new(a),
            });
            // a projection or match of what is now a value written out
            // computes too
            let eliminates = spine(&t).is_some_and(|(h, _, args)| {
                (h == "PSigma.fst" || h == "PSigma.snd" || h.ends_with(".rec"))
                    && args.last().is_some_and(|v| constructor_headed(v))
            });
            if !eliminates {
                return t;
            }
            match arm_at(k, st, l, &t) {
                Some(r) if r != t => computed_values(k, st, l, &r),
                _ => t,
            }
        }
        _ => t,
    }
}

/// `t`, a match or projection of a value written out, one step on: the
/// match's arm as it is written, where the kernel's own reduction would
/// also open the models of the other values the arm names.
fn arm_at(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    super::linear::projected(k, t).or_else(|| reduce_head(k, st, l, t))
}

/// `let x := v; b` at its head as `b[v]`, the definitions it opens with
/// read in.
fn zeta_head(t: c::TmTree) -> c::TmTree {
    let mut t = t;
    while let c::TmTree::LetE { value, body, .. } = &t {
        t = super::holes::instantiate(body, value);
    }
    t
}

/// The goal from the scope read at each value it fixes to a constructor
/// (`logic.hole.fact`): a match on `M[x]` where `M[x] = C(y)` is known is
/// the arm at `C(y)`. What a fact says there may fix another value, so the
/// scope is read again until nothing new is known, and searched once.
fn known_values_read(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    plans: Option<&super::linear::Plans>,
) -> Option<c::TmTree> {
    let goal = read_through(&definitions(st, l), goal);
    let reads = reads_at_known(k, st, l, &goal);
    let last = reads.last()?;
    let goal = prop(st, &last.goal);
    let p = solve_reporting(k, st, &last.scope, &goal, plans, &mut None)
        .or_else(|| models_step(k, st, l, &last.scope, &goal))?;
    proved_as_read(reads, p)
}

/// The scope and the goal read at the values that the scope fixes, each
/// reading from the one before it. Empty where nothing is to be read.
fn reads_at_known(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Vec<Read> {
    let mut reads: Vec<Read> = vec![];
    for n in 0..MATCH_ROUNDS {
        let (scope, goal) = match reads.last() {
            Some(r) => (r.scope.as_slice(), &r.goal),
            None => (l, goal),
        };
        let known = known_constructors(k, st, scope);
        let prefix = format!("$known{n}:");
        let read = read_along(k, st, scope, goal.clone(), &known, &prefix, read_at_known);
        let Some(read) = read else {
            break;
        };
        reads.push(read);
    }
    reads
}

/// [`solve_grown`] where a new fact may fix a value: one search, with the
/// scope and the goal read at the values that are known.
fn solve_with_new(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    inner: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    if known_constructors(k, st, inner).is_empty() {
        return solve_grown(k, st, l, inner, goal);
    }
    let reads = reads_at_known(k, st, inner, goal);
    let (inner, goal) = match reads.last() {
        Some(read) => (read.scope.as_slice(), &read.goal),
        None => (inner, goal),
    };
    let p = solve_grown(k, st, l, inner, goal)?;
    proved_as_read(reads, p)
}

/// The proof of the goal that `reads` began with, from `p`, the proof of
/// the one they end with.
fn proved_as_read(reads: Vec<Read>, p: c::TmTree) -> Option<c::TmTree> {
    reads.into_iter().rev().try_fold(p, |p, read| read.prove(p))
}

/// The values the facts in scope fix to a constructor by sameness, each as
/// the equation `t = C(..)` with `t` a variable or the model of a run-time
/// place, written either way round. One equation per value, the last in
/// scope.
fn known_constructors(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<Equation> {
    let mut out: Vec<Equation> = vec![];
    for (h, b) in facts(k, st, l) {
        let Some(("Eq", [1], args)) = spine(&b) else {
            continue;
        };
        let &[ty, x, y] = args.as_slice() else {
            continue;
        };
        let (call, to, h) = if named_value(x) && case_pattern(k, y) {
            (x, y, h)
        } else if named_value(y) && case_pattern(k, x) {
            let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
            let back = c::tree::eq(ty.clone(), c::TmTree::Bound { i: 1 }, x.clone());
            (y, x, forward(ty, x, y, &h, back, refl))
        } else {
            continue;
        };
        if occurs(call, to)
            || out.iter().any(|e| {
                e.call == *call
                    || modeled(call).is_some()
                        && modeled(&e.call) == modeled(call)
                        && same(k, st, l, &e.call, call)
            })
        {
            continue;
        }
        out.push(Equation {
            call: call.clone(),
            to: to.clone(),
            ty: ty.clone(),
            h,
        });
    }
    out
}

/// Whether `t` is a variable, or the model of a run-time place.
fn named_value(t: &c::TmTree) -> bool {
    fn place(t: &c::TmTree) -> bool {
        match t {
            c::TmTree::Var { .. } => true,
            c::TmTree::Field { t, .. } => place(t),
            _ => false,
        }
    }
    matches!(t, c::TmTree::Var { .. }) || modeled(t).is_some_and(place)
}

/// [`named_value`] of a stored term.
fn names_value(st: &Store, t: c::Tm) -> bool {
    use c::terms::{Terms, View};
    let mut place = match st.tm_view(t) {
        View::Var { .. } => return true,
        View::Model { t, .. } | View::Cases { t, .. } => t,
        _ => return false,
    };
    loop {
        match st.tm_view(place) {
            View::Var { .. } => return true,
            View::Field { t, .. } => place = t,
            _ => return false,
        }
    }
}

/// The fact `h : fact`, a match on a value that equations of `known` fix,
/// at that value and computed to its arm: its proof and proposition.
/// `None` if `fact` is no match or does not compute.
fn read_match(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &[(c::TmTree, c::TmTree)],
    h: &str,
    fact: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree)> {
    if !spine(fact).is_some_and(|(r, lv, _)| r.ends_with(".rec") && lv == [1]) {
        return None;
    }
    let (mut g, mut f) = (c::TmTree::Var { x: h.to_owned() }, fact.clone());
    let mut moved = false;
    // each round reads one more known value, then computes
    for _ in 0..MATCH_ROUNDS {
        let read = known_values(known, &g, &f);
        let read_any = read.is_some();
        if let Some((g2, f2)) = read {
            (g, f) = (g2, f2);
        }
        match reduce_head(k, st, l, &f) {
            Some(r) if r != f => {
                f = r;
                moved = true;
            }
            _ if read_any => {}
            _ => break,
        }
    }
    moved.then_some((g, f))
}

/// The fact `f`, proved by `g`, at the constructor's value `v` of each
/// variable `x` it mentions that a fact `x = v` of `known` gives, along
/// `x = v` ([`forward`]); `None` if it mentions none.
fn known_values(
    known: &[(c::TmTree, c::TmTree)],
    g: &c::TmTree,
    f: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree)> {
    let (mut g, mut f) = (g.clone(), f.clone());
    let mut changed = false;
    for (h, b) in known {
        let Some(("Eq", [1], args)) = spine(b) else {
            continue;
        };
        let [ty, c::TmTree::Var { x }, v] = args.as_slice() else {
            continue;
        };
        if v.any_var(&|y| y == x) || !constructor_headed(v) || !f.any_var(&|y| y == x) {
            continue;
        }
        let Some(body) = abstract_var(&f, x, 1) else {
            continue;
        };
        let var = c::TmTree::Var { x: x.clone() };
        g = forward(ty, &var, v, h, body, g);
        f = f.subst(&[(x.clone(), (*v).clone())]);
        changed = true;
    }
    changed.then_some((g, f))
}

/// How many known values are read into one fact, one through another.
const MATCH_ROUNDS: usize = 4;

/// Read an already determined arm using the facts the ordinary lookup
/// has built. Project its conjunctions only for this comparison. A miss
/// adds no facts to the context and starts no recursive search.
fn direct_match(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: c::Tm,
    known: &Facts,
) -> Option<c::TmTree> {
    for (p, f) in known {
        let c::TmTree::Var { x } = p else { continue };
        let Some((proof, arm)) = read_match(k, st, l, known, x, f) else {
            continue;
        };
        let mut parts = Vec::new();
        split_fact(k, st, proof, arm, &mut parts);
        let ids: Vec<_> = parts.iter().map(|(_, t)| c::tree::id(st, t)).collect();
        if let Some(i) = k.first_same(st, l, &goal, &ids.iter().collect::<Vec<_>>()) {
            return Some(parts.swap_remove(i).0);
        }
    }
    None
}
#[cfg(test)]
mod comparison_tests {
    use super::*;
    use c::TmTree as T;
    use c::tree::{and_prop, eq, id, lam, not_prop, var};
    use proverb_core::proof_kernel::{Ctor, Inductive, Term};

    #[test]
    fn predicate_search_depends_on_transparency_and_saturation_even_on_first_use() {
        let mut program = c::prelude().clone();
        let sort = || Box::new(Term::Sort { level: 0 });
        for (name, opaque_body) in [("test::relation", false), ("test::equiv", true)] {
            program
                .definitions
                .push(proverb_core::proof_kernel::Definition {
                    name: name.into(),
                    r#type: Term::Pi {
                        domain: sort(),
                        body: sort(),
                    },
                    value: Term::Lam {
                        domain: sort(),
                        body: Box::new(Term::Bound { index: 0 }),
                    }
                    .into(),
                    opaque_body,
                });
        }
        for cached in [false, true] {
            let st = &mut c::new_store();
            let k = if cached {
                c::kernel::Admission::new_after(st, &program, &program).finish()
            } else {
                c::kernel::Kernel::new(st, &program)
            };
            assert!(k.admission_error().is_none());
            let order = apps(konst("Int.le"), [var("x"), var("x")]);
            let mut arithmetic = order.clone();
            let int = prop(st, &konst("Int"));
            component_comparisons(&k, st, &[("x".into(), int)], &mut arithmetic);
            assert_eq!(arithmetic, order);
            let same = eq(konst("Nat"), c::tree::nat(1), c::tree::nat(1));
            let call = |name| apps(konst(name), [same.clone()]);
            let transparent = call("test::relation");
            let opaque = call("test::equiv");
            let mut g = and_prop(transparent.clone(), opaque.clone());
            component_comparisons(&k, st, &[], &mut g);
            assert_eq!(g, and_prop(same.clone(), opaque.clone()));
            assert!(!k.transparent_predicate(st, "test::relation", 0));
            assert!(!k.transparent_predicate(st, "test::relation", 2));
            let target = prop(st, &transparent);
            let proof = derive(&k, st, &[], &target).expect("reflexive predicate");
            assert!(has_type(&k, st, &[], &proof, &target));
            let closed = prop(st, &opaque);
            assert!(derive(&k, st, &[], &closed).is_none());
        }
    }

    #[test]
    fn written_proof_must_use_the_named_fact() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let goal = prop(st, &konst("True"));
        let hole = super::super::holes::written_proof(7);
        let mut l = vec![
            ("given".into(), goal.clone()),
            ("other".into(), goal.clone()),
            (format!("{WRITTEN_FACT}7.given"), goal.clone()),
        ];
        // Automatic search would choose the newer fact instead.
        let given = id(st, &var("given"));
        assert_eq!(solve_id(None, hole, &k, st, &l, &goal), Ok(given));
        l[0].1 = prop(st, &konst("Nat"));
        assert_eq!(solve_id(None, hole, &k, st, &l, &goal), Err(None));
    }

    #[test]
    fn order_uses_conversion_and_only_the_visible_conjuncts() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let alias = c::LogicalTy::Defined {
            r#type: nat.clone().into(),
            value: id(st, &var("x")),
        };
        let le = |a, b| apps(konst("Nat.le"), [a, b]);
        let strict = le(apps(konst("Nat.succ"), [var("alias")]), var("y"));
        let weak = le(var("y"), var("z"));
        let mut l = vec![
            ("x".into(), nat.clone()),
            ("y".into(), nat.clone()),
            ("z".into(), nat),
            ("alias".into(), alias),
            ("h".into(), prop(st, &and_prop(strict, weak))),
        ];
        let proof = order_le(&k, st, &l, &var("x"), &var("z")).unwrap();
        let goal = prop(st, &le(var("x"), var("z")));
        assert!(has_type(&k, st, &l, &proof, &goal));
        assert!(order_le(&k, st, &l, &var("z"), &var("x")).is_none());
        l.push((format!("{END_FACT}h"), prop(st, &konst("True"))));
        assert!(order_le(&k, st, &visible(&l), &var("x"), &var("z")).is_none());
    }

    #[test]
    fn failed_arithmetic_reports_only_the_requested_goal() {
        use super::super::{holes::request, linear::GaveUp};
        use proverb_typed::Procedure;
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let l = vec![("x".into(), nat.clone()), ("y".into(), nat)];
        let le = apps(konst("Nat.le"), [var("x"), var("y")]);
        let goal = prop(st, &le);
        for procedure in [None, Some(Procedure::Linear)] {
            assert_eq!(
                solve_id(None, request(1, procedure), &k, st, &l, &goal),
                Err(Some(GaveUp::NotImplied))
            );
        }
        // A failed conjunct runs arithmetic, but does not explain
        // failure at the enclosing conjunction.
        let both = prop(st, &and_prop(le, konst("True")));
        assert_eq!(
            solve_id(None, request(2, None), &k, st, &l, &both),
            Err(None)
        );
    }

    #[test]
    fn a_fact_that_uses_a_premise_is_not_moved_away_from_it() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let eq = |level, ty, x, y| apps(c::tree::c("Eq", &[level]), [ty, x, y]);
        let (nat, v, h) = (konst("Nat"), var("v"), var("h"));
        let [zero, three] = [0u32, 3].map(|n| c::tree::nat(n.into()));
        let is_three = eq(1, nat.clone(), v.clone(), three);
        let is_zero = eq(1, nat.clone(), v.clone(), zero.clone());
        let mut l = vec![
            ("v".into(), prop(st, &nat)),
            ("h".into(), prop(st, &is_three)),
            ("e".into(), prop(st, &is_zero)),
            // `h` proves `v = 3` and not `0 = 3`
            (
                "uses".into(),
                prop(st, &eq(0, is_three, h.clone(), h.clone())),
            ),
        ];
        let known = Equation {
            ty: nat,
            call: v,
            to: zero,
            h: var("e"),
        };
        let truth = konst("True");
        for _ in 0..2 {
            let read = read_along(
                &k,
                st,
                &l,
                truth.clone(),
                std::slice::from_ref(&known),
                "$at:",
                read_at_known,
            )
            .expect("the equation itself is read at the value");
            assert!(read.facts.iter().all(|(x, ..)| x != "$at:uses"));
            // the kernel still answers in that scope
            let ty = prop(st, &truth);
            assert!(has_type(&k, st, &read.scope, &konst("True.intro"), &ty));
            // the same where `h` is set aside, which `uses` still mentions
            l = without(st, &l, &h);
            assert_eq!(prop_of(st, &l[1].1), None);
        }
    }

    #[test]
    fn a_disjunction_is_used_once_and_only_where_a_side_is_ruled_out() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let goal = konst("True");
        let disjunction = apps(konst("Or"), [konst("False"), goal.clone()]);
        let mut scope = vec![("h".into(), prop(st, &disjunction))];
        let known = facts(&k, st, &scope);
        let proof = or_cases(&k, st, &scope, &goal, &known, Use::SideLeft)
            .flatten()
            .expect("rule out the false side");
        let ty = prop(st, &goal);
        assert!(has_type(&k, st, &scope, &proof, &ty));
        for side in ["True", "False"] {
            scope.push(("known".into(), prop(st, &konst(side))));
            let known = facts(&k, st, &scope);
            assert!(
                or_cases(&k, st, &scope, &goal, &known, Use::SideLeft).is_none(),
                "{side}"
            );
            scope.pop();
        }
    }

    /// `r` from `p || q`, `p ==> r` and `q ==> r` needs both cases, so a
    /// hole leaves it and says which fact to split. With `!p`, only `q` is
    /// left. The same of a disjunction that is a part of a fact.
    #[test]
    fn a_fact_with_two_open_sides_is_named_and_not_split() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let le = |a, b| apps(konst("Nat.le"), [var(a), var(b)]);
        let (p, q, r) = (le("x", "y"), le("y", "z"), le("z", "x"));
        let implies = |a: &T, b: &T| T::Pi {
            domain: Box::new(a.clone()),
            body: Box::new(b.clone()),
        };
        let either = apps(konst("Or"), [p.clone(), q.clone()]);
        let goal = prop(st, &r);
        for (fact, name) in [
            (either.clone(), "the fact `h`"),
            (and_prop(either, konst("True")), "a fact in scope"),
        ] {
            let mut l = vec![
                ("x".into(), nat.clone()),
                ("y".into(), nat.clone()),
                ("z".into(), nat.clone()),
                ("h".into(), prop(st, &fact)),
                ("hp".into(), prop(st, &implies(&p, &r))),
                ("hq".into(), prop(st, &implies(&q, &r))),
            ];
            assert!(derive(&k, st, &l, &goal).is_none(), "{name}");
            let split = split_needed(&k, st, &l, &r).expect("a split proves it");
            let why = split_advice(&split, &[]);
            assert!(why.contains(name), "{why}");
            l.push(("not_p".into(), prop(st, &not_prop(p.clone()))));
            let proof = derive(&k, st, &l, &goal).expect("`p` is ruled out");
            assert!(has_type(&k, st, &l, &proof, &goal), "{name}");
        }
    }

    /// `!(s = none)` from `s = one(x) || s = one(y)`: each side contradicts
    /// the new fact only at the value that one of the two fixes for `s`.
    /// The same where both facts on `s` are parts of one new fact.
    #[test]
    fn a_new_fact_is_read_at_the_values_that_facts_fix() {
        let constant = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        let mut program = c::prelude().clone();
        program.inductives.push(Inductive {
            name: "test::S".into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            ctors: vec![
                Ctor {
                    name: "test::S.none".into(),
                    r#type: constant("test::S"),
                },
                Ctor {
                    name: "test::S.one".into(),
                    r#type: Term::Pi {
                        domain: Box::new(constant("Nat")),
                        body: Box::new(constant("test::S")),
                    },
                },
            ],
            after: None,
        });
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, &program);
        assert!(k.admission_error().is_none());
        let nat = prop(st, &konst("Nat"));
        let ty = prop(st, &konst("test::S"));
        let is = |t| c::tree::eq(konst("test::S"), var("s"), t);
        let one = |x| is(apps(konst("test::S.one"), [var(x)]));
        let none = is(konst("test::S.none"));
        let mut l = vec![
            ("x".into(), nat.clone()),
            ("y".into(), nat),
            ("s".into(), ty),
        ];
        let both = prop(st, &not_prop(and_prop(one("x"), none.clone())));
        let proof = derive(&k, st, &l, &both).expect("two values of `s`");
        assert!(has_type(&k, st, &l, &proof, &both));
        let either = apps(konst("Or"), [one("x"), one("y")]);
        l.push(("h".into(), prop(st, &either)));
        let goal = prop(st, &not_prop(none));
        let proof = derive(&k, st, &l, &goal).expect("neither side holds");
        assert!(has_type(&k, st, &l, &proof, &goal));
    }

    /// `False` from a fact that computes to it, which is the goal itself
    /// and not only a step to another.
    #[test]
    fn a_false_comparison_proves_false() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let number = |n: &str| T::Nat { n: n.into() };
        let wrong = c::tree::eq(konst("Nat"), number("1"), number("2"));
        let l = vec![("h".into(), prop(st, &wrong))];
        let goal = prop(st, &konst("False"));
        let proof = derive(&k, st, &l, &goal).expect("1 is not 2");
        assert!(has_type(&k, st, &l, &proof, &goal));
    }

    /// `!(p && q)` from a fact that concludes it, not by refuting a side,
    /// though `!p` is known too.
    #[test]
    fn a_fact_that_concludes_a_goal_is_used_before_its_parts_are_refuted() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let le = |a, b| apps(konst("Nat.le"), [var(a), var(b)]);
        let (p, q, r) = (le("x", "y"), le("y", "z"), le("z", "x"));
        let goal = not_prop(and_prop(p.clone(), q));
        let rule = T::Pi {
            domain: Box::new(r.clone()),
            body: Box::new(goal.clone()),
        };
        let mut l = vec![
            ("x".into(), nat.clone()),
            ("y".into(), nat.clone()),
            ("z".into(), nat),
            ("not_p".into(), prop(st, &not_prop(p))),
            ("rule".into(), prop(st, &rule)),
        ];
        let ty = prop(st, &goal);
        let refuted = derive(&k, st, &l, &ty).expect("from `!p`");
        assert!(has_type(&k, st, &l, &refuted, &ty));
        l.push(("holds".into(), prop(st, &r)));
        let direct = derive(&k, st, &l, &ty).expect("from the rule");
        assert_eq!(direct, apps(var("rule"), [var("holds")]));
        assert!(has_type(&k, st, &l, &direct, &ty));
    }

    /// Check the direct candidate itself. A failed candidate otherwise
    /// disappears into general case search and the same verdict is very
    /// expensive for long tuples.
    #[test]
    fn final_ordering_after_equal_prefix_is_a_proof() {
        let name = "std::cmp::Ordering.model";
        let mut program = c::prelude().clone();
        let sort = || Box::new(Term::Sort { level: 0 });
        program
            .definitions
            .push(proverb_core::proof_kernel::Definition {
                name: "test::wrap".into(),
                r#type: Term::Pi {
                    domain: sort(),
                    body: sort(),
                },
                value: Term::Lam {
                    domain: sort(),
                    body: Box::new(Term::Bound { index: 0 }),
                }
                .into(),
                opaque_body: false,
            });
        program.inductives.push(Inductive {
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            ctors: ["Less", "Equal", "Greater"]
                .map(|arm| Ctor {
                    name: format!("{name}.{arm}"),
                    r#type: Term::Constant {
                        name: name.into(),
                        levels: vec![],
                    },
                })
                .into(),
            after: None,
        });
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, &program);
        assert!(k.admission_error().is_none());
        let order = konst(name);
        let snap = id(st, &order);
        let x = c::LogicalTy::Snap {
            s: c::terms::mk::scalar(st, snap),
        };
        let contract = |p: T, at: T| {
            apps(
                c::tree::c("std::cmp::Ordering.model.rec", &[1]),
                [
                    lam(order.clone(), T::Sort { u: 0 }),
                    not_prop(p.clone()),
                    p.clone(),
                    not_prop(p),
                    at,
                ],
            )
        };
        let first = T::Model {
            t: Box::new(var("x")),
            r: Box::new(order.clone()),
        };
        let locals = vec![
            ("P".into(), prop(st, &T::Sort { u: 0 })),
            ("Q".into(), prop(st, &T::Sort { u: 0 })),
            ("x".into(), x),
            ("hx".into(), prop(st, &contract(var("P"), first))),
            (
                "matched".into(),
                prop(
                    st,
                    &eq(
                        T::ShapeTy {
                            s: c::ShapeTree::Scalar {
                                r#type: Box::new(order.clone()),
                            },
                        },
                        var("x"),
                        konst(&format!("{name}.Equal")),
                    ),
                ),
            ),
            ("y".into(), prop(st, &order)),
            ("hy".into(), prop(st, &contract(var("Q"), var("y")))),
        ];
        let goal = contract(and_prop(var("P"), var("Q")), var("y"));
        let proof = ordering_prefix(&k, st, &locals, &goal).expect("direct candidate");
        let t = id(st, &proof);
        let a = prop(st, &goal);
        k.check(st, &locals, &t, &a).unwrap();

        // Compare the actual proof, not just the verdict: general search
        // can otherwise hide a candidate whose slot order is wrong.
        let wrapped = |a, b| {
            contract(
                c::tree::app(konst("test::wrap"), and_prop(var(a), var(b))),
                var("y"),
            )
        };
        let target = prop(st, &wrapped("P", "Q"));
        assert_eq!(stored_comparison(&k, st, &locals, &target), Some(t));
        let reversed = prop(st, &wrapped("Q", "P"));
        assert_eq!(stored_comparison(&k, st, &locals, &reversed), None);

        // A written argument is mandatory even when the stored comparison
        // shortcut can prove exactly this goal from the other premises.
        let mut marked = locals.to_vec();
        marked.push(("unrelated".into(), prop(st, &konst("True"))));
        marked.push((
            format!("{WRITTEN_FACT}7.unrelated"),
            prop(st, &konst("True")),
        ));
        assert_eq!(stored_comparison(&k, st, &marked, &target), Some(t));
        let hole = super::super::holes::written_proof(7);
        assert_eq!(solve_id(None, hole, &k, st, &marked, &target), Err(None));
    }

    #[test]
    fn component_slots_do_not_capture_bound_variables_or_other_holes() {
        let st = &mut c::new_store();
        for t in [T::Bound { i: 0 }, T::Hole { id: 0 }] {
            let term = id(st, &t);
            assert!(comparison_spine(st, term, &mut Vec::new()).is_none());
        }
    }

    #[test]
    fn projecting_a_single_component_matches_the_full_split() {
        let both = and_prop(and_prop(var("a"), var("b")), and_prop(var("c"), var("d")));
        let mut fields = vec![];
        split_and(T::Bound { i: 0 }, &both, &mut fields);
        for (i, (expected, _)) in fields.iter().enumerate() {
            let (actual, last) = comparison_field(&both, i).unwrap();
            assert_eq!(&actual, expected);
            assert_eq!(last, i + 1 == fields.len());
        }
        assert_eq!(comparison_field(&both, fields.len()), None);
    }
}
