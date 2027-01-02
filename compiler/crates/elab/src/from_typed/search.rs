//! Elaboration's search for the proof of a hole (`elab.hole`). The checker
//! asks it at each hole and checks what it returns where the hole stands,
//! so the search proposes terms and never decides validity itself.
//!
//! Its steps are those of `logic.hole.principle`: nothing has to be told to
//! them, and none proves the goal twice. A fact with two sides is used only
//! where the other facts rule one out ([`ruled_out`]). What a `bool` decides
//! is in [`decisions`] and the steps from one equation to another in
//! [`equations`](super::equations).
//!
//! A fact that states the goal and arithmetic come first, then the
//! [`table`](super::table) of what the scope says, to which equal terms are
//! the same (`logic.hole.equal`). It proves nearly every goal. What follows is
//! for those that it misses.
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

use proverb_core::chapter13 as c;
use proverb_core::chapter13::error::Why;
use proverb_core::chapter13::snaps::{SnapDecl, field_names};
use proverb_core::chapter13::terms::{
    self, ShapeView, Terms, TmIds, View, instantiate, mk, shift, unshift,
};
use proverb_core::layered::LayeredVec;
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, Sym};
use std::rc::Rc;

use super::arrays::{AtLengths, Measured};
use super::embedded::SetAside;
use super::linear::Eliminator;
use super::readings::{Scoped, follows, reading};
use super::term::{
    Along, At, Sought, Tm, abstract_term, aligned, any, applied_after, args_of, beta_head,
    bind_var, bool_const, bool_eq, bool_value, by_place, closed, each, each_of, elimination,
    eliminator, eq_at, eq_parts, field, has_loose, head, head_const, holds, into, is_const,
    is_elimination, is_nat, konst, lets, negation, occurs, pi, plain_parts, replace, rewrite_term,
    spine, split_last, subst_var, tm, under, used, value_parts, visit,
};
use super::{by_form, deciders, decisions, equations as steps, open_bodies};

/// The proposition `t`, as a logical type.
pub(super) fn prop(t: Tm) -> c::LogicalTy {
    c::LogicalTy::Ty { r#type: t }
}

/// The type `t` of a variable, as its entry in the logical context: a
/// snapshot type is entered as its shape, from which the kernel reads the
/// variable's fields.
pub(super) fn entry(st: &Store, t: Tm) -> c::LogicalTy {
    match st.tm_view(t) {
        View::ShapeTy { s } => c::LogicalTy::Snap { s },
        _ => prop(t),
    }
}

/// The proposition of `a`, where `a` is one: a defined entry's type is its
/// proposition as well (`core.ctx`).
pub(super) fn prop_of(a: &c::LogicalTy) -> Option<Tm> {
    match a {
        c::LogicalTy::Ty { r#type } => Some(*r#type),
        c::LogicalTy::Defined { r#type, .. } => prop_of(r#type),
        _ => None,
    }
}

/// `a` as the type of a proof the search no longer uses as a fact. The name
/// stays in scope: a definition after it may mention it, and one that
/// mentions a name out of scope loses its value.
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

/// `l` with the facts that `used` names set aside.
pub(super) fn without_facts(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    used: impl Fn(&str) -> bool,
) -> Vec<(String, c::LogicalTy)> {
    l.iter()
        .map(|(x, a)| {
            let a = if used(x) { set_aside(st, a) } else { a.clone() };
            (x.clone(), a)
        })
        .collect()
}

/// `L |- t : a`.
pub(super) fn has_type(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    a: &c::LogicalTy,
) -> bool {
    k.has_type(st, l, &t, a)
}

/// `t` and `u` convert under `l`.
pub(super) fn same(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    u: Tm,
) -> bool {
    t == u || k.same(st, l, &t, &u)
}

/// The first of `candidates` that converts to `t` under `l`.
pub(super) fn first_same(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    candidates: &[Tm],
) -> Option<usize> {
    let refs: Vec<&Tm> = candidates.iter().collect();
    k.first_same(st, l, &t, &refs)
}

/// Whether `t` is the case analysis of a snapshot on a known variant,
/// applied to any arguments: a match whose arms take the equation of the
/// value they matched is applied to its proof (`logic.match`).
fn known_cases(st: &Store, t: Tm) -> bool {
    matches!(st.tm_view(head(st, t)), View::Cases { t, .. }
        if matches!(st.tm_view(t), View::Variant { .. }))
}

/// `t` with its head reduced under `l`, where it reduces.
pub(super) fn reduce_head(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    k.reduce_head(st, l, &t)
}

/// [`derive`] at the proposition `t`.
pub(super) fn derive_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    derive(k, st, l, &prop(t))
}

/// [`fact`] at the proposition `t`.
fn fact_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    fact(k, st, l, &prop(t))
}

/// [`solve`] at the proposition `t`.
fn solve_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    solve(k, st, l, &prop(t))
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
    t: Tm,
) -> Option<Tm> {
    solve_new(k, st, l, inner, &prop(t), &mut None)
}

/// How many goals a search may ask for that only chooses what an error says.
/// Every fact that denies something is a way to a contradiction, and each
/// starts a search of its own: without a limit this can take far longer than
/// the search that failed. Of the 26,000 searches that find a proof in std
/// and the examples, the largest asks for 246.
const GOALS_FOR_ADVICE: usize = 256;

/// Finds proofs from the facts in scope.
#[derive(Clone, Copy)]
pub struct FactSearch;

impl FactSearch {
    /// The fact whose two cases would each give what [`Self::check`] does
    /// not find, which the program can split ([`split_needed`]).
    fn split_needed(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<Tm> {
        let aside = SetAside::of(k, st, l, a);
        let (l, a) = aside.as_ref().map_or((l, a), |s| (&s.scope, &s.goal));
        k.asking_at_most(GOALS_FOR_ADVICE, || split_needed(k, st, l, prop_of(a)?))
    }

    /// Explain the contradiction using the hypotheses actually referenced
    /// by the proof of False that `unreachable(_)` would use.
    fn impossible(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
        names: &[(String, String)],
    ) -> Option<Why> {
        if prop_of(a).is_none_or(|a| is_const(st, a, "False")) {
            return None;
        }
        let falsity = tm!(st, ["False"]);
        let proof = k.asking_at_most(GOALS_FOR_ADVICE, || self.check(k, st, l, &prop(falsity)))?;
        let mut used = Vec::new();
        for (name, ty) in l {
            if proof.any_var(st, &|x| x == name)
                && prop_of(ty).is_some_and(|t| proof_domain(k, st, l, t))
                && let Some(fact) = super::strategy::describe_fact(k, st, l, names, name, ty)
            {
                used.push(fact);
            }
        }
        let message = if used.is_empty() {
            IMPOSSIBLE.to_owned()
        } else {
            format!(
                "{IMPOSSIBLE}. The proof of `False` uses {}",
                used.join(" and ")
            )
        };
        Some(Why::Note(message.into()))
    }

    /// Why there is no [`Self::check`], where the program can do something
    /// about it: a place that the facts rule out, a fact with two sides to
    /// write a case of, or a step for arithmetic that is too large or not
    /// linear.
    pub(super) fn why(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
        names: &[(String, String)],
    ) -> Option<Why> {
        if let Some(reason) = self.impossible(k, st, l, a, names) {
            return Some(reason);
        }
        if let Some(fact) = self.split_needed(k, st, l, a) {
            return Some(Why::Note(split_advice(st, fact, names).into()));
        }
        if let Some(goal) = prop_of(a)
            && let Some(("foundation::mem::partition_fits", _, _)) = spine(st, goal)
        {
            return Some(Why::Note(
                "the checker cannot prove that both the live prefix and the full capacity fit. Check both count bounds and both byte totals, or supply their proofs with `partition_by_counts`".into(),
            ));
        }
        let why = stopped(k, st, l, a)?;
        why.by_its_size_or_form().then(|| note(&why))
    }

    /// The proof of `a` for `hole`, which is a hole with its request.
    pub(super) fn solution(
        &self,
        hole: Tm,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Result<Tm, Option<Why>> {
        at_hole(k, l, || {
            if let View::App { .. } = st.tm_view(hole) {
                return super::strategy::prove(self, k, st, l, hole, a);
            }
            self.check(k, st, l, a).ok_or(None)
        })
    }

    /// The proof of `a` for a hole with no request, or why there is none.
    pub(super) fn unasked(
        &self,
        kernel: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Result<Tm, Option<Why>> {
        if let Some((l, a)) = &open_bodies::opened(kernel, st, l, a) {
            return self.unasked_as_is(kernel, st, l, a);
        }
        self.unasked_as_is(kernel, st, l, a)
    }

    /// [`Self::unasked`] in a scope whose `open` fns are opened.
    fn unasked_as_is(
        &self,
        kernel: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Result<Tm, Option<Why>> {
        let found = solve_hole(kernel, st, l, a);
        // The kernel reads no goal about such a value, so a proof found
        // for one fails its check.
        if unrepresented(st, a) {
            return match found {
                Ok(p) if kernel.check(st, l, &p, a).is_ok() => Ok(p),
                _ => Err(Some(Why::Note(UNREPRESENTED.into()))),
            };
        }
        let why = match found {
            Ok(p) => return Ok(p),
            Err(why) => why,
        };
        if let Some(p) = by_laws(kernel, st, l, a) {
            return Ok(p);
        }
        if prop_of(a).is_some_and(|a| kernel.mentions_unrepresented(st, l, a)) {
            return Err(Some(Why::Note(UNREPRESENTED.into())));
        }
        if let Some(reason) = self.impossible(kernel, st, l, a, &[]) {
            return Err(Some(reason));
        }
        if let Some(fact) = self.split_needed(kernel, st, l, a) {
            return Err(Some(Why::Note(split_advice(st, fact, &[]).into())));
        }
        let why = why.or_else(|| stopped(kernel, st, l, a));
        Err(match why {
            Some(why) => Some(note(&why)),
            None => super::strategy::wanted(kernel, st, l, a)
                .map(|goal| Why::Note(format!("nothing in scope proves `{goal}`").into())),
        })
    }

    /// The strategy `check` (`logic.hole`): what fills a hole that asks for
    /// no other.
    pub(super) fn check(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<Tm> {
        if let Some((l, a)) = open_bodies::opened(k, st, l, a) {
            return check(k, st, &l, &a, &mut None);
        }
        check(k, st, l, a, &mut None)
    }
}

/// A record premise under a binder may combine field facts proved
/// separately under that same binder. Preserve the quantifier when
/// looking up each conjunct. Build ordinary pointwise conjunction.
fn quantified_fields(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let (domain, body) = pi(st, goal)?;
    let [p, q] = args_of(st, body, "And")?;
    let part = |st: &mut Store, t| {
        let all = mk::pi(st, domain, t);
        let proof = fact(k, st, l, &prop(all))
            .or_else(|| quantified_fields(k, st, l, all))
            .or_else(|| check_aside(k, st, l, &prop(all), &mut None))?;
        let f = shift(st, proof, 1);
        let x = mk::bound(st, 0);
        Some(mk::app(st, f, x))
    };
    let left = part(st, p)?;
    let right = part(st, q)?;
    let proof = tm!(st, ["And.intro" p q left right]);
    Some(mk::lam(st, domain, proof))
}

/// The search of a hole for the goal `a`.
pub(super) fn check(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    // A goal that a fact states, and a closed one that computes, need no more
    // of the scope, which all that follows reads in full.
    if let Some(goal) = prop_of(a)
        && let Some(p) = by_a_fact(k, st, l, goal)
            .or_else(|| by_computation(k, st, l, goal))
            .or_else(|| by_the_case(k, st, l, goal))
    {
        return Some(p);
    }
    // A caller-local introduction is an ordinary implication. Its
    // premise contains field equalities or replayed side conditions.
    // Check the application at the original goal, including on replay.
    if let Some((name, intro)) = l.last()
        && name == c::protection::INTRO
        && let Some((premise, conclusion)) = implication(st, prop_of(intro)?)
        && Some(conclusion) == prop_of(a)
    {
        // A supplied proof can have convertible but differently spelled
        // dictionary arguments. Try it before requiring a stronger
        // structural premise, without the proposed introduction in scope.
        let caller = &l[..l.len() - 1];
        if let Some(proof) = fact(k, st, caller, a) {
            return Some(proof);
        }
        let proof = check(k, st, caller, &prop(premise), failure)
            .or_else(|| quantified_fields(k, st, caller, premise))?;
        let f = mk::var(st, name);
        return Some(mk::app(st, f, proof));
    }
    // The surface proposition @(false) elaborates to false === true.
    // Ask the same question as for False and transport its proof to the
    // Boolean spelling, including contradictions found outside arithmetic.
    if let Some(goal) = prop_of(a)
        && let Some((term, true)) = decided(st, goal)
        && is_const(st, term, "Bool.false")
    {
        let falsity = konst(st, "False");
        if let Some(p) = check(k, st, l, &prop(falsity), failure) {
            return Some(tm!(st, ["False.elim" @[0] goal p]));
        }
    }
    if let Some(goal) = prop_of(a)
        && let Some(p) =
            comparison(k, st, l, goal, failure).or_else(|| joined_comparisons(k, st, l, goal))
    {
        return Some(p);
    }
    if let Some(goal) = prop_of(a)
        && let Some(p) = super::table::prove(k, st, l, goal)
    {
        return Some(p);
    }
    if let Some(goal) = prop_of(a)
        && let Some(known) = Measured::of(k, st, l, goal)
    {
        let p = check_aside(k, st, &known.scope, &prop(known.goal), failure)?;
        return known.restore(st, p);
    }
    if let Some(p) = check_aside(k, st, l, a, failure) {
        return Some(p);
    }
    by_named_again(k, st, l, prop_of(a)?)
}

/// `goal`, which speaks of the pointer `q` of a place, from what the scope
/// says of another pointer named for the same place: `&xs[i..]` written
/// twice names two, and what is known of the second says that they are
/// equal (`core.place.ptr`).
fn by_named_again(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let address = |x: &str| super::addresses::is_address(x);
    if !l.iter().any(|(h, _)| address(h)) {
        return None;
    }
    let mut equal = vec![];
    for (h, a) in l.iter().filter(|(h, _)| address(h)) {
        let Some(p) = prop_of(a) else { continue };
        let (h, mut found) = (mk::var(st, h), vec![]);
        split_fact(k, st, h, p, &mut found);
        for (h, p) in found {
            if let Some([ty, q, r]) = eq_parts(st, p)
                && is_const(st, ty, "Ptr")
            {
                let e = Along::new(ty, q, r, h);
                equal.push(e);
                equal.push(e.back(st));
            }
        }
    }
    let said: Vec<Tm> = l
        .iter()
        .filter(|(h, _)| !address(h))
        .filter_map(|(_, a)| prop_of(a))
        .collect();
    for e in equal {
        if !occurs(st, e.t, goal) || !said.iter().any(|p| occurs(st, e.v, *p)) {
            continue;
        }
        let body = abstract_term(st, goal, e.t, 1)?;
        let moved = rewrite_term(st, goal, e.t, e.v)?;
        if let Some(p) = check_aside(k, st, l, &prop(moved), &mut None) {
            return Some(e.transport(st, body, p));
        }
    }
    None
}

/// Whether `goal` compares two numbers.
pub(super) fn compares(st: &Store, goal: Tm) -> bool {
    match head_const(st, goal) {
        Some("Nat.le" | "Int.le" | "Int.lt") => true,
        Some("Eq") => eq_parts(st, goal)
            .is_some_and(|[ty, ..]| is_const(st, ty, "Nat") || is_const(st, ty, "Int")),
        _ => false,
    }
}

/// The comparison `goal` by reflexivity or by [`super::linear`], which prove
/// nearly all that hold. So they come before the steps for goals of every
/// kind, each of which reads the whole scope to find that it proves no
/// comparison.
pub(super) fn comparison(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    if !compares(st, goal) {
        return None;
    }
    if let Some(p) = reflexivity(k, st, l, goal) {
        return Some(p);
    }
    match super::linear::prove(k, st, l, goal) {
        Ok(p) => Some(p),
        Err(why) => {
            *failure = Some(why);
            None
        }
    }
}

/// Whether `goal` is comparisons joined by `&&` and under premises.
fn joins_comparisons(st: &Store, goal: Tm) -> bool {
    if let Some([p, q]) = args_of(st, goal, "And") {
        return joins_comparisons(st, p) && joins_comparisons(st, q);
    }
    match pi(st, goal) {
        Some((_, body)) => joins_comparisons(st, body),
        None => compares(st, goal),
    }
}

/// A conjunction of comparisons, or comparisons under a premise, each part
/// by [`comparison`] with the premises before it in scope. It comes before
/// the steps for goals of every kind for the same reason.
fn joined_comparisons(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    if compares(st, goal) || !joins_comparisons(st, goal) {
        return None;
    }
    let part = |st: &mut Store, l: &[(String, c::LogicalTy)], goal| {
        by_a_fact(k, st, l, goal)
            .or_else(|| comparison(k, st, l, goal, &mut None))
            .or_else(|| joined_comparisons(k, st, l, goal))
    };
    if let Some([p, q]) = args_of(st, goal, "And") {
        let hp = part(st, l, p)?;
        let hq = part(st, l, q)?;
        return Some(tm!(st, ["And.intro" p q hp hq]));
    }
    let (domain, body) = pi(st, goal)?;
    if !proof_domain(k, st, l, domain) {
        return None;
    }
    let h = format!("$intro{}", fresh(l, &["$intro"]));
    let var = mk::var(st, &h);
    let body = instantiate(st, body, var);
    let mut inner = l.to_vec();
    inner.push((h.clone(), entry(st, domain)));
    // The premise is often denied outright: a function that says what holds
    // if it returns `true` returns `false`.
    let proof = match decided_both_ways(k, st, &inner, true, &[(var, domain)]) {
        Some(p) => tm!(st, ["False.elim" @[0] body p]),
        None => part(st, &inner, body)?,
    };
    let proof = bind_var(st, proof, &h)?;
    Some(mk::lam(st, domain, proof))
}

/// [`check`], once the lengths of the arrays written out are known.
fn check_aside(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    k.keeping_found(|| {
        if let Some(aside) = SetAside::of(k, st, l, a) {
            let p = check_scope(k, st, &aside.scope, &aside.goal, failure)?;
            return aside.restore(st, p);
        }
        check_scope(k, st, l, a, failure)
    })
}

/// [`check`] in a scope whose large proofs are set aside. The facts are read
/// at the values they fix before anything else, since a goal that needs that
/// has every other step fail first.
fn check_scope(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    if let Some(goal) = prop_of(a)
        && let Some(p) = known_values_read(k, st, l, goal)
    {
        return Some(p);
    }
    solve_whole(k, st, l, a, failure).or_else(|| read_one_fact(k, st, l, prop_of(a)?))
}

pub(super) const END_FACT: &str = "$end.";

/// The marker fact `{CONTINUED_FACT}{n}.{x}` (a `True`, erased) names the
/// fact `x` of a `?`'s operand, for the hole `n` of
/// [`super::holes::continued`].
pub(super) const CONTINUED_FACT: &str = "$continued.";

/// The fact of the operand of the `?` whose proof is the hole `id`.
fn operand_fact(id: u32, l: &[(String, c::LogicalTy)]) -> Option<&str> {
    let marker = format!("{CONTINUED_FACT}{}.", id % super::holes::LIMIT);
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
) -> Option<(Tm, Tm)> {
    let at = l.iter().position(|(x, _)| x == h)?;
    let given = prop_of(&l[at].1)?;
    let (branch, _) = l[..at]
        .iter()
        .rev()
        .find(|(x, a)| matches!(a, c::LogicalTy::Snap { .. }) && given.any_var(st, &|y| y == x))?;
    let branch = mk::var(st, branch);
    let e = known_constructors(k, st, l, 0, &[])
        .into_iter()
        .find(|e| e.t == branch)?;
    let body = abstract_term(st, given, e.t, 1)?;
    let prop = rewrite_term(st, given, e.t, e.v)?;
    let h = mk::var(st, h);
    let proof = Along { level: 1, ..e }.forward(st, body, h);
    Some((computed_values(k, st, l, prop), proof))
}

/// Core retains the entire telescope for checking. Only the elaborator
/// restricts automatic search at a hole. A block exit is a generated True
/// binding, never a source name. Most searches have no exits to apply.
fn visible<'l>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &'l [(String, c::LogicalTy)],
) -> std::borrow::Cow<'l, [(String, c::LogicalTy)]> {
    if !super::readings::has_ends(k, st, l) {
        return std::borrow::Cow::Borrowed(l);
    }
    let ended: std::collections::BTreeSet<_> = l
        .iter()
        .filter_map(|(x, _)| x.strip_prefix(END_FACT))
        .collect();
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

/// Why a fact about a value of a type with no snapshot type yet has no
/// proof.
const UNREPRESENTED: &str = "the compiler does not support facts about values of this type yet, such as a type that contains itself";

/// Whether the proposition `a` is about a value of a type that has no
/// snapshot type yet.
fn unrepresented(st: &Store, a: &c::LogicalTy) -> bool {
    fn go(st: &Store, id: Id, seen: &mut FxMap<Id, ()>) -> bool {
        // An unrepresented node is a Core extension. Pure kernel
        // subtrees include most of a type's exact keys. Local variables
        // do not summarize their annotations, so inspect them as well.
        let info = st.info(id);
        if (!info.has_other_core() && !info.has_local()) || seen.insert(id, ()).is_some() {
            return false;
        }
        if terms::is_tm(st, id) && matches!(st.tm_view(Tm::from(id)), View::Unrepresented { .. }) {
            return true;
        }
        let mut found = false;
        st.children(id, &mut |child| found = found || go(st, child, seen));
        found
    }
    prop_of(a).is_some_and(|goal| go(st, goal.0, &mut FxMap::default()))
}

/// Whether to print what [`AbstractSnapshots`] could not translate.
fn traces_opaque() -> bool {
    std::env::var_os("PROVERB_TRACE_OPAQUE").is_some()
}

/// A snapshot's public type and conversion, as emitted before the
/// representation replaces the type parameters of the source program.
#[derive(Clone, Copy)]
struct PublicValue {
    concrete: Tm,
    snapshot: Tm,
    model: Tm,
    read: Tm,
}

/// Re-open the source telescope for search. No equality or conversion on
/// the private representation is available until the proof is specialized.
#[derive(Default)]
struct AbstractSnapshots {
    scope: Vec<(String, c::LogicalTy)>,
    back: Vec<(Sym, Tm)>,
    snapshots: FxMap<Tm, PublicValue>,
    models: FxMap<Tm, Tm>,
    payloads: FxMap<Tm, Tm>,
    arguments: FxMap<Tm, [Tm; 8]>,
    /// The types of terms under `scope`. To ask the kernel compares the
    /// whole scope with the one it has.
    types: std::cell::RefCell<FxMap<Tm, Tm>>,
    /// What [`Self::term`] made of each part, under `scope` and `snapshots`.
    terms: std::cell::RefCell<FxMap<Id, Id>>,
}

fn is_rec(st: &Store, t: Tm) -> bool {
    head_const(st, t).is_some_and(|h| h.ends_with(".rec"))
}

impl AbstractSnapshots {
    fn type_of(&self, k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm) -> Option<Tm> {
        if let Some(&ty) = self.types.borrow().get(&t) {
            return Some(ty);
        }
        let (ty, _) = k.type_of(st, &self.scope, &t)?;
        self.types.borrow_mut().insert(t, ty);
        Some(ty)
    }

    // Concrete lowering can use a primitive Model instead of the
    // expanded component reader. Compare both at the same reader from
    // the recorded snapshot, including inside logical applications.
    fn same_readers(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        back: Tm,
        concrete: Tm,
    ) -> bool {
        let concrete = replace(st, concrete, &|_, _| false, &mut |st, u, _| {
            let v = match st.tm_view(u) {
                View::Model { t, .. } => t,
                _ => *self
                    .models
                    .get(&u)
                    .or_else(|| self.models.get(&Self::beta(st, u)))?,
            };
            let info = self.snapshots.get(&v)?;
            let f = terms::subst(st, info.read, &self.back);
            let t = mk::app(st, f, v);
            Some(beta_head(st, t))
        });
        same(k, st, l, back, concrete)
    }

    /// Only the values of Now and final! have been resolved by Core.
    /// Translate their snapshot annotations, leaving the proposition's
    /// source type arguments (including nullary constructors) intact.
    fn paired(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        name: &str,
        public: Tm,
        concrete: Tm,
    ) -> c::LogicalTy {
        let public = replace(st, public, &|_, _| false, &mut |st, u, _| {
            self.snapshots
                .contains_key(&u)
                .then(|| self.snapshot(st, u))
                .filter(|v| *v != u)
        });
        if traces_opaque() {
            let back = terms::subst(st, public, &self.back);
            if !same(k, st, l, back, concrete) && !self.same_readers(k, st, l, back, concrete) {
                eprintln!("mismatched opaque pair {name}");
            }
        }
        prop(Self::projected(k, st, public))
    }

    fn capture(
        facts: &[(String, Tm, Tm)],
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        goal: &c::LogicalTy,
    ) -> Option<Self> {
        use c::LogicalTy as L;
        if !l.iter().any(|(n, _)| n.starts_with("$opaque")) {
            return None;
        }
        let mut out = Self::default();
        let mut defs = FxMap::default();
        for (n, t) in l {
            let L::Defined { r#type, value } = t else {
                continue;
            };
            if n.starts_with("$some") {
                out.scope.push((n.clone(), (**r#type).clone()));
                out.back.push((st.sym(n), *value));
            }
            defs.insert(n.as_str(), (*value, r#type.as_ref()));
        }
        for group in out.back.as_chunks::<8>().0 {
            let args = std::array::from_fn(|i| {
                let name = st.name(group[i].0).to_owned();
                mk::var(st, &name)
            });
            out.arguments.insert(args[0], args);
        }
        // Evidence for the bounds on a hidden type is a variable too.
        for (n, value, ty) in facts {
            let known = |x: &str| out.scope.iter().any(|(n, _)| n == x);
            if n.starts_with(c::kernel::EVIDENCE) && !ty.any_var(st, &|x| !known(x)) {
                out.scope.push((n.clone(), entry(st, *ty)));
                out.back.push((st.sym(n), *value));
            }
        }
        let mut elements = FxMap::default();
        for (n, t) in l {
            let Some(base) = n
                .strip_suffix(".public")
                .filter(|x| x.starts_with("$opaque"))
            else {
                continue;
            };
            let L::Defined { r#type, value } = t else {
                continue;
            };
            let View::Pi { domain, body } = st.tm_view(prop_of(r#type)?) else {
                continue;
            };
            let (v, ty) = *defs.get(base)?;
            let concrete = match ty {
                L::Ty { r#type } => *r#type,
                L::Snap { s } => mk::shape_ty(st, *s),
                _ => continue,
            };
            let [_, _, _, d, e, f, g, h] = super::logic::type_vars(base);
            if let [Some(d), Some(e), Some(f), Some(g), Some(h)] =
                [d, e, f, g, h].map(|n| defs.get(n.as_str()).map(|p| p.0))
            {
                out.arguments
                    .insert(domain, [domain, body, *value, d, e, f, g, h]);
            }
            let image = defs.get(format!("{base}.model").as_str())?.0;
            out.snapshots.insert(
                v,
                PublicValue {
                    concrete,
                    snapshot: domain,
                    model: body,
                    read: *value,
                },
            );
            if let Some(&(read, elem)) = defs.get(format!("{base}.element").as_str())
                && let Some((snapshot, model)) = prop_of(elem).and_then(|p| pi(st, p))
            {
                let (direct, ty) = *defs.get(format!("{base}.direct").as_str())?;
                let (concrete, _) = pi(st, prop_of(ty)?)?;
                elements.insert(
                    v,
                    (
                        PublicValue {
                            concrete,
                            snapshot,
                            model,
                            read,
                        },
                        direct,
                    ),
                );
            }
            out.models.insert(image, v);
            out.models.insert(Self::beta(st, image), v);
            let reduced = Self::projected(k, st, v);
            if reduced != v {
                let info = out.snapshots[&v];
                out.snapshots.entry(reduced).or_insert(info);
                out.models.insert(Self::projected(k, st, image), reduced);
            }
            // Contract instantiation uses the general reader, whereas a
            // source expression can use the direct conversion. Both denote
            // the model of this same snapshot.
            let f = terms::subst(st, *value, &out.back);
            let applied = mk::app(st, f, v);
            let contract = Self::beta(st, applied);
            out.models.insert(contract, v);
        }
        // An indexed expression need not introduce a local. Recover its
        // reader from the array, including a fresh value written by a call.
        if !elements.is_empty() {
            let mut reads = vec![];
            let mut lists = FxMap::default();
            for (&v, &info) in &elements {
                if let Some([_, _, list, _]) = args_of(st, v, "PSigma.mk") {
                    lists.insert(list, info);
                }
            }
            for t in l
                .iter()
                .filter_map(|(_, ty)| prop_of(ty))
                .chain(prop_of(goal))
                .chain(l.iter().filter_map(|(n, t)| match t {
                    L::Defined { value, .. } if n.starts_with("$opaque.goal.") => Some(*value),
                    _ => None,
                }))
                .chain(facts.iter().map(|(_, _, p)| *p))
            {
                visit(st, t, &mut |u, _| {
                    if let Some([_, xs, _, _]) = args_of(st, u, "List.get")
                        && let Some(&info) = lists.get(&xs).or_else(|| {
                            let [_, _, p] = args_of(st, xs, "PSigma.fst")?;
                            elements.get(&p)
                        })
                    {
                        reads.push((u, info));
                    }
                    false
                });
            }
            for (v, info) in elements {
                if let Some([_, _, list, _]) = args_of(st, v, "PSigma.mk")
                    && let Some([_, _, _, update]) = args_of(st, list, "List.modify")
                    && let View::Lam { body, .. } = st.tm_view(update)
                {
                    match unshift(st, body, 1) {
                        Some(x) => reads.push((x, info)),
                        None => out.written_parts(k, st, l, body, info.0.snapshot),
                    }
                }
            }
            for (v, (info, direct)) in reads {
                out.snapshots.entry(v).or_insert(info);
                let v = Self::projected(k, st, v);
                out.snapshots.entry(v).or_insert(info);
                let f = terms::subst(st, info.read, &out.back);
                for reader in [direct, f] {
                    let applied = mk::app(st, reader, v);
                    out.models.insert(Self::beta(st, applied), v);
                    out.models.insert(beta_head(st, applied), v);
                }
            }
        }
        // A case introduces both a payload and a constructor equation.
        // The constructor is built by Core rather than a source expression.
        for (_, fact) in l {
            if let Some([_, lhs, rhs]) = prop_of(fact).and_then(|p| eq_parts(st, p)) {
                for (source, constructed) in [(lhs, rhs), (rhs, lhs)] {
                    if !matches!(
                        st.tm_view(constructed),
                        View::Variant { .. } | View::Record { .. }
                    ) {
                        continue;
                    }
                    let Some(ty) = out.snapshot_type(source) else {
                        continue;
                    };
                    if let Some(&info) = out.snapshots.get(&source) {
                        out.snapshots.entry(constructed).or_insert(info);
                    } else {
                        out.payloads.entry(constructed).or_insert(ty);
                    }
                    // Nested patterns have intermediate payloads with no
                    // source binding. Give them the types of the public
                    // variant's fields before reading the next equation.
                    if let View::ShapeTy { s } = st.tm_view(ty)
                        && let Some((_, v, values)) = variant(st, constructed)
                        && let Some(variants) = k.types().variants_of(st, s)
                        && let Some((_, payload)) =
                            variants.into_iter().find(|(name, _)| *name == v)
                        && let ShapeView::Record { fields, .. } = st.shape_view(payload)
                    {
                        for (x, (_, field)) in values.into_iter().zip(mk::parts_named(st, fields)) {
                            if matches!(st.tm_view(x), View::Var { .. }) {
                                out.payloads
                                    .entry(x)
                                    .or_insert_with(|| field_type(st, field));
                            }
                        }
                    }
                }
            }
        }
        // Call contracts can use a definitionally equal reader with
        // different internal conversions. Compare the functions only,
        // never the images of two values (e.g. a private singleton).
        let mut applications = vec![];
        let mut cases = vec![];
        for term in l
            .iter()
            .filter_map(|(_, ty)| prop_of(ty))
            .chain(prop_of(goal))
        {
            visit(st, term, &mut |t, _| {
                if let View::App { f, args } = st.tm_view(t)
                    && matches!(st.tm_view(f), View::Lam { .. })
                    && let [v] = st.args_items(args)[..]
                    && let Some(info) = out.snapshots.get(&v)
                {
                    applications.push((t, f, v, info.read));
                }
                if let View::Cases { t: v, .. } = st.tm_view(t)
                    && let Some(info) = out.snapshots.get(&v)
                    && !has_loose(st, t)
                {
                    cases.push((t, v, *info));
                }
                false
            });
        }
        // Generic enum models can be inlined at a call. Compare the
        // whole reader under a binder, never its value on a singleton.
        for (t, v, info) in cases {
            let View::Cases { s, r, u, arms, .. } = st.tm_view(t) else {
                continue;
            };
            let x = mk::bound(st, 0);
            let body = st.tm(View::Cases {
                s,
                t: x,
                r,
                u,
                arms,
            });
            let f = mk::lam(st, info.concrete, body);
            applications.push((t, f, v, info.read));
        }
        for (t, f, v, reader) in applications {
            let expected = terms::subst(st, reader, &out.back);
            if same(k, st, l, f, expected) {
                out.models.insert(t, v);
            }
        }
        // Local definitions, including named snapshots, share the type of
        // their source. Preserve the definitions themselves for conversion.
        let start = out.scope.len();
        // The public proposition of each fact that has one, by its name.
        let mut stated: FxMap<&str, Vec<(Option<Tm>, Tm)>> = FxMap::default();
        for (n, (public, _)) in &defs {
            if let Some((_, name)) = n
                .strip_prefix("$opaque.goal.")
                .and_then(|n| n.split_once('.'))
            {
                stated.entry(name).or_default().push((None, *public));
            }
        }
        for (name, concrete, public) in facts {
            let known = stated.entry(name).or_default();
            known.push((Some(*concrete), *public));
        }
        // Check the whole telescope once on the normal path. On failure,
        // rebuild incrementally so type inference for a later fact never
        // observes a malformed prefix.
        for incremental in [false, true] {
            out.scope.truncate(start);
            out.types.take();
            out.terms.take();
            for (name, ty) in l {
                if name.starts_with("$opaque") || name.starts_with("$some") {
                    continue;
                }
                let var = mk::var(st, name);
                let declared = out.snapshot_type(var);
                let ty = match ty {
                    L::Defined { value, .. } if out.snapshots.contains_key(value) => {
                        let info = out.snapshots[value];
                        out.snapshots.insert(var, info);
                        out.terms.take();
                        L::Defined {
                            r#type: entry(st, info.snapshot).into(),
                            value: out.snapshot(st, *value),
                        }
                    }
                    L::Snap { .. } if declared.is_some() => {
                        let ty = declared?;
                        let s = match st.tm_view(ty) {
                            View::ShapeTy { s } => s,
                            _ => mk::scalar(st, ty),
                        };
                        L::Snap { s }
                    }
                    _ if declared.is_some() => entry(st, declared?),
                    _ if let Some(concrete) = prop_of(ty)
                        && let Some(&(_, public)) =
                            stated.get(name.as_str()).and_then(|known| {
                                (known.iter().rev()).find(|(c, _)| c.is_none_or(|c| c == concrete))
                            }) =>
                    {
                        out.paired(k, st, l, name, public, concrete)
                    }
                    _ => out.generalize(k, st, ty),
                };
                out.scope.push((name.clone(), ty));
                if incremental && let Some((bad, why)) = k.context_error(st, &out.scope) {
                    if traces_opaque() {
                        eprintln!("omitted opaque fact {bad}: {why}");
                    }
                    out.scope.pop();
                }
            }
            if incremental || k.context_error(st, &out.scope).is_none() {
                break;
            }
        }
        // A fact about a private type can imply an unrelated proposition
        // by contradiction. The entire context must stay parametric even
        // when the goal itself is closed.
        Some(out)
    }

    /// `body` is the element of an array after a write below it, a function
    /// of the element before (`Bound 0`). The parts written have the types
    /// that the public snapshot type `ty` of the element gives them.
    fn written_parts(
        &mut self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        body: Tm,
        ty: Tm,
    ) {
        let View::ShapeTy { s } = st.tm_view(ty) else {
            return;
        };
        let named = match st.shape_view(s) {
            ShapeView::Named { name, args } => {
                let args = st.tms_items(args);
                let snap = k.types().snap(st.name(name));
                snap.and_then(|d| d.record_at(k, st, l, &args))
            }
            _ => Some(s),
        };
        let Some(fields) = named.and_then(|s| k.types().fields_of(st, s)) else {
            return;
        };
        let written: Vec<_> = match st.tm_view(body) {
            View::SetField { t, f, v } => {
                self.written_parts(k, st, l, t, ty);
                let field = fields.iter().find(|(name, _)| *name == f);
                field.map(|&(_, s)| (v, s)).into_iter().collect()
            }
            View::Record { values, .. } => (st.tms_items(values).into_iter())
                .zip(fields.into_iter().map(|(_, s)| s))
                .collect(),
            _ => return,
        };
        for (v, field) in written {
            let ty = field_type(st, field);
            match unshift(st, v, 1) {
                Some(x) => {
                    self.payloads.entry(x).or_insert(ty);
                }
                None => self.written_parts(k, st, l, v, ty),
            }
        }
    }

    fn snapshot_type(&self, t: Tm) -> Option<Tm> {
        self.snapshots
            .get(&t)
            .map(|v| v.snapshot)
            .or_else(|| self.payloads.get(&t).copied())
    }

    /// Rebuild constructor annotations using the public snapshot type at
    /// this particular occurrence. Public fields keep their original types
    /// even if one happens to coincide with the concrete witness.
    fn snapshot(&self, st: &mut Store, t: Tm) -> Tm {
        let Some(info) = self.snapshots.get(&t) else {
            return self
                .payloads
                .get(&t)
                .map_or(t, |&ty| self.constructor(st, t, ty));
        };
        match st.tm_view(t) {
            View::Record { .. } | View::Variant { .. } => self.constructor(st, t, info.snapshot),
            View::SetField { t, f, v } => {
                let t = self.snapshot(st, t);
                let v = self.snapshot(st, v);
                st.tm(View::SetField { t, f, v })
            }
            View::Field { t, f } => {
                let t = self.snapshot(st, t);
                st.tm(View::Field { t, f })
            }
            View::App { .. } => self.dependent(st, t, info),
            _ => t,
        }
    }

    fn constructor(&self, st: &mut Store, t: Tm, ty: Tm) -> Tm {
        let shape = match st.tm_view(ty) {
            View::ShapeTy { s } => Some(s),
            _ => None,
        };
        match (st.tm_view(t), shape) {
            (View::Record { values, .. }, Some(s)) => {
                let values: Vec<_> = st
                    .tms_items(values)
                    .to_vec()
                    .into_iter()
                    .map(|v| self.snapshot(st, v))
                    .collect();
                mk::record(st, s, &values)
            }
            (View::Variant { v, values, .. }, Some(s)) => {
                let values: Vec<_> = st
                    .tms_items(values)
                    .to_vec()
                    .into_iter()
                    .map(|v| self.snapshot(st, v))
                    .collect();
                let v = st.name(v).to_owned();
                mk::variant(st, s, &v, &values)
            }
            _ => t,
        }
    }

    fn dependent(&self, st: &mut Store, t: Tm, info: &PublicValue) -> Tm {
        // Dependent constructors carry their type arguments explicitly.
        let mut annotations = FxMap::default();
        Self::annotations(st, info.concrete.0, info.snapshot.0, &mut annotations);
        // An arithmetic bound is independent of the element type.
        // Keep it even when that type happens to be Bool or usize.
        let mut independent = FxMap::default();
        visit(st, t, &mut |u, _| {
            if let Some([_, _, i, h]) = args_of(st, u, "List.get") {
                independent.insert(i, ());
                // index_lt also mentions the list, so preserve just its
                // arithmetic premise. Rebuild the length certificate.
                let bound = args_of(st, h, "List.index_lt").map_or(h, |[_, _, _, _, b, _]| b);
                independent.insert(bound, ());
            }
            if let Some([_, _, i, _]) = args_of(st, u, "List.modify") {
                independent.insert(i, ());
            }
            false
        });
        replace(
            st,
            t,
            &|_, id| independent.contains_key(&Tm::from(id)),
            &mut |st, u, _| {
                if u != t && self.snapshots.contains_key(&u) {
                    return Some(self.snapshot(st, u));
                }
                // A record embeds its shape directly, not as an
                // application argument. Use the complete public
                // shape and translate each value at its own origin.
                if let View::Record { s, .. } | View::Variant { s, .. } = st.tm_view(u) {
                    let ty = mk::shape_ty(st, s);
                    let public = annotations.get(&ty).copied().unwrap_or(ty);
                    return Some(self.constructor(st, u, public));
                }
                annotations.get(&u).copied()
            },
        )
    }

    /// Pair the annotations of one constructor by position. Substitution
    /// alone cannot recover these when a scalar parameter became a product
    /// shape. Stop at a public parameter, never inspecting its implementation.
    fn annotations(st: &Store, concrete: Id, public: Id, out: &mut FxMap<Tm, Tm>) {
        if concrete == public {
            return;
        }
        if terms::is_tm(st, public) && terms::is_tm(st, concrete) {
            let ty = Tm::from(public);
            if out.insert(Tm::from(concrete), ty) == Some(ty)
                // Shapes are positional. Never collect a scalar mapping
                // from a field: (Bool, Bool) can become (S, Bool), (Bool, S)
                // or even (S, T) at this occurrence.
                || matches!(st.tm_view(ty), View::Var { .. } | View::ShapeTy { .. })
            {
                return;
            }
        }
        let children = |id| {
            let mut xs = vec![];
            st.children(id, &mut |child| xs.push(child));
            xs
        };
        for (c, p) in children(concrete).into_iter().zip(children(public)) {
            Self::annotations(st, c, p, out);
        }
    }

    // An instantiated reader may contain beta redexes inside its
    // arguments. Normalize these without unfolding a witness definition.
    fn beta(st: &mut Store, t: Tm) -> Tm {
        replace(st, t, &|_, _| false, &mut |st, u, _| {
            if !matches!(st.tm_view(u), View::App { .. }) {
                return None;
            }
            let b = beta_head(st, u);
            (b != u).then(|| Self::beta(st, b))
        })
    }

    fn public_term(&self, st: &mut Store, t: Tm) -> Option<(Tm, Tm)> {
        if let View::LetE { ty, value, body } = st.tm_view(t)
            && matches!(st.tm_view(body), View::Bound { i: 0 })
            && let Some(info) = self.snapshots.get(&value)
            && info.snapshot == ty
        {
            return Some((ty, self.snapshot(st, value)));
        }
        let source = t;
        let t = beta_head(st, t);
        let v = self
            .models
            .get(&source)
            .or_else(|| self.models.get(&t))
            .copied()
            .or_else(|| {
                (source != t)
                    .then(|| Self::beta(st, t))
                    .and_then(|u| self.models.get(&u).copied())
            })
            .or_else(|| match st.tm_view(t) {
                View::Model { t, .. } => Some(t),
                _ => None,
            });
        if let Some(v) = v
            && let Some(info) = self.snapshots.get(&v)
        {
            let snap = self.snapshot(st, v);
            let read = mk::app(st, info.read, snap);
            return Some((info.model, beta_head(st, read)));
        }
        Some((self.snapshot_type(t)?, self.snapshot(st, t)))
    }

    // Runtime type arguments include four exact-type functions after
    // the snapshot, model, reader and layout. Logic-only calls just
    // take their type, even when the application has many operands.
    fn type_arguments(st: &Store, args: &[Tm]) -> bool {
        args.get(4..8).is_some_and(|xs| {
            xs.iter().all(|&x|{
                matches!(st.tm_view(x),View::Lam{domain,..} if matches!(st.tm_view(domain),View::Sort{u:1}))
            })
        })
    }

    // Matching can refine a binder to a constructor applied to fresh
    // payloads. Infer that application before the enclosing call, just
    // as for a variable. Only a closed type can solve a type parameter.
    fn argument_type(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        arg: &mut Tm,
        bound: &[Option<Tm>],
    ) -> Option<Tm> {
        if !has_loose(st, *arg) {
            return self.type_of(k, st, *arg);
        }
        if bound.is_empty() {
            return None;
        }
        match st.tm_view(*arg) {
            View::Bound { i } => bound.iter().rev().nth(i as usize).copied().flatten(),
            View::App { f, args } if matches!(st.tm_view(f), View::Const { .. }) => {
                let args = st.args_items(args);
                if let Some(t) = self.application(k, st, f, &args, bound) {
                    *arg = t;
                }
                let mut ty = self.type_of(k, st, f)?;
                let View::App { args, .. } = st.tm_view(*arg) else {
                    return None;
                };
                for a in st.args_items(args) {
                    let (_, body) = pi(st, ty)?;
                    ty = instantiate(st, body, a);
                }
                (!has_loose(st, ty)).then_some(ty)
            }
            _ => None,
        }
    }

    /// Re-infer a call's type arguments from its public arguments. Match
    /// the formal domains by position. Replacing occurrences of the private
    /// type globally would also rewrite unrelated arguments of that type.
    fn application(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        f: Tm,
        args: &[Tm],
        bound: &[Option<Tm>],
    ) -> Option<Tm> {
        let mut signature = self.type_of(k, st, f)?;
        let rec = is_rec(st, f);
        let original = signature;
        let mut params = vec![];
        let mut positions = vec![];
        let mut fixed = args.to_vec();
        for (i, &arg) in args.iter().enumerate() {
            let (domain, body) = pi(st, signature)?;
            let actual = if matches!(st.tm_view(domain), View::Sort { u: 1 }) {
                let name = format!("$infer{i}");
                let var = mk::var(st, &name);
                params.push((name, None));
                positions.push(i);
                var
            } else {
                if !params.is_empty()
                    && (!rec || i + 1 == args.len())
                    && let Some(ty) = self.argument_type(k, st, &mut fixed[i], bound)
                {
                    let ty = beta_head(st, ty);
                    let ty = self.snapshots.get(&arg).map_or(ty, |info| info.snapshot);

                    // A reader earlier in the call may already have supplied
                    // its concrete domain. The actual snapshot determines
                    // the public arguments, by position, in either spelling.
                    if let View::ShapeTy { s } = st.tm_view(ty)
                        && let ShapeView::Named { name, args: ys } = st.shape_view(s)
                    {
                        let formal = match st.tm_view(domain) {
                            View::ShapeTy { s } => match st.shape_view(s) {
                                ShapeView::Named { name: n, args } if n == name => {
                                    st.tms_items(args).to_vec()
                                }
                                _ => vec![],
                            },
                            View::App { f, args }
                                if head_const(st, f).and_then(|s| s.strip_suffix(".snap"))
                                    == Some(st.name(name)) =>
                            {
                                st.args_items(args).to_vec()
                            }
                            _ => vec![],
                        };
                        for (x, y) in formal.into_iter().zip(st.tms_items(ys)) {
                            if let View::Var { x: id } = st.tm_view(x)
                                && let Some((_, solved)) =
                                    params.iter_mut().find(|(n, _)| n == st.name(id))
                            {
                                *solved = Some(y);
                            }
                        }
                    }
                    first_order_match(st, domain, ty, &mut params);
                }
                fixed[i]
            };
            signature = instantiate(st, body, actual);
        }
        if positions.is_empty() && (!rec || bound.is_empty()) {
            return None;
        }
        for (i, (_, ty)) in positions.into_iter().zip(params) {
            if let Some(ty) = ty {
                fixed[i] = ty;
            }
        }
        if rec && (fixed != args || !bound.is_empty()) {
            // The recursor's last argument determines its parameters.
            // Re-instantiate the motive and branch domains from the
            // signature, leaving their result expressions untouched.
            let mut ty = original;
            for (i, arg) in fixed.iter_mut().enumerate() {
                let (mut expected, body) = pi(st, ty)?;
                let mut domains = vec![];
                let mut inner = *arg;
                while let View::Lam { body, .. } = st.tm_view(inner)
                    && let Some((d, r)) = pi(st, expected)
                {
                    domains.push(d);
                    inner = body;
                    expected = r;
                }
                if !domains.is_empty() || (!bound.is_empty() && i + 1 < args.len()) {
                    inner = self.under_domains(k, st, inner, bound, &domains);
                    *arg = lams(st, &domains, inner);
                }
                ty = instantiate(st, body, *arg);
            }
        }
        for i in 0..fixed.len().saturating_sub(7) {
            if let Some(bundle) = self.arguments.get(&fixed[i])
                && fixed[i] != args[i]
                && AbstractSnapshots::type_arguments(st, &args[i..])
            {
                fixed[i..i + 8].copy_from_slice(bundle);
            }
        }
        if head_const(st, f) == Some("Eq")
            && let [ty, _, rhs] = &mut fixed[..]
            && let Some([elem]) = args_of(st, *ty, "List")
            && args_of::<1>(st, *rhs, "List.Nil").is_some()
        {
            *rhs = mk::app(st, head(st, *rhs), elem);
        }
        (fixed != args).then(|| mk::apps(st, f, fixed))
    }

    // Read through source constructors before looking up the snapshot.
    // Only project written components. Never reduce a private parameter.
    fn projected(k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm) -> Tm {
        let mut t = written_fields(k.snaps(), st, t, &mut FxMap::default());
        // A read may expose another read, in either order. Every
        // successful projection removes at least one constructor.
        loop {
            let before = t;
            t = replace(st, t, &|_, _| false, &mut |st, v, _| {
                let [_, mut list, i, _] = args_of(st, v, "List.get")?;
                if let Some([_, _, pair]) = args_of(st, list, "PSigma.fst")
                    && let Some([_, _, values, _]) = args_of(st, pair, "PSigma.mk")
                {
                    list = values;
                }
                let mut n = super::arrays::index_numeral(st, i)?;
                loop {
                    if let Some([_, old, at, update]) = args_of(st, list, "List.modify") {
                        if n == super::arrays::index_numeral(st, at)? {
                            let View::Lam { body, .. } = st.tm_view(update) else {
                                return None;
                            };
                            return unshift(st, body, 1);
                        }
                        list = old;
                        continue;
                    }
                    let [_, x, rest] = args_of(st, list, "List.Cons")?;
                    if n == 0 {
                        return Some(x);
                    }
                    list = rest;
                    n -= 1;
                }
            });
            t = written_fields(k.snaps(), st, t, &mut FxMap::default());
            if t == before {
                return t;
            }
        }
    }

    // A branch may itself eliminate any of the enclosing payloads.
    // Keep their types by de Bruijn index, leaving gaps for intervening
    // binders (e.g. an equation). Each descent visits a strict subterm.
    fn under_domains(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        body: Tm,
        outer: &[Option<Tm>],
        domains: &[Tm],
    ) -> Tm {
        let mut bound = outer.to_vec();
        bound.extend(domains.iter().copied().map(Some));
        let n = bound.len();
        replace(st, body, &|_, _| false, &mut |st, x, depth| {
            if !has_loose(st, x) {
                return None;
            }
            bound.resize(n + depth as usize, None);
            match st.tm_view(x) {
                View::Cases { .. } => self.case(k, st, x, &bound),
                View::App { f, args } if matches!(st.tm_view(f), View::Const { .. }) => {
                    let args = st.args_items(args);
                    if !is_rec(st, f)
                        && !Self::type_arguments(st, &args)
                        && !args
                            .iter()
                            .any(|&a| matches!(st.tm_view(a), View::Bound { .. }))
                    {
                        return None;
                    }
                    self.application(k, st, f, &args, &bound)
                }
                _ => None,
            }
        })
    }

    // The scrutinee determines only the motive's input, the payload
    // binders and their constructor equations. Its result can be an
    // unrelated type identical to the private witness.
    fn case(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        case: Tm,
        bound: &[Option<Tm>],
    ) -> Option<Tm> {
        let View::Cases {
            s: old,
            t,
            r,
            u,
            arms,
        } = st.tm_view(case)
        else {
            return None;
        };
        if self.models.contains_key(&case) {
            return Some(case);
        }
        let ty = match st.tm_view(t) {
            View::Bound { i } => bound.iter().rev().nth(i as usize).copied().flatten()?,
            _ => self.snapshot_type(t)?,
        };
        let View::ShapeTy { s } = st.tm_view(ty) else {
            return None;
        };
        let View::Lam { body, .. } = st.tm_view(r) else {
            return None;
        };
        let r = mk::lam(st, ty, body);
        let variants = k.types().variants_of(st, s)?;
        let mut arms = st.tms_items(arms);
        for (arm, (name, payload)) in arms.iter_mut().zip(variants) {
            let ShapeView::Record { fields, .. } = st.shape_view(payload) else {
                return None;
            };
            let domains: Vec<_> = mk::parts_named(st, fields)
                .into_iter()
                .map(|(_, f)| field_type(st, f))
                .collect();
            let body = under_lams(st, *arm, domains.len())?;
            let body = replace(
                st,
                body,
                &|_, _| false,
                &mut |st, x, depth| match st.tm_view(x) {
                    View::Variant {
                        s: shape,
                        v,
                        values,
                    } if shape == old
                        && v == name
                        && depth == 0
                        && st.tms_items(values).iter().rev().enumerate().all(
                            |(j, &v)| matches!(st.tm_view(v),View::Bound{i} if i as usize==j),
                        ) =>
                    {
                        Some(st.tm(View::Variant { s, v, values }))
                    }
                    _ => None,
                },
            );
            let body = self.under_domains(k, st, body, bound, &domains);
            *arm = lams(st, &domains, body);
        }
        Some(mk::cases(st, s, t, r, u, &arms))
    }

    fn term(&self, k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm) -> Tm {
        fn go(
            view: &AbstractSnapshots,
            k: &c::kernel::Kernel<'_>,
            st: &mut Store,
            id: Id,
            memo: &mut FxMap<Id, Id>,
        ) -> Id {
            if let Some(&done) = memo.get(&id) {
                return done;
            }
            let result = if terms::is_tm(st, id)
                && let Some([_, x, y]) = eq_parts(st, Tm::from(id))
                && let Some((a, x)) = view.public_term(st, x)
                && let Some((b, y)) = view.public_term(st, y)
                && a == b
            {
                tm!(st,["Eq" @[1] a x y]).0
            } else if terms::is_tm(st, id)
                && let Some((_, v)) = view.public_term(st, Tm::from(id))
            {
                v.0
            } else {
                let mapped = st.map_children(id, &mut |st, c, _| go(view, k, st, c, memo));
                if mapped != id
                    && terms::is_tm(st, mapped)
                    && let View::Record { s, values } = st.tm_view(Tm::from(mapped))
                    && let ShapeView::Record { name, fields } = st.shape_view(s)
                    && st.name(name) == "()"
                {
                    let mut parts = mk::parts_named(st, fields);
                    for ((_, shape), value) in parts.iter_mut().zip(st.tms_items(values)) {
                        if let Some(ty) = view.type_of(k, st, value) {
                            let ty = beta_head(st, ty);
                            *shape = mk::scalar(st, ty);
                        }
                    }
                    let s = mk::record_shape(st, "()", &parts);
                    st.tm(View::Record { s, values }).0
                } else if terms::is_tm(st, mapped)
                    && (mapped != id || st.info(mapped).has_var())
                    && let View::App { f, args } = st.tm_view(Tm::from(mapped))
                    && matches!(st.tm_view(f), View::Const { .. })
                    && let Some(call) = view.application(k, st, f, &st.args_items(args), &[])
                {
                    call.0
                } else {
                    mapped
                }
            };
            memo.insert(id, result);
            result
        }
        let t = Self::projected(k, st, t);
        let t = replace(st, t, &|_, _| false, &mut |st, u, _| {
            self.case(k, st, u, &[])
        });
        let mut memo = self.terms.take();
        let t = go(self, k, st, t.0, &mut memo);
        self.terms.replace(memo);
        Tm::from(t)
    }

    fn generalize(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        t: &c::LogicalTy,
    ) -> c::LogicalTy {
        use c::LogicalTy as L;
        match t {
            L::Ty { r#type } => prop(self.term(k, st, *r#type)),
            L::Defined { r#type, value } => {
                let ty = self.generalize(k, st, r#type);
                // A preceding checked fact is available at its public
                // proposition. Its proof term has already been specialized.
                if ty != **r#type {
                    ty
                } else {
                    let public = self.term(k, st, *value);
                    let ty = if public != *value
                        && !k.proof_type(st, &self.scope, &ty)
                        && let Some(ty) = self.type_of(k, st, public)
                    {
                        let ty = beta_head(st, ty);
                        entry(st, ty)
                    } else {
                        ty
                    };
                    L::Defined {
                        r#type: ty.into(),
                        value: public,
                    }
                }
            }
            _ => t.clone(),
        }
    }
}

fn solve_hole(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Result<Tm, Option<super::linear::GaveUp>> {
    if let Some(p) = stored_comparison(k, st, l, a) {
        return Ok(p);
    }
    let mut failure = None;
    check(k, st, l, a, &mut failure).ok_or(failure)
}

fn note(why: &super::linear::GaveUp) -> Why {
    Why::Note(why.reason().into())
}

/// Why arithmetic does not prove the goal of a hole, where the search did
/// not say. Computation or a transformed goal may have failed
/// without running it on the proposition that the program has.
fn stopped(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<super::linear::GaveUp> {
    let aside = SetAside::of(k, st, l, a);
    let (l, a) = aside.as_ref().map_or((l, a), |s| (&s.scope, &s.goal));
    let goal = prop_of(a)?;
    let arithmetic = negation(st, goal).is_some()
        || matches!(
            head_const(st, goal),
            Some("Eq" | "False" | "Int.le" | "Int.lt" | "Nat.le" | "Nat.lt")
        );
    if !arithmetic {
        return None;
    }
    super::linear::prove(k, st, l, goal).err()
}

/// Project the forward relation from a named guarantee, applying the
/// proof to the same bound variables as the result. Only the resulting
/// kernel term, including the library projection, survives elaboration.
fn result_equations(
    st: &mut Store,
    name: &str,
    label: &str,
    rule: &c::LogicalTy,
) -> Option<(Tm, Tm)> {
    let (mut premise, equations) = implication(st, prop_of(rule)?)?;
    let mut domains = vec![];
    while let Some((d, body)) = pi(st, premise) {
        domains.push(d);
        premise = body;
    }
    let args = mk::args_of::<18>(st, premise, c::protection::RELATED)?;
    let mut h = mk::var(st, name);
    for i in (0..u32::try_from(domains.len()).ok()?).rev() {
        let v = mk::bound(st, i);
        h = mk::app(st, h, v);
    }
    let f = mk::c(st, "foundation::mem::parts_related", &[]);
    let projector = mk::apps(st, f, args);
    let proof = mk::app(st, projector, h);
    let proof = domains
        .into_iter()
        .rev()
        .fold(proof, |p, d| mk::lam(st, d, p));
    let elim = mk::var(st, label);
    Some((mk::app(st, elim, proof), equations))
}

/// Expose equations to ordinary search, leaving the original result
/// binding available as evidence. Substitute each proof back into the
/// solution before it can leave the search. Replay only sees the rule.
fn project_results(
    st: &mut Store,
    l: &mut std::borrow::Cow<'_, [(String, c::LogicalTy)]>,
) -> Vec<(String, Tm)> {
    let mut proofs = Vec::new();
    for i in 0..l.len() {
        let (label, rule) = &l[i];
        if let Some(name) = label.strip_prefix(c::protection::RESULT)
            && let Some((proof, equations)) = result_equations(st, name, label, rule)
        {
            proofs.push((label.clone(), proof));
            l.to_mut()[i].1 = prop(equations);
        }
    }
    proofs
}

impl FactSearch {
    /// The proof of `a` for the hole `id` in the scope `l`, of which nothing
    /// is hidden.
    fn solve_in(
        &self,
        context: &c::check::SearchContext<'_, '_>,
        id: u32,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Result<c::Tm, Option<Why>> {
        let kernel = context.kernel;
        let prove = |st: &mut Store, scope: &[(String, c::LogicalTy)], goal: &c::LogicalTy| {
            at_hole(kernel, scope, || {
                if let Some(request) = context.request {
                    super::strategy::prove(self, kernel, st, scope, request, goal)
                } else {
                    self.unasked(kernel, st, scope, goal)
                }
            })
        };
        if let Some(view) = AbstractSnapshots::capture(context.facts, kernel, st, l, a) {
            let key = format!("$opaque.goal.{id}.");
            let condition = c::check::condition_name(id);
            let stated = (l.iter().rev())
                .find_map(|(n, t)| match t {
                    c::LogicalTy::Defined { value, .. } if n.starts_with(&key) => {
                        Some((n.as_str(), *value))
                    }
                    _ => None,
                })
                .or_else(|| {
                    (context.facts.iter().rev())
                        .find(|(n, ..)| *n == condition)
                        .map(|(n, _, public)| (n.as_str(), *public))
                });
            let goal = if let Some(concrete) = prop_of(a)
                && let Some((n, public)) = stated
            {
                view.paired(kernel, st, l, n, public, concrete)
            } else {
                view.generalize(kernel, st, a)
            };
            if traces_opaque()
                && prop_of(&goal).is_some_and(|t| kernel.sort_of(st, &view.scope, &t) != Some(0))
            {
                eprintln!(
                    "invalid opaque goal {id}: {:?}",
                    c::tree::tree(st, prop_of(&goal).unwrap())
                );
            }
            let proof = prove(st, &view.scope, &goal)?;
            kernel
                .check(st, &view.scope, &proof, &goal)
                .map_err(|_| None)?;
            let specialized = terms::subst(st, proof, &view.back);
            if kernel.check(st, l, &specialized, a).is_ok() {
                return Ok(specialized);
            }
            // A concrete reader can omit a conversion, for instance
            // a list map by the identity. Try the state before unrelated
            // later calls first. A later equality can orient rewriting
            // away from a proof that already worked in that prefix.
            let prefix = l.iter().rposition(|(n, _)| a.any_var(st, &|x| x == n));
            if let Some(last) = prefix
                && let Some(next) = l
                    .iter()
                    .enumerate()
                    .skip(last + 1)
                    .find_map(|(i, (name, _))| name.starts_with('%').then_some(i))
            {
                let earlier = &l[..next];
                if let Some(sub) = AbstractSnapshots::capture(context.facts, kernel, st, earlier, a)
                    && let Ok(p) = prove(st, &sub.scope, &goal)
                    && kernel.check(st, &view.scope, &p, &goal).is_ok()
                {
                    let p = terms::subst(st, p, &view.back);
                    if kernel.check(st, l, &p, a).is_ok() {
                        return Ok(p);
                    }
                }
                if let Ok(p) = prove(st, earlier, a)
                    && kernel.check(st, l, &p, a).is_ok()
                {
                    return Ok(p);
                }
            }
        }
        prove(st, l, a)
    }
}

impl c::check::Search for FactSearch {
    fn has_public(&self, _st: &Store, l: &[(String, c::LogicalTy)], name: &str) -> bool {
        l.iter().rev().any(|(n, _)| {
            n.strip_prefix("$opaque.call.")
                .and_then(|n| n.strip_prefix(name))
                .is_some_and(|n| n.starts_with('.'))
        })
    }

    fn public_fact(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        name: &str,
        inst: &c::kernel::Inst,
        template: Tm,
    ) -> Option<c::kernel::PublicTm> {
        let mut args = vec![];
        for (i, (param, _)) in inst.types.iter().enumerate() {
            let key = format!("$opaque.call.{name}.{i}");
            if !l.iter().any(|(n, _)| n == &key) {
                continue;
            }
            for (x, y) in super::logic::type_vars(param)
                .into_iter()
                .zip(super::logic::type_vars(&key))
            {
                let (_, c::LogicalTy::Defined { value, .. }) =
                    l.iter().rev().find(|(n, _)| n == &y)?
                else {
                    return None;
                };
                args.push((x, *value));
            }
        }
        if args.is_empty() {
            return None;
        }
        k.public_tm(st, inst, &template, &args)
    }

    fn solve(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::Tm> {
        self.solve_or_why(context, st, l, a).ok()
    }

    fn solve_or_why(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Result<c::Tm, Option<Why>> {
        let Some(id) = context.hole else {
            return Err(None);
        };
        let mut l = visible(context.kernel, st, l);
        let projections = project_results(st, &mut l);
        let found = self.solve_in(&context, id, st, &l, a)?;
        Ok(found.subst(st, &projections))
    }

    fn rejected_goal(&self, st: &Store, a: &c::LogicalTy) -> Option<Why> {
        unrepresented(st, a).then(|| Why::Note(UNREPRESENTED.into()))
    }
    fn complete(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        t: &c::Tm,
        a: &c::LogicalTy,
    ) -> Result<Vec<(u32, c::Tm)>, Option<Why>> {
        let mut l = visible(context.kernel, st, l);
        let projections = project_results(st, &mut l);
        // The outermost proof hole has no preceding substitutions and
        // no binders to cross. Keep the same use-site check as proofs().
        if let Some((id, ty, hole)) = super::holes::hole_at(st, *t)
            && matches!(st.tm_view(hole), View::App { .. })
            && !has_holes(st, ty)
        {
            let goal = prop(ty);
            let proof = at_hole(context.kernel, &l, || {
                super::strategy::prove(self, context.kernel, st, &l, hole, &goal)
            })?;
            return match context.kernel.has_type(st, &l, &proof, &goal) {
                true => Ok(vec![(id, proof.subst(st, &projections))]),
                false => Err(None),
            };
        }
        let mut filled = complete_holes(self, context.kernel, st, &l, *t, a)?;
        for (_, proof) in &mut filled {
            *proof = proof.subst(st, &projections);
        }
        Ok(filled)
    }

    fn stated(
        &self,
        context: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        value: &c::Tm,
    ) -> Option<(c::Tm, Vec<(u32, c::Tm)>)> {
        let l = visible(context.kernel, st, l);
        match st.tm_view(*value) {
            View::Hole { id } if super::holes::is_continued(id) => {
                let (prop, proof) = continued(context.kernel, st, &l, operand_fact(id, &l)?)?;
                Some((prop, vec![(id, proof)]))
            }
            _ if c::terms::hole(st, *value).is_some() => None,
            View::Var { x } => {
                let ty = c::kernel::lookup(l.iter(), st.name(x))?;
                Some((prop_of(ty)?, vec![]))
            }
            _ => {
                let (mut value, mut fills) = (*value, vec![]);
                if has_holes(st, value) {
                    fills =
                        complete_holes(self, context.kernel, st, &l, value, &c::LogicalTy::None)
                            .ok()?;
                    value = value.fill(st, &fills);
                }
                let (prop, sort) = context.kernel.type_of(st, &l, &value)?;
                (sort == 0).then_some((prop, fills))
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

/// Whether a hole or a current value is left to fill in `t`.
fn has_holes(st: &Store, t: Tm) -> bool {
    let info = st.info(t.0);
    info.has_hole() || info.has_now()
}

/// A term for each hole of `t`, written where a term of type `a` is
/// wanted. A call written at its type (`let x: T = f(..); x`) whose
/// logical arguments are holes finds them by matching `T` with the type
/// wanted (first-order, no unfolding). Such an argument is a hole of the
/// call too: one of `T` alone is a proof inside a proposition that is
/// stated, as the bounds of `xs[j]` in `prove!(P) by h`. Each proof hole
/// is then the search's at its goal.
fn complete_holes(
    search: &FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    a: &c::LogicalTy,
) -> Result<Vec<(u32, Tm)>, Option<Why>> {
    let mut fills: Vec<(u32, Tm)> = vec![];
    if let (View::LetE { ty, value, body }, Some(want)) = (st.tm_view(t), prop_of(a))
        && st.tm_view(body) == (View::Bound { i: 0 })
        && c::terms::hole(st, value).is_none()
        && has_holes(st, ty)
    {
        let name = |id: u32| format!("?hole{id}");
        let of_call = value.holes(st);
        let metas: Vec<u32> = ty
            .holes(st)
            .into_iter()
            .map(|(i, _)| i)
            .filter(|i| of_call.iter().any(|(j, _)| j == i))
            .collect();
        let as_vars: Vec<(u32, Tm)> = metas.iter().map(|i| (*i, mk::var(st, &name(*i)))).collect();
        let pattern = ty.fill(st, &as_vars);
        let mut solved: Vec<(String, Option<Tm>)> =
            metas.iter().map(|i| (name(*i), None)).collect();
        first_order_match(st, pattern, want, &mut solved);
        for (i, (_, v)) in metas.iter().zip(solved) {
            fills.push((*i, v.ok_or(None)?));
        }
    }
    proofs(search, k, st, l, t, 0, &mut fills)?;
    let holes = t.holes(st);
    let unfilled = |fills: &[(u32, Tm)]| holes.iter().any(|(i, _)| fills.iter().all(|f| f.0 != *i));
    if unfilled(&fills) {
        let part = t.fill(st, &fills);
        under_binders(search, k, st, l, part, &mut fills)?;
    }
    if unfilled(&fills) {
        return Err(None);
    }
    Ok(fills)
}

/// First-order matching of `pattern` with `t`: each unsolved name of
/// `solved` that `pattern` meets is the term of `t` there, where that term
/// names no binder around it. No unfolding, and a part that does not match
/// solves nothing.
fn first_order_match(st: &mut Store, pattern: Tm, t: Tm, solved: &mut [(String, Option<Tm>)]) {
    fn go(
        st: &mut Store,
        (pattern, t): (Tm, Tm),
        depth: u32,
        solved: &mut [(String, Option<Tm>)],
        seen: &mut FxMap<(Tm, Tm, u32), ()>,
    ) {
        if !st.info(pattern.0).has_var() || seen.insert((pattern, t, depth), ()).is_some() {
            return;
        }
        match (st.tm_view(pattern), st.tm_view(t)) {
            (View::Var { x }, _) => {
                let found = solved.iter_mut().find(|(y, _)| y == st.name(x));
                if let Some((_, slot @ None)) = found {
                    *slot = unshift(st, t, depth);
                }
            }
            (View::App { .. }, View::App { .. }) => {
                if let Some((heads, args)) = aligned(st, pattern, t) {
                    go(st, heads, depth, solved, seen);
                    for pair in args {
                        go(st, pair, depth, solved, seen);
                    }
                }
            }
            (View::Pi { domain: d, body: p }, View::Pi { domain: e, body: q })
            | (View::Lam { domain: d, body: p }, View::Lam { domain: e, body: q }) => {
                go(st, (d, e), depth, solved, seen);
                go(st, (p, q), depth + 1, solved, seen);
            }
            _ => {}
        }
    }
    go(st, (pattern, t), 0, solved, &mut FxMap::default());
}

/// The proof holes of `t` written under binders (a premise of a
/// statement applied in its own proposition, `logic.prop.forall`): each
/// solved where it stands, the binders around it read as named locals
/// ([`super::holes::fill_in`]), and its proof taken from the filled term.
fn under_binders(
    search: &FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    fills: &mut Vec<(u32, Tm)>,
) -> Result<(), Option<Why>> {
    match super::holes::fill_with(search, k, st, l, t, Some(fills)) {
        Ok(_) => Ok(()),
        Err(super::holes::Unfilled::Unproved { why, .. }) => Err(why),
        Err(super::holes::Unfilled::Form) => Err(None),
    }
}

/// The proof holes of `t` under `depth` binders, each solved at its goal
/// with the holes `fills` already has filled in.
fn proofs(
    search: &FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    depth: u32,
    fills: &mut Vec<(u32, Tm)>,
) -> Result<(), Option<Why>> {
    if !st.info(t.0).has_hole() {
        return Ok(());
    }
    if let Some((id, ty, hole)) = super::holes::hole_at(st, t) {
        // a hole under a binder is left for [`under_binders`]
        if depth > 0 || fills.iter().any(|(j, _)| *j == id) {
            return Ok(());
        }
        let goal = ty.fill(st, fills);
        proofs(search, k, st, l, goal, depth, fills)?;
        let goal = goal.fill(st, fills);
        return proof(search, k, st, l, (id, hole), goal, fills);
    }
    match st.tm_view(t) {
        View::App { f, args } => {
            proofs(search, k, st, l, f, depth, fills)?;
            let args = st.args_items(args);
            for (i, &a) in args.iter().enumerate() {
                let Some(id) = c::terms::hole(st, a) else {
                    proofs(search, k, st, l, a, depth, fills)?;
                    continue;
                };
                if depth > 0 || fills.iter().any(|(j, _)| *j == id) {
                    continue;
                }
                // the call up to the hole, which takes it next
                let before = mk::apps(st, f, args[..i].iter().copied()).fill(st, fills);
                let goal = super::holes::premise(k, st, l, before).ok_or(None)?;
                proof(search, k, st, l, (id, a), goal, fills)?;
            }
            Ok(())
        }
        View::LetE { ty, value, body } => {
            proofs(search, k, st, l, ty, depth, fills)?;
            proofs(search, k, st, l, value, depth, fills)?;
            proofs(search, k, st, l, body, depth + 1, fills)
        }
        View::Lam { domain, body } | View::Pi { domain, body } => {
            proofs(search, k, st, l, domain, depth, fills)?;
            proofs(search, k, st, l, body, depth + 1, fills)
        }
        _ => Ok(()),
    }
}

/// The search's proof of `hole`, the hole `id`, at `goal`, added to `fills`.
fn proof(
    search: &FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    (id, hole): (u32, Tm),
    goal: Tm,
    fills: &mut Vec<(u32, Tm)>,
) -> Result<(), Option<Why>> {
    if has_holes(st, goal) {
        return Err(None);
    }
    let goal = prop(goal);
    // what the search proposes is checked before it is taken
    let p = match search.solution(hole, k, st, l, &goal) {
        Ok(p) => p,
        // a strategy is not to be replaced
        Err(why) if matches!(st.tm_view(hole), View::App { .. }) => {
            return Err(why);
        }
        Err(why) => by_laws(k, st, l, &goal).ok_or(why)?,
    };
    if !has_type(k, st, l, p, &goal) {
        return Err(None);
    }
    fills.push((id, p));
    Ok(())
}

/// The search's proof of `goal` with the laws of each `==` that it or a fact
/// in scope is about (`logic.hole.laws`). Asked only where the facts alone
/// give no proof, so that a goal they prove costs nothing more.
fn by_laws(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::LogicalTy,
) -> Option<Tm> {
    if let Some(proof) = super::laws::validity(k, st, l, prop_of(goal)?)
        && has_type(k, st, l, proof, goal)
    {
        return Some(proof);
    }
    let mut laws = vec![];
    for (x, a) in l {
        laws.extend(super::laws::entries(k, st, x, a));
    }
    laws.extend(super::laws::concrete_entries(k, st, l, prop_of(goal)?));
    if laws.is_empty() {
        return None;
    }
    let named = laws.iter().map(|(x, p, _)| (x.clone(), prop(*p)));
    let l: Vec<_> = l.iter().cloned().chain(named).collect();
    let proof = check(k, st, &l, goal, &mut None)?;
    super::term::lets(st, proof, &laws)
}

/// The newest fact in `l` whose type converts to `a`.
fn fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<Tm> {
    let Some(goal) = prop_of(a) else {
        let (x, _) = l
            .iter()
            .rev()
            .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(st, l, b, a))?;
        return Some(mk::var(st, x));
    };
    let known = facts(k, st, l);
    fact_from(k, st, l, goal, &known)
}

fn fact_from(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    // The facts in scope, newest first, then the parts of conjunctions,
    // compared with the goal in one pass of the kernel.
    let (mut proofs, mut props): (Vec<Tm>, Vec<Tm>) = l
        .iter()
        .rev()
        .filter_map(|(x, ty)| Some((mk::var(st, x), prop_of(ty)?)))
        .unzip();
    for (p, ty) in known {
        if !matches!(st.tm_view(*p), View::Var { .. }) {
            proofs.push(*p);
            props.push(*ty);
        }
    }
    let i = first_same(k, st, l, goal, &props)?;
    Some(proofs[i])
}

/// Split facts in search order, each a proof and its proposition. Borrow
/// them only for the telescope that produced them. Entering a branch or
/// removing a premise starts a new search with its own facts.
pub(super) type Facts = [(Tm, Tm)];

/// The proof of `t` that a fact in scope is, a part of one, the arm of a
/// `match` fact that the others decide, or what an implication concludes.
pub(super) fn known_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    known: &Facts,
) -> Option<Tm> {
    fact_from(k, st, l, t, known)
        .or_else(|| direct_match(k, st, l, t, known))
        .or_else(|| modus_ponens(k, st, l, t, known))
}

/// A branch records IsBool. A function postcondition such as `gives(@c)`
/// can instead supply its kernel equation. Both carry the same evidence.
pub(super) fn decided(st: &Store, t: Tm) -> Option<(Tm, bool)> {
    if let View::IsBool { t, value } = st.tm_view(t) {
        return Some((t, value));
    }
    let [ty, term, value] = eq_parts(st, t)?;
    if !is_const(st, ty, "Bool") {
        return None;
    }
    Some((term, bool_value(st, value)?))
}

/// The model of the snapshot `v` of type `ty`, where `ty` tells which
/// function that is: at an integer, a `char`, a type parameter, and a struct
/// with its own model and no type parameter. The type of another struct or
/// of an enum does not name its model type.
fn model_at(k: &c::kernel::Kernel<'_>, st: &mut Store, ty: Tm, v: Tm) -> Option<Tm> {
    match st.tm_view(ty) {
        View::Var { x } => {
            let f = c::kernel::model_fn_name(st.name(x));
            let f = mk::var(st, &f);
            return Some(mk::app(st, f, v));
        }
        View::ShapeTy { s } => {
            let ShapeView::Named { name, .. } = st.shape_view(s) else {
                return None;
            };
            let f = k.own_model(st.name(name))?.to_string();
            let f = konst(st, &f);
            return Some(mk::app(st, f, v));
        }
        _ => {}
    }
    let ("PSigma", levels, parts) = spine(st, ty)? else {
        return None;
    };
    let (&[1, 0], &[value, fits]) = (levels.as_slice(), parts.as_slice()) else {
        return None;
    };
    matches!(head_const(st, value), Some("Nat" | "Int"))
        .then(|| tm!(st, ["PSigma.fst" @[1, 0] value fits v]))
}

/// Whether `t` is the model of `v`, a snapshot of type `ty`, as
/// `Tys::model_of` writes it. A type with its own model has no other
/// record of its model function here: the snapshot's type names none.
fn is_model(k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm, v: Tm, ty: Tm) -> bool {
    // `args`, after a constructor's type arguments, are the models of the
    // fields `of`, where field `i` of the value is `at(i)`
    fn fields(
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        args: &[Tm],
        of: &[(Sym, c::Shape)],
        at: &dyn Fn(&mut Store, usize) -> Tm,
    ) -> bool {
        args.len().checked_sub(of.len()).is_some_and(|params| {
            of.iter().enumerate().all(|(i, &(_, s))| {
                let (v, ty) = (at(st, i), field_type(st, s));
                is_model(k, st, args[params + i], v, ty)
            })
        })
    }
    if t == v {
        return true;
    }
    match st.tm_view(t) {
        View::Model { t, .. } => return t == v,
        View::App { f, args } => {
            if let View::Var { x } = st.tm_view(f)
                && st.args_items(args)[..] == [v]
                && c::kernel::is_model_fn_name(st.name(x))
            {
                return true;
            }
        }
        // an enum's, where an argument of its type has its own model
        View::Cases { t, arms, s, .. } if t == v => {
            let Some(variants) = k.types().variants_of(st, s) else {
                return false;
            };
            let arms = st.tms_items(arms);
            return variants.len() == arms.len()
                && variants.iter().zip(arms).all(|(&(_, payload), arm)| {
                    let ShapeView::Record { fields: of, .. } = st.shape_view(payload) else {
                        return false;
                    };
                    let of = st.parts_items(of);
                    let Some(body) = under_lams(st, arm, of.len()) else {
                        return false;
                    };
                    let Some((_, _, args)) = spine(st, body) else {
                        return false;
                    };
                    let field = |st: &mut Store, i| mk::bound(st, (of.len() - i - 1) as u32);
                    fields(k, st, &args, &of, &field)
                });
        }
        _ => {}
    }
    let Some((name, _, args)) = spine(st, t) else {
        return false;
    };
    match name {
        "PSigma.fst" => args.len() == 3 && args[2] == v,
        "List.rec" => {
            let &[elem, _, _, step, xs] = args.as_slice() else {
                return false;
            };
            let Some((to, f)) = mapped(st, step) else {
                return false;
            };
            let View::Lam { body, .. } = st.tm_view(f) else {
                return false;
            };
            let (from, to) = (k.elems(st, elem), k.elems(st, to));
            t == c::kernel::list_map(st, from, to, f, xs) && is_model(k, st, xs, v, ty) && {
                let element = mk::bound(st, 0);
                is_model(k, st, body, element, elem)
            }
        }
        name if args.last() == Some(&v) => k.is_own_model(name),
        _ => {
            let View::ShapeTy { s } = st.tm_view(ty) else {
                return false;
            };
            let Some(of) = k.types().fields_of(st, s) else {
                return false;
            };
            let field = |st: &mut Store, i: usize| st.tm(View::Field { t: v, f: of[i].0 });
            fields(k, st, &args, &of, &field)
        }
    }
}

/// The body of `t` under its first `n` lambdas.
fn under_lams(st: &Store, mut t: Tm, n: usize) -> Option<Tm> {
    for _ in 0..n {
        let View::Lam { body, .. } = st.tm_view(t) else {
            return None;
        };
        t = body;
    }
    Some(t)
}

/// `M` and `f` of `step`, the step of `c::kernel::list_map`.
fn mapped(st: &mut Store, step: Tm) -> Option<(Tm, Tm)> {
    let [to, value, _] = args_of(st, under_lams(st, step, 3)?, "List.Cons")?;
    Some((to, split_last(st, value)?.0))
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
    goal: Tm,
    known: &Facts,
    new: &[Tm],
) -> Vec<(Tm, Tm)> {
    let equations: Vec<Along> = known
        .iter()
        .filter_map(|&(h, t)| Along::of(st, h, t))
        .filter(|e| snapshot_type(st, e.ty) && new.iter().any(|&x| occurs(st, x, e.h)))
        .collect();
    if equations.is_empty() {
        return vec![];
    }
    // every term the goal and the facts mention, each once
    let (mut parts, mut seen) = (vec![], FxMap::<Tm, ()>::default());
    for p in std::iter::once(goal).chain(known.iter().map(|&(_, t)| t)) {
        any(st, p, &mut |t| {
            let first = seen.insert(t, ()).is_none();
            if first {
                parts.push(t);
            }
            false
        });
    }
    let mut out: Vec<(Tm, Tm)> = vec![];
    for e in equations {
        let Along { ty, t: x, v: y, .. } = e;
        let mut images = vec![];
        let value = mk::bound(st, 0);
        images.extend(model_at(k, st, ty, value));
        if images.is_empty()
            && matches!(st.tm_view(ty), View::ShapeTy { .. })
            && let Some((_, [r, ..])) = eq_at(st, goal)
            && r != ty
        {
            images.push(st.tm(View::Model { t: value, r }));
        }
        for &t in &parts {
            for v in [x, y] {
                if t != v
                    && is_model(k, st, t, v, ty)
                    && let Some(image) = abstract_term(st, t, v, 0)
                    && !images.contains(&image)
                {
                    images.push(image);
                }
            }
        }
        for image in images {
            out.extend(image_equation(k, st, l, e, image));
        }
    }
    out
}

/// `f x = f y` from `h : x = y` at the type `ty`, with its proof, where
/// `image` is `f` of the bound variable.
fn image_equation(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    e: Along,
    image: Tm,
) -> Option<(Tm, Tm)> {
    let from = instantiate(st, image, e.t);
    let (of, level @ 1..) = k.type_of(st, l, &from)? else {
        return None;
    };
    let at = At { ty: of, level };
    let to = instantiate(st, image, e.v);
    let q = at.eq(st, from, to);
    let refl = at.refl(st, from);
    let moved = mk::bound(st, 1);
    let moved = instantiate(st, image, moved);
    let body = at.eq(st, from, moved);
    let proof = e.forward(st, body, refl);
    has_type(k, st, l, proof, &prop(q)).then_some((proof, q))
}

/// What the equations of `known` between built values say of the integers in
/// them, over their models: `n = m` from `C(n) = C(m)`, for a struct, a
/// variant of an enum or a constructor.
pub(super) fn integers_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(Tm, Tm)> {
    let mut out = vec![];
    let mut equations = fields_of_equations(k, st, l, known);
    for &(h, q) in known {
        if let Some((level, [of, x, y])) = eq_at(st, q) {
            let equation = Along {
                level,
                ty: of,
                t: x,
                v: y,
                h,
            };
            for Along { ty, t, v, h, .. } in payload_equations(k, st, equation) {
                let ty = match st.tm_view(ty) {
                    View::ShapeTy { s } => field_type(st, s),
                    _ => ty,
                };
                equations.push((h, tm!(st, ["Eq" @[1] ty t v])));
            }
        }
    }
    for (h, q) in equations {
        let Some([ty, x, y]) = eq_parts(st, q) else {
            continue;
        };
        if head_const(st, ty) != Some("PSigma") {
            out.push((h, q));
            continue;
        }
        let value = mk::bound(st, 0);
        if let Some(image) = model_at(k, st, ty, value) {
            out.extend(image_equation(k, st, l, Along::new(ty, x, y, h), image));
        }
    }
    out
}

/// A type of snapshots that are not their own models.
fn snapshot_type(st: &Store, ty: Tm) -> bool {
    match st.tm_view(ty) {
        View::Var { .. } | View::ShapeTy { .. } => true,
        _ => head_const(st, ty) == Some("PSigma"),
    }
}

/// The facts in scope with the parts of each conjunction, as proofs and
/// their propositions: `h`, and for `h : And p q` also `And.left` and
/// `And.right` of it, at every depth (`logic.hole.fact`): `a && b && ..`
/// nests one level per conjunct.
pub(super) fn split_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    p: Tm,
    t: Tm,
    out: &mut Vec<(Tm, Tm)>,
) {
    // A fact under a `let` is its body at the value.
    let t = match st.tm_view(t) {
        View::LetE { value, body, .. } => instantiate(st, body, value),
        _ => t,
    };
    // So is a predicate given to a call, at its arguments.
    let t = beta_head(st, t);
    if let Some([a, b]) = args_of(st, t, "And") {
        let (left, right) = (tm!(st, ["And.left" a b p]), tm!(st, ["And.right" a b p]));
        split_fact(k, st, left, a, out);
        split_fact(k, st, right, b, out);
        // The right side of `&&` is stated under the left one where it needs
        // it, as `i < n && a[i] === x` does. The left side holds here.
        if let View::Pi { domain, body } = st.tm_view(b)
            && domain == a
        {
            let (holds, stated) = (mk::app(st, right, left), instantiate(st, body, left));
            split_fact(k, st, holds, stated, out);
        }
    }
    // `true === b` is also `b === true`, which is how each step reads a `bool`.
    if let Some([ty, value, b]) = eq_parts(st, t)
        && is_const(st, ty, "Bool")
        && bool_value(st, value).is_some()
        && bool_value(st, b).is_none()
    {
        let e = Along::new(ty, value, b, p).back(st);
        let turned = tm!(st, ["Eq" @[1] ty b value]);
        split_fact(k, st, e.h, turned, out);
    }
    // `b` known `true` (or `false`) is also the equation `b === true`,
    // which it is in the kernel: so the halves of a `<==>` about `b`
    // apply to it.
    if let View::IsBool { t: b, value } = st.tm_view(t) {
        out.push((p, bool_eq(st, b, value)));
    }
    // a connective of `bool`s, as the proposition it decides
    if let Some((d, value)) = decided(st, t) {
        for (proof, u) in decisions::facts(k, st, d, value, p) {
            split_fact(k, st, proof, u, out);
        }
    }
    // Reflect both forms of a decision through the same checked lemma.
    if let Some((d, value)) = decided(st, t)
        && let Some((decider, prop)) = deciders::read(k, st, d)
    {
        if value {
            out.push((decider.sound(st, p), prop));
        } else {
            let ne = decider.refute(st, p);
            if let Some([x, y]) = args_of(st, d, "Nat.beq")
                && is_nat(st, y, "0")
            {
                let positive = tm!(st, ["Nat.pos_of_ne_zero'" x ne]);
                let one = mk::nat(st, 1);
                out.push((positive, tm!(st, ["Nat.le" one x])));
            }
            let not = tm!(st, [pi prop ["False"]]);
            split_fact(k, st, ne, not, out);
        }
    }
    // `!(b < a)`, the fact `!a` of `a || b`, is also `a <= b`.
    if let Some(d) = negation(st, t)
        && let Some([lhs, a]) = args_of(st, d, "Nat.le")
        && let Some([b]) = args_of(st, lhs, "Nat.succ")
    {
        out.push((tm!(st, ["Nat.le_of_not_lt" a b p]), tm!(st, ["Nat.le" a b])));
    }
    out.push((p, t));
}

/// The facts that every entry in scope states, newest first
/// ([`facts_of_entry`]), and what the laws of `==` add to them.
pub(super) fn facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(Tm, Tm)> {
    facts_after(k, st, l, 0)
}

/// [`facts`] of the scope `l`, but for those that its first `from` entries
/// state.
fn facts_after(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    from: usize,
) -> Vec<(Tm, Tm)> {
    reading(k, st, l, |read, st| read.facts(st, from))
}

/// [`split_fact`] of what the entry `h` of a scope states, read through the
/// definitions `defs` of the scope.
pub(super) fn facts_of_entry(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    h: &str,
    b: &c::LogicalTy,
    defs: &[(String, Tm)],
) -> Vec<(Tm, Tm)> {
    let mut out = vec![];
    let x = mk::var(st, h);
    if let Some(t) = prop_of(b) {
        let t = t.subst(st, defs);
        split_fact(k, st, x, t, &mut out);
    } else if let Some(shape) = b.shape()
        && let ShapeView::Scalar { r#type } = st.shape_view(shape)
        && r#type == k.char_ty(st)
        && let Some([nat, range]) = args_of(st, r#type, "PSigma")
    {
        // Scalar validity travels with the snapshot even across a call.
        let proof = tm!(st, ["PSigma.snd" @[1, 0] nat range x]);
        let model = tm!(st, ["PSigma.fst" @[1, 0] nat range x]);
        let valid = tm!(st, [range model]);
        let valid = beta_head(st, valid);
        split_fact(k, st, proof, valid, &mut out);
    }
    out
}

/// `facts` and what `laws` of `==` add to each (`logic.hole.laws`).
pub(super) fn with_laws(
    st: &mut Store,
    laws: &super::laws::Laws,
    mut facts: Vec<(Tm, Tm)>,
) -> Vec<(Tm, Tm)> {
    if !laws.is_empty() {
        for i in 0..facts.len() {
            laws.facts_of(st, facts[i], &mut facts);
        }
    }
    facts
}

/// The defined variables of `l` (`core.ctx`) that search reads through, each
/// with its value, itself read through: another name of a value
/// (`let before = model!(input);`), a `bool`'s (a comparison's decider,
/// `!` of one) and a record's (an overflowing operation's pair). Any other
/// integer's value is not: each value mentions its operands, and reading
/// those in turn would restate every operand at each use; the linear
/// procedure reads an integer's model one definition at a time instead.
fn definitions(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(String, Tm)> {
    let mut out: Vec<(String, Tm)> = vec![];
    for (x, a) in l {
        if let Some(value) = defined_value(k, st, a, &out) {
            out.push((x.clone(), value));
        }
    }
    out
}

/// The value of an entry `a` that is one of the [`definitions`], read through
/// those before it.
pub(super) fn defined_value(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    a: &c::LogicalTy,
    before: &[(String, Tm)],
) -> Option<Tm> {
    let c::LogicalTy::Defined { r#type, value } = a else {
        return None;
    };
    let read = named_value(st, *value)
        || r#type.shape().is_some_and(|s| match st.shape_view(s) {
            ShapeView::Scalar { r#type } => is_const(st, r#type, "Bool"),
            _ => field_names(k.snaps(), st, s).is_some(),
        });
    read.then(|| value.subst(st, before))
}

/// The arguments of `t` where it is `Bool.rec.{1}` applied to five terms:
/// a logical `if`, `Bool.rec M F T d e`.
fn bool_rec(st: &Store, t: Tm) -> Option<[Tm; 5]> {
    match spine(st, t) {
        Some(("Bool.rec", levels, args)) if levels == [1] => args[..].try_into().ok(),
        _ => None,
    }
}

/// `False` from a decided fact `t = b` on `Bool` whose opposite `t = !b`
/// the search proves without it, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`: an `if`'s else under a condition the arm's facts
/// decide the other way.
fn contradiction(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    if !is_const(st, goal, "False") {
        return None;
    }
    decided_both_ways(k, st, l, false, known)
}

/// The lemma that `t = v` and `t = !v` are absurd, for a fact `t = v`.
fn both_values(value: bool) -> &'static str {
    if value {
        "Bool.eq_false.ne"
    } else {
        "Bool.eq_true.ne"
    }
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
) -> Option<Tm> {
    // The facts that decide a `bool`, as `t = v`. What a connective decides
    // is a fact of its own ([`split_fact`]), which the facts contradict as
    // any other proposition.
    let bools: Vec<(Tm, Tm, bool)> = known
        .iter()
        .filter_map(|&(h, b)| {
            let (t, value) = decided(st, b)?;
            (!decisions::is_connective(k, st, t)).then_some((h, t, value))
        })
        .collect();
    for &(h, t, value) in &bools {
        let other = bool_eq(st, t, !value);
        // A fact in scope as written, or by rewriting alone, so the search
        // does not chain through facts; else one deciding the opposite of
        // a term the kernel converts to `t` (a definition read through,
        // a component of a pair written out).
        let mut p = known.iter().find(|(_, u)| *u == other).map(|(q, _)| *q);
        if p.is_none() {
            let (proofs, cands): (Vec<Tm>, Vec<Tm>) = bools
                .iter()
                .filter(|&&(_, u, v)| v != value && u != t)
                .map(|&(q, u, v)| (q, bool_eq(st, u, v)))
                .unzip();
            if !cands.is_empty() {
                p = first_same(k, st, l, other, &cands).map(|i| proofs[i]);
            }
        }
        if p.is_none() {
            let v = bool_const(st, !value);
            if same(k, st, l, t, v) {
                p = Some(tm!(st, ["Eq.refl" @[1] ["Bool"] t]));
            }
        }
        if p.is_none() && !direct {
            p = rewrite_within(k, st, l, other, REWRITE_DEPTH, known, Leaf::Known);
        }
        if let Some(p) = p {
            let ne = konst(st, both_values(value));
            return Some(tm!(st, [ne t p h]));
        }
    }
    None
}

/// Reflexivity: an equation whose sides are the same up to conversion.
pub(super) fn reflexivity(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let ("Eq", levels, args) = spine(st, goal)? else {
        return None;
    };
    let [ty, x, _] = args[..] else {
        return None;
    };
    refl_at(k, st, l, goal, &levels, ty, x)
}

/// `Eq.refl ty x`, where `goal` converts to `x = x`.
fn refl_at(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    levels: &[u32],
    ty: Tm,
    x: Tm,
) -> Option<Tm> {
    let eq = mk::c(st, "Eq", levels);
    let eq = tm!(st, [eq ty x x]);
    k.conv(st, l, &prop(goal), &prop(eq)).then(|| {
        let refl = mk::c(st, "Eq.refl", levels);
        tm!(st, [refl ty x])
    })
}

/// Two values of a type with one value are equal (`perm.fungible`): the
/// snapshot of a struct whose fields are all `()`, or such structs. The
/// proof is reflexivity at the type's one value, which the kernel converts
/// to each side by record and unit eta; it never converts two variables of
/// the type to each other directly, as Lean's kernel does not.
pub(super) fn singleton(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let ("Eq", levels, args) = spine(st, goal)? else {
        return None;
    };
    let [ty, _, _] = args[..] else {
        return None;
    };
    let View::ShapeTy { s } = st.tm_view(ty) else {
        return None;
    };
    let value = only_value(k, st, s)?;
    refl_at(k, st, l, goal, &levels, ty, value)
}

/// The one value of a shape whose every field is `()` or such a record.
fn only_value(k: &c::kernel::Kernel<'_>, st: &mut Store, s: c::Shape) -> Option<Tm> {
    match st.shape_view(s) {
        ShapeView::Scalar { r#type } => match spine(st, r#type)? {
            ("PUnit", levels, args) if args.is_empty() => Some(mk::c(st, "PUnit.unit", &levels)),
            _ => None,
        },
        // a type that contains itself has no value of this form, and asking
        // its fields would not end
        ShapeView::Named { name, .. }
            if k.types().snap(st.name(name)).is_none_or(|d| d.recursive) =>
        {
            None
        }
        ShapeView::Record { .. } | ShapeView::Named { .. } => {
            let values = (k.types().fields_of(st, s)?.into_iter())
                .map(|(_, f)| only_value(k, st, f))
                .collect::<Option<Vec<_>>>()?;
            Some(mk::record(st, s, &values))
        }
        // a proof is not a value of data: no one value stands for it
        ShapeView::Proof { .. } => None,
    }
}

/// The equation of an opening, `f(xs) = unfold!(f(xs))` for a fn with a
/// measure: its theorem `f.unfold` at the call's arguments
/// (`logic.fn.total`). The right side names the fn's functional.
fn opening(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let [_, call, opened] = args_of(st, goal, "Eq")?;
    let (f, _, xs) = spine(st, call)?;
    if head_const(st, opened)? != super::fuel::body_name(f) {
        return None;
    }
    let theorem = super::fuel::unfold_name(f);
    let theorem = konst(st, &theorem);
    let proof = mk::apps(st, theorem, xs);
    has_type(k, st, l, proof, &prop(goal)).then_some(proof)
}

/// Expose one layer of a transparent predicate. Leave ordinary source
/// definitions opaque even if their spelling matches a generated method.
pub(super) fn unfold_predicate(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    term: Tm,
) -> Option<Tm> {
    // Keep the prelude in the vocabulary used by the dedicated solvers.
    // For instance, expanding Int.le into its recursor loses arithmetic
    // facts when proving range invariants.
    static PRELUDE: std::sync::LazyLock<std::collections::HashSet<&str>> =
        std::sync::LazyLock::new(|| c::prelude().definitions.names().collect());
    // Under a binder of the goal the term may name the binder's variable
    // by its index, which the kernel would read as a local of `l`.
    if has_loose(st, term) {
        return None;
    }
    let (name, _, args) = spine(st, term)?;
    let name = name.to_owned();
    if !k.transparent_predicate(st, &name, args.len()) || PRELUDE.contains(&name[..]) {
        return None;
    }
    k.unfold_head(st, l, &term, &name)
}

fn predicate_body(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    term: Tm,
) -> Option<Tm> {
    let body = unfold_predicate(k, st, l, term)?;
    // An explicit opening exports a transparent projection from an
    // opaque package. Replacing the user's predicate by a stuck projection
    // loses rewrite matches. Only expose heads these rules can consume.
    matches!(head_const(st, body), Some("And" | "Eq")).then_some(body)
}

const ORDERING_REC: &str = "std::cmp::Ordering.model.rec";

/// A comparison's own statement, `t = true <==> p` or an ordering's `match`
/// on it, `p` a predicate that is a conjunction of its components': read
/// with that one predicate opened and no other.
fn stored_comparison(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<Tm> {
    let (name, levels, args) = spine(st, prop_of(a)?)?;
    let ordering = match (name, args.len()) {
        ("And", 2) => false,
        (ORDERING_REC, 5) => true,
        _ => return None,
    };
    // the conjunction the predicate `p` is, stated under other binders
    let open = |st: &mut Store, p: Tm| {
        let both = unfold_predicate(k, st, l, p)?;
        args_of::<2>(st, both, "And")?;
        (!has_loose(st, both) && !has_holes(st, both)).then_some(both)
    };
    let proof = if ordering {
        let [m, less, p, greater, d] = args[..] else {
            return None;
        };
        let both = open(st, p)?;
        if less != greater || negation(st, less) != Some(p) {
            return None;
        }
        let rec = mk::c(st, ORDERING_REC, &levels);
        let no = tm!(st, [pi both ["False"]]);
        let goal = tm!(st, [rec m no both no d]);
        ordering_prefix(k, st, l, goal)?
    } else {
        let ((test, p), (q, back)) = (pi(st, args[0])?, pi(st, args[1])?);
        if p != q || test != back {
            return None;
        }
        let both = open(st, p)?;
        let goal = tm!(st, ["And" [pi test both] [pi both test]]);
        comparison_iff(k, st, l, goal)?
    };
    has_type(k, st, l, proof, a).then_some(proof)
}

/// `t` with each comparison of components in it, a predicate applied,
/// opened one layer ([`predicate_body`]).
fn component_comparisons(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    memo: &mut FxMap<Tm, Tm>,
) -> Tm {
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let r = match st.tm_view(t) {
        View::App { f, args } => match predicate_body(k, st, l, t) {
            Some(body) => body,
            None => {
                let f = component_comparisons(k, st, l, f, memo);
                let args = st.args_items(args).into_iter();
                let args: TmIds = args
                    .map(|a| component_comparisons(k, st, l, a, memo))
                    .collect();
                mk::apps(st, f, args)
            }
        },
        View::Const { .. } => predicate_body(k, st, l, t).unwrap_or(t),
        View::Pi { domain, body } => {
            let domain = component_comparisons(k, st, l, domain, memo);
            let body = component_comparisons(k, st, l, body, memo);
            mk::pi(st, domain, body)
        }
        _ => t,
    };
    memo.insert(t, r);
    r
}

fn join_comparisons(st: &mut Store, t: Tm, parts: &mut impl Iterator<Item = Tm>) -> Option<Tm> {
    let Some([p, q]) = args_of(st, t, "And") else {
        return parts.next();
    };
    let hp = join_comparisons(st, p, parts)?;
    let hq = join_comparisons(st, q, parts)?;
    Some(tm!(st, ["And.intro" p q hp hq]))
}

/// Project just the requested conjunct of the innermost assumption,
/// in the same leaf order as `join_comparisons`. Report whether it is
/// the last one.
fn comparison_field(st: &mut Store, t: Tm, mut index: usize) -> Option<(Tm, bool)> {
    /// The steps to the leaf `index` of `t`, the innermost first.
    fn path(st: &Store, t: Tm, index: &mut usize, steps: &mut Vec<(bool, Tm, Tm)>) -> bool {
        let Some([a, b]) = args_of(st, t, "And") else {
            let found = *index == 0;
            *index = index.saturating_sub(1);
            return found;
        };
        for (right, side) in [(false, a), (true, b)] {
            if path(st, side, index, steps) {
                steps.push((right, a, b));
                return true;
            }
        }
        false
    }
    let mut steps = Vec::new();
    if !path(st, t, &mut index, &mut steps) {
        return None;
    }
    let mut proof = mk::bound(st, 0);
    let mut last = true;
    for (right, a, b) in steps.into_iter().rev() {
        last &= right;
        let side = konst(st, if right { "And.right" } else { "And.left" });
        proof = tm!(st, [side a b proof]);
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
    goal: Tm,
) -> Option<Tm> {
    let ordering = |st: &Store, t: Tm| -> Option<[Tm; 5]> {
        match spine(st, t) {
            Some((ORDERING_REC, levels, args)) if levels == [1] => args[..].try_into().ok(),
            _ => None,
        }
    };
    let [_, _, both, _, d] = ordering(st, goal)?;
    if head_const(st, both) != Some("And") {
        return None;
    }
    let known = facts(k, st, l);
    let mut prefix = vec![];
    for &(h, f) in known.iter().rev() {
        let Some([_, less, equal, greater, at]) = ordering(st, f) else {
            continue;
        };
        if at != d {
            if let Some((proof, _)) = case_value_of(st, &known, h, f) {
                prefix.push(proof);
            }
            continue;
        }
        let (field, last) = comparison_field(st, both, prefix.len())?;
        // A non-equal ordering returns immediately. Transport the
        // refutation of that field along the branch's constructor fact.
        if !last {
            let View::Model { t, .. } = st.tm_view(d) else {
                return None;
            };
            let (deny, _) = case_value_of(st, &known, h, f)?;
            let no = tm!(st, [fun both [deny field]]);
            for &(proof, fact) in &known {
                if let Some([ty, x, v]) = eq_parts(st, fact)
                    && x == t
                    && constructor_headed(st, v)
                {
                    let body = abstract_term(st, goal, x, 1)?;
                    return Some(Along::new(ty, x, v, proof).transport(st, body, no));
                }
            }
            return None;
        }
        let (from, to) = (abstract_term(st, f, d, 0)?, abstract_term(st, goal, d, 1)?);
        let motive = tm!(st, [fun ["std::cmp::Ordering.model"] [pi from to]]);
        let [no_less, no_greater] =
            [less, greater].map(|arm| tm!(st, [fun arm [fun both [{1} field]]]));
        prefix.push(mk::bound(st, 0));
        let yes = join_comparisons(st, both, &mut prefix.into_iter())?;
        let yes = tm!(st, [fun equal yes]);
        // The contract returns a proposition (level 1). Here the
        // motive returns an implication between proofs (level 0).
        let rec = mk::c(st, ORDERING_REC, &[0]);
        return Some(tm!(st, [rec motive no_less yes no_greater d h]));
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
    goal: Tm,
) -> Option<Tm> {
    /// `t` of `t = true` on `Bool`.
    fn tested(st: &Store, p: Tm) -> Option<Tm> {
        let [ty, t, v] = eq_parts(st, p)?;
        (is_const(st, ty, "Bool") && is_const(st, v, "Bool.true")).then_some(t)
    }
    let [there, back] = args_of(st, goal, "And")?;
    let ((test, both), (domain, body)) = (pi(st, there)?, pi(st, back)?);
    if domain != both || test != body || head_const(st, both) != Some("And") {
        return None;
    }
    let result = tested(st, test)?;
    let known = facts(k, st, l);
    let mut yes = vec![];
    let mut reverse = None;
    let mut forward = None;
    // Facts are newest first. Components are compared in field order.
    let mut components = vec![];
    for &(h, f) in known.iter().rev() {
        if let Some((premise, holds)) = pi(st, f)
            && let Some(b) = tested(st, premise)
        {
            let back = mk::pi(st, holds, premise);
            if let Some(&(inv, _)) = known.iter().find(|(_, t)| *t == back) {
                components.push((h, inv, b, premise));
            }
        }
    }
    for (index, (h, inv, b, premise)) in components.into_iter().enumerate() {
        if b == result {
            yes.push(tm!(st, [h {0}]));
            let field = comparison_field(st, both, index)?.0;
            reverse = Some(mk::app(st, inv, field));
            break;
        }
        if let Some(&(value, _)) = known.iter().find(|(_, t)| *t == premise) {
            yes.push(mk::app(st, h, value));
            continue;
        }
        let no = bool_eq(st, b, false);
        let &(value, _) = known.iter().find(|(_, t)| *t == no)?;
        let refl = decided_as(st, false);
        let field = comparison_field(st, both, index)?.0;
        forward = Some(tm!(st,
            ["False.elim" @[0] both ["Bool.eq_false.ne" ["Bool.false"] refl {0}]]));
        reverse = Some(tm!(st,
            ["False.elim" @[0] test ["Bool.eq_false.ne" b value [inv field]]]));
        break;
    }
    let a = match forward {
        Some(a) => a,
        None => join_comparisons(st, both, &mut yes.into_iter())?,
    };
    let b = reverse?;
    Some(tm!(st, ["And.intro" there back [fun test a] [fun both b]]))
}

/// A proof of `a` for a hole: [`derive`] from the facts in scope and the
/// facts one forward step adds. The forward step is taken where the facts
/// grow (here, under an [`intro`], in a case of a fact), never in
/// another subgoal, so that a failing search does not repeat every step
/// at each level.
pub(super) fn solve(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<Tm> {
    solve_reporting(k, st, l, a, false, &mut None)
}

/// `new`: whether the scope is ([`solve_new`]).
fn solve_reporting(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    new: bool,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    let Some(stated) = prop_of(a) else {
        return derive_reporting(k, st, l, a, failure);
    };
    // A join often asks for precisely the guarantee just established
    // by its predecessor. Compare the interned propositions before
    // unfolding models.
    if let Some(p) = by_a_fact(k, st, l, stated) {
        return Some(p);
    }
    if !k.may_ask() {
        return None;
    }
    // An `==` goal by one law step (`logic.hole.laws`), before the goal is
    // read component by component.
    let laws = super::readings::reading(k, st, l, |read, st| read.laws(st));
    if laws.concerns(st, stated) {
        // the known facts only: the full search comes after
        let known = facts(k, st, l);
        let mut equal =
            |_: &mut Store, eq: Tm| known.iter().find(|(_, t)| *t == eq).map(|(p, _)| *p);
        if let Some(p) = laws.goal(st, stated, &known, &mut equal) {
            return Some(p);
        }
    }
    // A field of a record value written out is that value (iota, no
    // unfolding): a tuple result's parts read where the result is known.
    // A goal is read through the definitions of the variables it names.
    let defs = definitions(k, st, l);
    let goal = stated.subst(st, &defs);
    let goal = component_comparisons(k, st, l, goal, &mut FxMap::default());
    let goal = written_fields(k.snaps(), st, goal, &mut FxMap::default());
    let changed = goal != stated;
    let a = &prop(goal);
    if new && has_parts(st, goal) {
        return by_parts(k, st, l, goal);
    }
    // The library's `pow(2, n)` is the prelude's `pow2(n)`, which Core's
    // shifts state and `linear` computes at numerals: the goal and the
    // facts are read at `pow2`, moved along the theorem elaboration
    // proves from `pow`'s equations (`from_typed::pow2_lemma`).
    let eqs = super::powers::equations(k, st, l, goal);
    if !eqs.is_empty()
        && let Some(p) = along(k, st, l, goal, &eqs, "$pow2")
    {
        return Some(p);
    }
    // a bounded integer equals a numeral exactly when its value does
    // (`types.logical.snapshot.int`)
    if let Some(p) = bounded_numerals(k, st, l, goal) {
        return p;
    }
    // A rewritten goal can have a different failure. Only report the
    // arithmetic attempt on the original goal, never a recursive one.
    let mut ignored = None;
    let failure = if changed { &mut ignored } else { failure };
    let side = |st: &mut Store, sides| {
        let found = new.then(|| side_left(k, st, l, goal, sides));
        found.flatten()
    };
    side(st, Sides::Only)
        .or_else(|| derive_reporting(k, st, l, a, failure))
        // before the steps that search a larger scope again
        .or_else(|| side(st, Sides::Near))
        .or_else(|| forward_step(k, st, l, a))
}

/// [`solve_reporting`] for the goal of a hole.
fn solve_whole(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    if HOLE.with_borrow(Option::is_some) {
        solve_new(k, st, &[], l, a, failure)
    } else {
        at_hole(k, l, || solve_new(k, st, &[], l, a, failure))
    }
}

/// The goal `a` in a scope that is new: a hole's, or one that a step made of
/// `outer` by adding facts. [`solve_reporting`], then once more with what
/// the snapshot equations not in `outer` say of the models, and last by the
/// side that is left of a fact with two ([`side_left`]). Those two depend on
/// the scope and not on the goal, so a goal met on the way in the same scope
/// uses [`solve`] or [`derive`], which leave them to this search.
fn solve_new(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    outer: &[(String, c::LogicalTy)],
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    let found = solve_reporting(k, st, l, a, true, failure);
    if found.is_some() || prop_of(a).is_some_and(|t| has_parts(st, t)) {
        return found;
    }
    models_step(k, st, outer, l, a).or_else(|| side_left(k, st, l, prop_of(a)?, Sides::Far))
}

/// Whether [`by_parts`] proves `goal`: `p && q`, `p ==> q` or `forall |x| p`,
/// but no negation, which has steps of its own.
fn has_parts(st: &mut Store, goal: Tm) -> bool {
    args_of::<2>(st, goal, "And").is_some()
        || pi(st, goal).is_some() && negation(st, goal).is_none()
}

/// `goal`, which [`has_parts`], from its parts. It has a proof exactly where
/// they do, so no other step is tried on it.
fn by_parts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    if let Some([p, q]) = args_of(st, goal, "And") {
        let known = facts(k, st, l);
        // a fact may conclude both at once
        let whole = by_a_fact(k, st, l, goal)
            .or_else(|| fact_from(k, st, l, goal, &known))
            .or_else(|| modus_ponens(k, st, l, goal, &known));
        if whole.is_some() {
            return whole;
        }
        let mut part = |t: Tm| solve_new(k, st, l, l, &prop(t), &mut None);
        let (hp, hq) = (part(p)?, part(q)?);
        return Some(tm!(st, ["And.intro" p q hp hq]));
    }
    // Its premises become facts, and the steps for a goal rewrite no fact.
    // So it is first read at the values the enclosing arms matched.
    let eqs = case_values(k, st, l);
    let whole = goal;
    let (goal, back) = moved_goal(st, goal, &eqs);
    if !back.is_empty()
        && let Some(p) = stated(k, st, l, whole)
    {
        return Some(p);
    }
    let at_values = |st: &mut Store| {
        let eqs = Eqs {
            all: &eqs,
            read: (0, 0),
        };
        let read = read_along(k, st, l, goal, eqs, CASE_VALUE, moved_to_arm)?;
        let p = stated_or_opened(k, st, &read.scope, read.goal)?;
        read.prove(st, p)
    };
    let known = facts(k, st, l);
    // A premise that computes to `False` at those values proves the rest.
    if let Some((domain, body)) = pi(st, goal)
        && let falsity = konst(st, "False")
        && same(k, st, l, domain, falsity)
    {
        let p = tm!(st, [fun domain ["False.elim" @[0] body {0}]]);
        return Some(moved_back(st, back, p));
    }
    let p = stated_or_opened(k, st, l, goal)
        .or_else(|| at_values(st))
        .or_else(|| rewrite(k, st, l, goal, &known))
        .or_else(|| intro(k, st, l, goal))?;
    Some(moved_back(st, back, p))
}

/// `goal` where the facts state it as a whole, also those that a match on a
/// known value opens to.
fn stated_or_opened(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    stated(k, st, l, goal).or_else(|| {
        let opened = opened_matches(k, st, l);
        with_opened(st, l, opened, |st, inner| stated(k, st, inner, goal))
    })
}

/// `goal` where a fact states it as a whole, or concludes it.
fn stated(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let is = |st: &mut Store, l: &[(String, c::LogicalTy)], known: &Facts| {
        fact_from(k, st, l, goal, known)
            .or_else(|| direct_match(k, st, l, goal, known))
            .or_else(|| modus_ponens(k, st, l, goal, known))
            .or_else(|| refine(k, st, l, goal))
    };
    if let Some(p) = by_a_fact(k, st, l, goal) {
        return Some(p);
    }
    let known = facts(k, st, l);
    is(st, l, &known).or_else(|| {
        let added = forward_facts(k, st, l, &known);
        with_facts(st, l, FORWARD, &added, |st, wider| {
            let known = facts(k, st, wider);
            is(st, wider, &known)
        })
    })
}

/// The prefix of a fact restated at a matched value ([`case_values`]).
const CASE_VALUE: &str = "$case-value:";

/// A matched arm's fact that a local is a variant written out, `x =
/// V(..)` (`core.check.case`), read as an equation to substitute: every
/// fact naming `x` (as itself or through its model) is also known at the
/// variant, where the kernel reads the model of a written variant as the
/// model's constructor. One equation per local, the last in scope.
fn case_values(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<Along> {
    let mut out: Vec<Along> = vec![];
    for (h, a) in l.iter().rev() {
        if h.starts_with(CASE_VALUE) {
            continue;
        }
        let h = mk::var(st, h);
        let Some(e) = prop_of(a).and_then(|eq| Along::of(st, h, eq)) else {
            continue;
        };
        let Along { t: x, v, .. } = e;
        if !matches!(st.tm_view(v), View::Variant { .. }) {
            continue;
        }
        match st.tm_view(x) {
            // `V(xs) = V(ys)`: each written component of the case's binders
            // `ys` is the other side's
            View::Variant { .. } => {
                for e in payload_equations(k, st, e) {
                    let variable = matches!(st.tm_view(e.t), View::Var { .. });
                    if variable && !leads_to(st, &out, e.v, e.t) && !out.iter().any(|o| o.t == e.t)
                    {
                        out.push(e);
                    }
                }
            }
            View::Var { .. } if !leads_to(st, &out, v, x) && !out.iter().any(|e| e.t == x) => {
                out.push(e);
            }
            _ => {}
        }
    }
    out
}

/// Whether `t`, moved along `eqs`, comes to name `sought`. No equation of
/// `eqs` leads back to its own left side, so this ends.
fn leads_to(st: &Store, eqs: &[Along], t: Tm, sought: Tm) -> bool {
    occurs(st, sought, t)
        || (eqs.iter()).any(|e| occurs(st, e.t, t) && leads_to(st, eqs, e.v, sought))
}

/// An enum snapshot's variant written out: its shape, the variant's name
/// and the values of its fields.
fn variant(st: &Store, t: Tm) -> Option<(c::Shape, Sym, Vec<Tm>)> {
    match st.tm_view(t) {
        View::Variant { s, v, values } => Some((s, v, st.tms_items(values))),
        _ => None,
    }
}

/// The variants of an enum shape, each its name and the types of its
/// fields.
pub(super) fn variants(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    s: c::Shape,
) -> Option<Vec<(Sym, Vec<Tm>)>> {
    let named = k.types().variants_of(st, s)?;
    Some(
        named
            .into_iter()
            .map(|(v, payload)| {
                let fields = match st.shape_view(payload) {
                    ShapeView::Record { fields, .. } => mk::parts_named(st, fields),
                    _ => vec![],
                };
                let fields = fields
                    .into_iter()
                    .map(|(_, f)| mk::shape_ty(st, f))
                    .collect();
                (v, fields)
            })
            .collect(),
    )
}

/// `fun xs => body`, one parameter for each of `domains`, the first
/// outermost.
pub(super) fn lams(st: &mut Store, domains: &[Tm], body: Tm) -> Tm {
    domains
        .iter()
        .rev()
        .fold(body, |body, d| mk::lam(st, *d, body))
}

/// From `e`, `V(xs) = V(ys)`, written variants of one enum, the equation
/// `y = x` for each component `y` of `ys` that differs from its `x`:
/// `Eq.rec` along `e` of `Eq.refl x`, at the motive that
/// states, of a value of variant `V`, that its component is `x`.
fn payload_equations(k: &c::kernel::Kernel<'_>, st: &mut Store, e: Along) -> Vec<Along> {
    let Along { t: x, v: y, .. } = e;
    let (Some((s, v, xs)), Some((_, w, ys))) = (variant(st, x), variant(st, y)) else {
        return vec![];
    };
    let (v, same_variant) = (v, v == w);
    let Some(variants) = variants(k, st, s) else {
        return vec![];
    };
    let Some((_, fields)) = variants.iter().find(|(u, _)| *u == v) else {
        return vec![];
    };
    if !same_variant || fields.len() != xs.len() || xs.len() != ys.len() {
        return vec![];
    }
    let snap = e.ty;
    let mut out = vec![];
    for (i, ((&xi, &yi), &u)) in xs.iter().zip(&ys).zip(fields).enumerate() {
        if xi == yi || has_loose(st, xi) {
            continue;
        }
        let Some(level) = k.type_level(st, u) else {
            continue;
        };
        let at = At { ty: u, level };
        let field = mk::bound(st, (xs.len() - 1 - i) as u32);
        let arms: Vec<Tm> = variants
            .iter()
            .map(|(w, fs)| {
                let body = if *w == v {
                    at.eq(st, field, xi)
                } else {
                    konst(st, "True")
                };
                lams(st, fs, body)
            })
            .collect();
        // under the motive's two binders, the value is bound 1
        let (value, to_prop) = {
            let prop = mk::sort(st, 0);
            (mk::bound(st, 1), mk::lam(st, snap, prop))
        };
        let motive = mk::cases(st, s, value, to_prop, 1, &arms);
        let refl = at.refl(st, xi);
        let h = e.forward(st, motive, refl);
        out.push(at.along(yi, xi, h));
    }
    out
}

/// The bounded integer type `PSigma.{1,0} A B`, over `Nat` or `Int`, as
/// Core images a fixed-width integer's snapshot (`Kernel::int_ty`): `A`
/// and `B`.
fn bounded_parts(st: &Store, t: Tm) -> Option<(Tm, Tm)> {
    let ("PSigma", levels, args) = spine(st, t)? else {
        return None;
    };
    let [a, b] = args[..] else {
        return None;
    };
    (levels == [1, 0] && (is_const(st, a, "Nat") || is_const(st, a, "Int"))).then_some((a, b))
}

/// A numeral of a bounded integer type, `PSigma.mk A B n p` with `n` a
/// numeral (`Kernel::int_const`): `n` and `p`.
fn bounded_numeral(st: &Store, t: Tm) -> Option<(Tm, Tm)> {
    let ("PSigma.mk", levels, args) = spine(st, t)? else {
        return None;
    };
    let [_, _, n, p] = args[..] else {
        return None;
    };
    let nat = |t: Tm| matches!(st.tm_view(t), View::Nat { .. });
    let numeral = match spine(st, n) {
        Some(("Int.ofNat" | "Int.negSucc", _, a)) => matches!(a[..], [a] if nat(a)),
        _ => nat(n),
    };
    (levels == [1, 0] && numeral).then_some((n, p))
}

/// `PSigma.fst A B t`, or the numeral where `t` is one.
fn bounded_value(st: &mut Store, a: Tm, b: Tm, t: Tm) -> Tm {
    match bounded_numeral(st, t) {
        Some((n, _)) => n,
        None => tm!(st, ["PSigma.fst" @[1, 0] a b t]),
    }
}

/// An equation between a bounded integer and a numeral of its type: the
/// type, its parts and the two sides.
fn bounded_equation(st: &Store, t: Tm) -> Option<[Tm; 5]> {
    let [ty, x, y] = eq_parts(st, t)?;
    let (a, b) = bounded_parts(st, ty)?;
    (bounded_numeral(st, x).is_some() || bounded_numeral(st, y).is_some())
        .then_some([ty, a, b, x, y])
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
    goal: Tm,
) -> Option<Option<Tm>> {
    const PREFIX: &str = "$bounded";
    // the equation of the values
    let values = |st: &mut Store, [_, a, b, x, y]: [Tm; 5]| {
        let (x, y) = (bounded_value(st, a, b, x), bounded_value(st, a, b, y));
        tm!(st, ["Eq" @[1] a x y])
    };
    // each fact `x === y` at a bounded type, a side a numeral: the values'
    // equation, by `Eq.rec` along it
    let mut moved: Vec<(String, Tm, Tm)> = vec![];
    for (x, t) in l {
        let name = format!("{PREFIX}{x}");
        if x.starts_with(PREFIX) || l.iter().any(|(y, _)| *y == name) {
            continue;
        }
        let Some(sides) = prop_of(t).and_then(|t| bounded_equation(st, t)) else {
            continue;
        };
        let stated = values(st, sides);
        let [ty, a, b, lhs, rhs] = sides;
        let h = mk::var(st, x);
        // at `v`, `fst lhs = fst v`
        let body = {
            let [a, b, lhs] = [a, b, lhs].map(|t| shift(st, t, 2));
            tm!(st, ["Eq" @[1] a
                ["PSigma.fst" @[1, 0] a b lhs]
                ["PSigma.fst" @[1, 0] a b {1}]])
        };
        let refl = tm!(st, ["Eq.refl" @[1] a ["PSigma.fst" @[1, 0] a b lhs]]);
        let proof = Along::new(ty, lhs, rhs, h).forward(st, body, refl);
        moved.push((name, stated, proof));
    }
    let mut inner = l.to_vec();
    inner.extend(moved.iter().map(|(x, f, _)| (x.clone(), prop(*f))));
    // a goal `x === y` at a bounded type, a side a numeral: from the
    // values' equation `h`,
    // `Eq.rec (fun v _ => forall q: B v, x = mk v q) (fun q => refl x) h (snd y)`,
    // which is `x = y` by pair eta, and `q` is `snd x` by proof irrelevance
    if let Some(sides) = bounded_equation(st, goal) {
        let sub = values(st, sides);
        let Some(h) = solve_grown(k, st, l, &inner, sub) else {
            return Some(None);
        };
        let [ty, a, b, x, y] = sides;
        let (y_value, y_proof) = bounded_numeral(st, y).unwrap_or_else(|| {
            (
                tm!(st, ["PSigma.fst" @[1, 0] a b y]),
                tm!(st, ["PSigma.snd" @[1, 0] a b y]),
            )
        });
        let body = {
            let domain = shift(st, b, 2);
            let [ty, a, b, x] = [ty, a, b, x].map(|t| shift(st, t, 3));
            tm!(st, [pi [domain {1}] ["Eq" @[1] ty x ["PSigma.mk" @[1, 0] a b {2} {0}]]])
        };
        let x_value = tm!(st, ["PSigma.fst" @[1, 0] a b x]);
        let base = {
            let [ty, x] = [ty, x].map(|t| shift(st, t, 1));
            tm!(st, [fun [b x_value] ["Eq.refl" @[1] ty x]])
        };
        let p = Along::new(a, x_value, y_value, h).forward(st, body, base);
        let p = mk::app(st, p, y_proof);
        return Some(lets(st, p, &moved));
    }
    if moved.is_empty() {
        return None;
    }
    Some(solve_grown(k, st, l, &inner, goal).and_then(|p| lets(st, p, &moved)))
}

/// A scope and a goal read along equations ([`read_along`]).
struct Read {
    /// the scope with each restated fact after the facts as they were
    scope: Vec<(String, c::LogicalTy)>,
    goal: Tm,
    /// the restated facts: name, proposition and proof
    facts: Vec<(String, Tm, Tm)>,
    /// the equations the goal moved along, each with its motive's body
    back: Vec<(Along, Tm)>,
}

impl Read {
    /// The proof of the goal as it was, from `p`, its proof as read.
    fn prove(self, st: &mut Store, mut p: Tm) -> Option<Tm> {
        p = moved_back(st, self.back, p);
        lets(st, p, &self.facts)
    }
}

/// The goal, proved with the goal and the facts read along `eqs`
/// ([`read_along`]). `None` when that proof is not found.
fn along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    eqs: &[Along],
    prefix: &str,
) -> Option<Tm> {
    let eqs = Eqs {
        all: eqs,
        read: (0, 0),
    };
    let read = read_along(k, st, l, goal, eqs, prefix, moved_to_arm)?;
    let p = solve_grown(k, st, l, &read.scope, read.goal)?;
    read.prove(st, p)
}

/// How a fact is restated, given whether an equation moved it; `None`
/// leaves it out ([`moved_to_arm`], [`computed_at_known`]).
type Restate = fn(
    &c::kernel::Kernel<'_>,
    &mut Store,
    &[(String, c::LogicalTy)],
    Tm,
    bool,
    &mut Moved,
) -> Option<Tm>;

/// A moved fact that matches on a value written out is its arm, as the
/// recursor reduces by iota (as `derive` reads a goal).
fn moved_to_arm(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    mut t: Tm,
    moved: bool,
    _: &mut Moved,
) -> Option<Tm> {
    if !moved {
        return None;
    }
    while is_elimination(st, t)
        && let Some(arm) = arm_at(k, st, l, t)
        && arm != t
    {
        t = arm;
    }
    Some(t)
}

/// A fact read at the constructors known in scope (`logic.hole.fact`): one
/// an equation moved, or a match, whose value the arm of an explicit match
/// around the hole may already have written out.
fn computed_at_known(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    moved: bool,
    kept: &mut Moved,
) -> Option<Tm> {
    let t = zeta_head(st, t);
    (moved || is_elimination(st, t)).then(|| computed(k, st, l, t, &mut kept.computed))
}

/// What reading one scope along equations says of terms, for the next scope:
/// two in a row share most of their facts and equations.
#[derive(Default)]
pub(super) struct Moved {
    /// By the left side of an equation, which terms name it ([`holds`]).
    named: FxMap<Tm, FxMap<Id, bool>>,
    /// A fact at the right side of an equation, by the fact and both sides
    /// ([`moved_once`]).
    at: FxMap<[Tm; 3], Option<(Tm, Tm)>>,
    /// Terms computed in the scope ([`computed`]).
    pub(super) computed: Scoped<Tm, Tm>,
}

/// The facts of a scope, each moved along the equations it names.
struct Moves<'a> {
    eqs: &'a [Along],
    /// The kernel and the scope a moved fact must have a type in, where that
    /// is asked, with the premises about each equation's left side.
    scope: Option<(&'a c::kernel::Kernel<'a>, &'a [(String, c::LogicalTy)])>,
    premises: Vec<Option<Premises>>,
    /// The equations' left sides.
    left: Vec<Sought>,
    kept: Moved,
}

impl<'a> Moves<'a> {
    fn new(
        st: &Store,
        scope: Option<(&'a c::kernel::Kernel<'a>, &'a [(String, c::LogicalTy)])>,
        eqs: &'a [Along],
        kept: Moved,
    ) -> Self {
        Moves {
            eqs,
            scope,
            premises: eqs.iter().map(|_| None).collect(),
            left: eqs.iter().map(|e| Sought::new(st, e.t)).collect(),
            kept,
        }
    }

    /// `t`, with proof `pf`, moved along the equations it names, and whether
    /// one moved it. An equation is left alone where its value sits inside a
    /// proof, or inside the type of a value or a premise that would keep the
    /// type it has. None of the first `done` equations moves `t` as it is.
    fn fact(&mut self, st: &mut Store, mut t: Tm, mut pf: Tm, done: usize) -> (Tm, Tm, bool) {
        let mut changed = false;
        // a right side may name another equation's left side: one pass
        // per equation reaches every chain, and no more can change
        for pass in 0..=self.eqs.len() {
            let done = if pass == 0 { done } else { 0 };
            let mut again = false;
            let by_equation = self.eqs.iter().zip(&mut self.premises).zip(&self.left);
            for ((e, premises), left) in by_equation.skip(done) {
                if left.is_not_in(st, t.0) {
                    continue;
                }
                let seen = self.kept.named.entry(e.t).or_default();
                if !holds(st, t, &[*left], seen) {
                    continue;
                }
                let at = self.kept.at.entry([t, e.t, e.v]);
                let Some((at, body)) = *at.or_insert_with(|| moved_once(st, t, e)) else {
                    continue;
                };
                let moved = e.forward(st, body, pf);
                if let Some((k, l)) = self.scope
                    && (premises
                        .get_or_insert_with(|| Premises::of(st, l, *left, seen))
                        .used(st, t)
                        || shapes_name(st, t, e.t, *left, seen))
                    && !has_type(k, st, l, moved, &prop(at))
                {
                    continue;
                }
                (t, pf) = (at, moved);
                again = true;
            }
            changed |= again;
            if !again {
                break;
            }
        }
        (t, pf, changed)
    }
}

/// The premises of a scope that state something of a term, as the proofs
/// written into facts use them. Built and asked about once for all the facts
/// of the scope, which share most of what they are made of.
struct Premises {
    /// the premises' variables
    stating: Vec<Sought>,
    /// whether a part of a fact uses one
    uses: FxMap<Id, bool>,
}

impl Premises {
    /// The premises of `l` that state something of `x`, with which parts of
    /// facts name it.
    fn of(
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        x: Sought,
        named: &mut FxMap<Id, bool>,
    ) -> Premises {
        fn stated(st: &Store, a: &c::LogicalTy) -> Option<Tm> {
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
        let mut stating = vec![];
        for (h, a) in l {
            if stated(st, a).is_some_and(|p| holds(st, p, &[x], named)) {
                let h = mk::var(st, h);
                stating.push(Sought::new(st, h));
            }
        }
        Premises {
            stating,
            uses: FxMap::default(),
        }
    }

    /// Whether `t` uses one of them. Each keeps its type when the term it is
    /// about is replaced in `t`, so what is left may have none, and the
    /// kernel answers nothing in a scope with such a fact.
    fn used(&mut self, st: &Store, t: Tm) -> bool {
        let Premises { stating, uses } = self;
        !stating.is_empty() && holds(st, t, stating, uses)
    }
}

/// Whether the type of a snapshot that `t` writes out names `x`: `t` may
/// also name a value of that type, whose type stays when `x` is replaced.
/// `sought` is `x`, with which parts of facts name it.
fn shapes_name(st: &mut Store, t: Tm, x: Tm, sought: Sought, named: &mut FxMap<Id, bool>) -> bool {
    // a value written out is no part that names its type
    let is_type = matches!(st.tm_view(x), View::ShapeTy { .. });
    let mut shapes = vec![];
    each(st, t, value_parts, &mut |t| {
        if let View::ShapeTy { s } | View::Record { s, .. } | View::Variant { s, .. } =
            st.tm_view(t)
        {
            shapes.push(s);
        }
        !is_type && !holds(st, t, &[sought], named)
    });
    shapes.into_iter().any(|s| {
        let ty = mk::shape_ty(st, s);
        occurs(st, x, ty)
    })
}

/// `t` at the right side of the equation `e`, whose left side it names
/// outside a proof, and the body of the motive that moves it there.
fn moved_once(st: &mut Store, t: Tm, e: &Along) -> Option<(Tm, Tm)> {
    let at = abstract_outside_proofs(st, t, e.t, 0)?;
    if at == t {
        return None;
    }
    let body = abstract_outside_proofs(st, t, e.t, 1)?;
    Some((instantiate(st, at, e.v), body))
}

/// The equations that a scope is read along.
#[derive(Clone, Copy)]
struct Eqs<'a> {
    all: &'a [Along],
    /// How many entries of the scope were read before, and along how many of
    /// `all`. Those move none of these again.
    read: (usize, usize),
}

/// `goal` moved along each of `eqs` that it names, and the equations that
/// moved it, each with its motive's body.
fn moved_goal(st: &mut Store, mut goal: Tm, eqs: &[Along]) -> (Tm, Vec<(Along, Tm)>) {
    let mut back = vec![];
    for e in eqs {
        if let Some((at, body)) = moved_once(st, goal, e) {
            back.push((*e, body));
            goal = at;
        }
    }
    (goal, back)
}

/// The proof of a goal from `p`, a proof of what [`moved_goal`] moved it to.
fn moved_back(st: &mut Store, back: Vec<(Along, Tm)>, p: Tm) -> Tm {
    let back = back.into_iter().rev();
    back.fold(p, |p, (e, body)| e.transport(st, body, p))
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
    goal: Tm,
    eqs: Eqs<'_>,
    prefix: &str,
    restate: Restate,
) -> Option<Read> {
    let facts = scope_along(k, st, l, eqs, prefix, restate);
    // the goal, moved along every equation it names
    let (goal, back) = moved_goal(st, goal, eqs.all);
    if facts.is_empty() && back.is_empty() {
        return None;
    }
    Some(Read {
        scope: with_read(l, &facts),
        goal,
        facts,
        back,
    })
}

/// What the scope `l` read along `eqs` adds to it ([`read_along`]).
fn scope_along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    eqs: Eqs<'_>,
    prefix: &str,
    restate: Restate,
) -> Vec<(String, Tm, Tm)> {
    let mut facts: Vec<(String, Tm, Tm)> = vec![];
    let kept = reading(k, st, l, |read, _| std::mem::take(&mut read.moved));
    let mut moves = Moves::new(st, Some((k, l)), eqs.all, kept);
    for (i, (x, t)) in l.iter().enumerate() {
        if x.starts_with(prefix) {
            continue;
        }
        let Some(cur) = prop_of(t) else {
            continue;
        };
        let pf = mk::var(st, x);
        let done = if i < eqs.read.0 { eqs.read.1 } else { 0 };
        let (cur, pf, changed) = moves.fact(st, cur, pf, done);
        let Some(cur) = restate(k, st, l, cur, changed, &mut moves.kept) else {
            continue;
        };
        // what the scope already states adds nothing
        let name = format!("{prefix}{x}");
        if !(l.iter()).any(|(y, b)| prop_of(b) == Some(cur) || *y == name) {
            facts.push((name, cur, pf));
        }
    }
    let kept = moves.kept;
    reading(k, st, l, |read, _| read.moved = kept);
    facts
}

/// The scope `l` with the `facts` that reading it adds.
fn with_read(
    l: &[(String, c::LogicalTy)],
    facts: &[(String, Tm, Tm)],
) -> Vec<(String, c::LogicalTy)> {
    let facts = facts.iter().map(|(x, f, _)| (x.clone(), prop(*f)));
    l.iter().cloned().chain(facts).collect()
}

/// The run-time value whose model `t` is: `v` of `M[v]`, written as a
/// model or as the cases that map its payload.
pub(super) fn modeled(st: &Store, t: Tm) -> Option<Tm> {
    match st.tm_view(t) {
        View::Model { t, .. } | View::Cases { t, .. } => Some(t),
        _ => None,
    }
}

/// [`abstract_term`], leaving alone a proof written into the term (a
/// let), whose own type checking needs the term as it is.
fn abstract_outside_proofs(st: &mut Store, t: Tm, target: Tm, depth: u32) -> Option<Tm> {
    let mut left = false;
    let sought = Sought::new(st, target);
    let out = replace(
        st,
        t,
        &|st, id| sought.is_not_in(st, id) && !st.info(id).has_now(),
        &mut |st, u, under| {
            if u == target {
                return Some(mk::bound(st, depth + under));
            }
            match st.tm_view(u) {
                View::App { .. } => applied_after(st, u, target, depth + under),
                View::Lam { .. } | View::Pi { .. } => None,
                View::LetE { .. } => Some(u),
                _ => {
                    let at = abstract_term(st, u, target, depth + under);
                    left |= at.is_none();
                    Some(at.unwrap_or(u))
                }
            }
        },
    );
    (!left).then_some(out)
}

/// `t` with each field of a value that is written out, whole or by the fields
/// that were assigned, replaced by that field's value, and each value whose
/// field was assigned the value it had replaced by that value.
pub(super) fn written_fields(
    snaps: &LayeredVec<SnapDecl>,
    st: &mut Store,
    t: Tm,
    memo: &mut FxMap<Tm, Tm>,
) -> Tm {
    if !st.info(t.0).has_other_core() {
        return t;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let mut r = terms::map_children(st, t, &mut |st, x, _| {
        Ok::<_, std::convert::Infallible>(written_fields(snaps, st, x, memo))
    })
    .unwrap_or_else(|never| match never {});
    match st.tm_view(r) {
        View::Field { t: of, f } => r = field(snaps, st, of, f),
        View::SetField { t: of, f, v } if field(snaps, st, of, f) == v => r = of,
        _ => {}
    }
    memo.insert(t, r);
    r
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
pub(super) fn proof_domain(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    domain: Tm,
) -> bool {
    let sort = prop(mk::sort(st, 0));
    has_type(k, st, l, domain, &sort)
}

/// Contradiction rules can use a known premise, never a data witness.
fn premise_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    domain: Tm,
    known: &Facts,
) -> Option<Tm> {
    let proof = fact_from(k, st, l, domain, known)?;
    proof_domain(k, st, l, domain).then_some(proof)
}

/// `P` and `Q` of an implication `P -> Q`, whose `Q` names no proof of
/// `P`.
pub(super) fn implication(st: &mut Store, t: Tm) -> Option<(Tm, Tm)> {
    let (domain, body) = pi(st, t)?;
    Some((domain, unshift(st, body, 1)?))
}

/// The name of a fact [`forward_step`] adds.
const FORWARD: &str = "$forward";

/// The goal with the facts that the others give by their form
/// ([`forward_facts`]), each as `(fun (x: q) => ..) (h a)`. Once per search
/// ([`solve`]).
fn forward_step(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<Tm> {
    let known = facts(k, st, l);
    let added = forward_facts(k, st, l, &known);
    with_facts(st, l, FORWARD, &added, |st, wider| derive(k, st, wider, a))
}

/// The facts [`forward_step`] adds to `known`, each with its proof: what
/// they give by their form ([`by_form::given`]).
fn forward_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Rc<Facts> {
    follows(
        k,
        st,
        l,
        |read| &mut read.forward,
        |st| {
            // a field's equation may be the premise of another fact
            let fields = fields_of_equations(k, st, l, known);
            by_form::given(k, st, l, known, fields).into()
        },
    )
}

/// The equations of the fields, from each equation of `known` between values
/// of one constructor or of one record shape.
fn fields_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(Tm, Tm)> {
    let mut fields = injections_of(k, st, l, known);
    fields.extend(record_fields_of_equations(k, st, l, known));
    fields
}

/// What `find` proves with the facts `added`, named from `prefix`, in scope.
fn with_facts(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    prefix: &str,
    added: &Facts,
    find: impl FnOnce(&mut Store, &[(String, c::LogicalTy)]) -> Option<Tm>,
) -> Option<Tm> {
    if added.is_empty() {
        return None;
    }
    let names: Vec<String> = (0..added.len()).map(|i| format!("{prefix}{i}")).collect();
    let mut wider = l.to_vec();
    for (x, (_, q)) in names.iter().zip(added) {
        wider.push((x.clone(), prop(*q)));
    }
    let t = find(st, &wider)?;
    apply_facts(st, t, &names, added)
}

/// The name of a fact [`models_step`] adds. A step that puts another fact
/// in place of one keeps the name inside the new one, which tells that the
/// models are read.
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
) -> Option<Tm> {
    if l.iter().any(|(x, _)| x.contains(MODELS)) {
        return None;
    }
    let goal = prop_of(a)?;
    let mut known = facts(k, st, l);
    let read = forward_facts(k, st, l, &known);
    known.extend(read.iter().copied());
    let new: Vec<Tm> = l
        .iter()
        .filter(|(x, _)| !outer.iter().any(|(y, _)| x == y))
        .map(|(x, _)| mk::var(st, x))
        .collect();
    let mut added = models_of_equations(k, st, l, goal, &known, &new);
    added.extend(field_reads_of_equations(k, st, l, goal, &known, &new));
    with_facts(st, l, MODELS, &added, |st, wider| {
        solve_reporting(k, st, wider, a, true, &mut None)
            .or_else(|| side_left(k, st, wider, goal, Sides::Far))
            .or_else(|| read_known_facts(k, st, wider, goal))
    })
}

/// Bind the derived facts that `t` uses as lambda arguments. Each fact may
/// refer to earlier facts.
fn apply_facts(st: &mut Store, t: Tm, names: &[String], facts: &Facts) -> Option<Tm> {
    debug_assert_eq!(names.len(), facts.len());
    let facts = names.iter().zip(facts);
    let facts: Vec<_> = facts.map(|(x, &(p, a))| (x.clone(), a, p)).collect();
    let facts = used(st, t, &facts);
    let names: Vec<String> = facts.iter().map(|(x, ..)| x.clone()).collect();
    let mut body = under(st, t, &names)?;
    for (i, &(_, domain, proof)) in facts.iter().enumerate().rev() {
        let domain = under(st, domain, &names[..i])?;
        let proof = under(st, proof, &names[..i])?;
        body = tm!(st, [[fun domain body] proof]);
    }
    Some(body)
}

/// A proof of `a` by the steps for its form. A goal that was asked for before
/// in this scope is not searched for again.
pub(super) fn derive(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<Tm> {
    let goal = prop_of(a);
    if let Some(goal) = goal
        && let Some(found) = k.found(l, goal)
    {
        return found;
    }
    if !k.may_ask() {
        return None;
    }
    let found = goal
        .and_then(|goal| {
            by_a_fact(k, st, l, goal).or_else(|| comparison(k, st, l, goal, &mut None))
        })
        .or_else(|| derive_reporting(k, st, l, a, &mut None));
    if let Some(goal) = goal {
        k.keep_found(l, goal, found);
    }
    found
}

/// The layout of a repeated field is an array, but the field offset
/// still carries an ordinary record prefix. Rebuild that many equal
/// placements and prove the resulting prefix fits in the array.
#[derive(Clone, Copy)]
enum FieldQuery {
    Extent(Tm, Tm),
    Offset(Tm),
}

fn repeated_field(st: &mut Store, query: FieldQuery, record: Tm, premise: Tm) -> Option<Tm> {
    let [m, elem, n] = args_of(st, record, "Layout.array")?;
    let mut index = 0usize;
    let offset = match query {
        // The first offset may have folded away with the addition.
        FieldQuery::Extent(at, _) => args_of(st, at, "Nat.add").map_or(at, |[offset, _]| offset),
        FieldQuery::Offset(offset) => offset,
    };
    if let Some([_, placement]) = args_of(st, offset, "Layout.size")
        && let Some([_, mut previous, _, _]) = args_of(st, placement, "Layout.offset")
    {
        while let Some([_, before, _]) = args_of(st, previous, "Layout.field") {
            index += 1;
            previous = before;
        }
    }
    let zero = mk::nat(st, 0);
    let mut parts = tm!(st, ["Layout.placed" zero zero zero ["Layout.nothing"]]);
    let mut step = tm!(st, ["Layout.uniform_start" ["Layout.size" m elem]]);
    let mut previous = parts;
    // Bounds use the prefix ending with this field. An offset
    // uses the prefix immediately before it.
    let fields = index + usize::from(matches!(query, FieldQuery::Extent(..)));
    for j in 0..fields {
        let i = mk::nat(st, j);
        previous = parts;
        step = tm!(st, ["Layout.uniform_next" m parts elem i n premise step]);
        parts = tm!(st, ["Layout.field" m parts elem]);
    }
    let count = mk::nat(st, fields);
    let yes = decided_as(st, true);
    let le = tm!(st, ["Nat.ble.sound" count n yes]);
    if matches!(query, FieldQuery::Offset(_)) {
        return Some(tm!(st, ["Layout.uniform_offset" m parts elem count n premise step le]));
    }
    let bound = tm!(st, ["Layout.uniform_bound" m parts elem count n premise step le]);
    Some(tm!(st, ["Layout.field_bound" m previous elem record bound]))
}

/// A reader for a generic record works under the premise that the
/// record fits. A field is within the prefix ending at that field.
/// Recover that prefix by walking back from the whole record. Keep
/// only a proof that the kernel checks at the exact requested type,
/// including the offset, the field size and the enclosing record.
pub(super) fn field_bound(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let query = if let Some([_, offset, _]) = args_of(st, goal, "Eq") {
        FieldQuery::Offset(offset)
    } else {
        let [fits, end] = args_of(st, goal, "And")?;
        let fits = beta_head(st, fits);
        if !layout_range(st, fits) {
            return None;
        }
        let [at, total] = args_of(st, end, "Nat.le")?;
        FieldQuery::Extent(at, total)
    };
    for (x, a) in l.iter().rev() {
        let Some(p) = prop_of(a)
            .map(|p| beta_head(st, p))
            .filter(|p| layout_range(st, *p))
        else {
            continue;
        };
        let (_, _, args) = spine(st, p)?;
        let premise = mk::var(st, x);
        for &term in &args {
            if let Some(proof) = repeated_field(st, query, term, premise)
                && has_type(k, st, l, proof, &prop(goal))
            {
                return Some(proof);
            }
        }
        let FieldQuery::Extent(at, total) = query else {
            continue;
        };
        let Some((r, m, mut parts)) = args.iter().find_map(|&term| {
            let ("Layout.whole", _, args) = spine(st, term)? else {
                return None;
            };
            let &[m, parts] = &args[..] else { return None };
            Some((term, m, parts))
        }) else {
            continue;
        };
        let mut bound = tm!(st,["Layout.whole_bound" m parts premise]);
        while let Some(("Layout.field", _, args)) = spine(st, parts) {
            let &[_, previous, field] = &args[..] else {
                break;
            };
            let here = tm!(st,["Layout.field_bound" m previous field r bound]);
            if has_type(k, st, l, here, &prop(goal)) {
                return Some(here);
            }
            bound = tm!(st,["Layout.before" m previous field r bound]);
            parts = previous;
        }
        // Consecutive closed fields are folded to a single placed
        // prefix. For the last of them, recover the previous prefix
        // from the offset. For the first, its offset is zero and the
        // kernel can check its extent against the closed byte count.
        if let Some([offset, _]) = args_of(st, at, "Nat.add")
            && let Some([_, placement]) = args_of(st, offset, "Layout.size")
            && let Some([_, previous, field, _]) = args_of(st, placement, "Layout.offset")
        {
            let here = tm!(st, ["Layout.field_bound" m previous field r bound]);
            if has_type(k, st, l, here, &prop(goal)) {
                return Some(here);
            }
        }
        if let Some([n, _, _, _]) = args_of(st, parts, "Layout.placed") {
            let [fits, end] = args_of(st, goal, "And")?;
            let yes = decided_as(st, true);
            let ok = tm!(st, ["Eq" @[1] ["Bool"] ["Bool.true"] ["Bool.true"]]);
            let prefix = tm!(st, ["And.right" ok ["Nat.le" n total] bound]);
            let le = tm!(st, ["Nat.le_trans" at n total ["Nat.ble.sound" at n yes] prefix]);
            let proof = tm!(st, ["And.intro" fits end yes le]);
            if has_type(k, st, l, proof, &prop(goal)) {
                return Some(proof);
            }
        }
    }
    None
}

fn layout_range(st: &Store, t: Tm) -> bool {
    matches!(
        spine(st, t),
        Some(("Layout.in_range" | "foundation::mem::layout_fits", _, _))
    )
}

fn derive_reporting(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    let Some(goal) = prop_of(a) else {
        return fact(k, st, l, a);
    };
    // layout_fits is the prelude's range flag equal to true. Try the
    // proof for the requested polarity. Kernel conversion must check
    // the flag, so an open parameter never succeeds by this step.
    let negative = negation(st, goal);
    if layout_range(st, negative.unwrap_or(goal)) {
        let proof = if negative.is_some() {
            tm!(st, ["Bool.eq_false.ne" ["Bool.false"] ["Eq.refl" @[1] ["Bool"] ["Bool.false"]]])
        } else {
            tm!(st, ["Eq.refl" @[1] ["Bool"] ["Bool.true"]])
        };
        if has_type(k, st, l, proof, a) {
            return Some(proof);
        }
        // a type fits where one of its extent does
        if negative.is_none() {
            for (x, a) in l.iter().rev() {
                let known = prop_of(a).map(|p| beta_head(st, p));
                if let Some(known) = known.filter(|p| layout_range(st, *p)) {
                    let h = mk::var(st, x);
                    if let Some(proof) = super::layouts::fits(k, st, l, goal, known, h) {
                        return Some(proof);
                    }
                }
            }
        }
    }
    // An `==` goal by one law step (`logic.hole.laws`).
    let laws = super::readings::reading(k, st, l, |read, st| read.laws(st));
    if laws.concerns(st, goal) {
        let known = facts(k, st, l);
        if let Some(p) = laws.goal(st, goal, &known, &mut |st, eq| derive_t(k, st, l, eq)) {
            return Some(p);
        }
    }
    // A goal under a `let` is its body at the value.
    if let View::LetE { value, body, .. } = st.tm_view(goal) {
        let goal = instantiate(st, body, value);
        return derive_t(k, st, l, goal);
    }
    // A predicate applied is its body at the argument: one that a struct
    // written out holds stands here as the closure given for it.
    let applied = beta_head(st, goal);
    if applied != goal {
        return derive_t(k, st, l, applied);
    }
    // `!p` where `p`, a `match` on a known value, is `False` there: a
    // catch-all arm's fact that its value missed an earlier pattern
    // (`logic.match.rest`).
    if let Some(p) = negation(st, goal)
        && reduces_to_false(k, st, l, p)
    {
        return Some(tm!(st, [fun p {0}]));
    }
    // A `match` goal on a known value is its arm: the recursor, or the
    // case analysis of a snapshot, reduces by iota, unfolding no
    // definition.
    if (is_elimination(st, goal) || known_cases(st, goal))
        && let Some(arm) = reduce_head(k, st, l, goal)
    {
        // with the matches and fields of written-out values inside it
        let arm = computed_values(k, st, l, arm);
        return derive_t(k, st, l, arm);
    }
    // Kernel::first_same prefers identical IDs over conversion, with
    // original premises preceding projections and reflected facts.
    if let Some(p) = by_a_fact(k, st, l, goal) {
        return Some(p);
    }
    let known = &facts(k, st, l);
    if let Some(t) = fact_from(k, st, l, goal, known)
        .or_else(|| reflect(k, st, l, goal, known))
        .or_else(|| modus_ponens(k, st, l, goal, known))
        .or_else(|| rewrite(k, st, l, goal, known))
        .or_else(|| nat_difference(k, st, l, goal))
        .or_else(|| register_holds(k, st, l, goal))
        .or_else(|| same_record(k, st, l, goal, known))
        .or_else(|| refine(k, st, l, goal))
        .or_else(|| contradiction(k, st, l, goal, known))
        .or_else(|| absurd(k, st, l, goal, known))
        .or_else(|| constructors_differ(k, st, l, goal, known))
        .or_else(|| ex_falso(k, st, l, goal, known))
        .or_else(|| complete(k, st, l, goal))
        .or_else(|| intro(k, st, l, goal))
        .or_else(|| by_computation(k, st, l, goal))
    {
        return Some(t);
    }
    by_form(k, st, l, goal, known, failure).or_else(|| {
        if testing(l) {
            return None;
        }
        bool_split(k, st, l, goal, known).flatten()
    })
}

/// The goal by the steps for its form: a comparison by its lemmas and
/// [`super::linear`], a conjunction by its parts, a disjunction by a side.
fn by_form(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
    failure: &mut Option<super::linear::GaveUp>,
) -> Option<Tm> {
    let mut linear = |st: &mut Store| match super::linear::prove(k, st, l, goal) {
        Ok(p) => Some(p),
        Err(why) => {
            *failure = Some(why);
            None
        }
    };
    // `!(a = b)` on `Nat`: by `linear` (`logic.hole.linear.goal`).
    if negation(st, goal).is_some() {
        return linear(st);
    }
    let (head, _, args) = spine(st, goal)?;
    match (head, &args[..]) {
        ("Eq", _) => reflexivity(k, st, l, goal)
            .or_else(|| singleton(k, st, l, goal))
            .or_else(|| opening(k, st, l, goal))
            .or_else(|| linear(st))
            .or_else(|| steps::reversed(k, st, l, goal, known))
            .or_else(|| steps::through(k, st, l, goal, known))
            .or_else(|| steps::arguments(k, st, l, goal)),
        ("False", []) => linear(st),
        ("Int.le", &[zero, e]) if is_int_zero(st, zero) => {
            int_nonneg(k, st, l, e).or_else(|| linear(st))
        }
        ("Int.le" | "Int.lt", [_, _]) => linear(st),
        ("Nat.le", &[x, y]) => order(k, st, l, x, y, ORDER_DEPTH, known).or_else(|| linear(st)),
        ("And", &[p, q]) => {
            let hp = derive_t(k, st, l, p)?;
            let hq = derive_t(k, st, l, q)?;
            Some(tm!(st, ["And.intro" p q hp hq]))
        }
        // A disjunction by either side. `derive` proposes terms the
        // checker checks later, so the left side's proof is checked here
        // before the right side is given up.
        ("Or", &[p, q]) => {
            let side = |st: &mut Store, t: Tm| {
                let h = derive_t(k, st, l, t)?;
                has_type(k, st, l, h, &prop(t)).then_some(h)
            };
            if let Some(h) = side(st, p) {
                return Some(tm!(st, ["Or.inl" p q h]));
            }
            let h = side(st, q)?;
            Some(tm!(st, ["Or.inr" p q h]))
        }
        _ => None,
    }
}

// A premise or case introduced during search can close that case. It
// cannot make a contradiction already at the hole prove an unrelated goal.
// Save the original facts across recursive calls and check them lazily,
// only when search actually attempts elimination (logic.hole.fact).
struct HoleScope {
    facts: c::followed::Logic,
    inconsistent: Option<bool>,
}

thread_local! {
    static HOLE: std::cell::RefCell<Option<HoleScope>> = const { std::cell::RefCell::new(None) };
}

fn at_hole<R>(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    run: impl FnOnce() -> R,
) -> R {
    struct Restore(Option<HoleScope>);
    impl Drop for Restore {
        fn drop(&mut self) {
            HOLE.replace(self.0.take());
        }
    }
    let _restore = Restore(HOLE.replace(Some(HoleScope {
        facts: k.keep_scope(l),
        inconsistent: None,
    })));
    run()
}

pub(super) fn entry_inconsistent(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    fallback: &[(String, c::LogicalTy)],
) -> bool {
    HOLE.with(|scope| {
        if let Some(result) = scope.borrow().as_ref().and_then(|s| s.inconsistent) {
            return result;
        }
        // A probe of False must not recursively probe its own assumptions.
        let mut root = scope.replace(Some(HoleScope {
            facts: Default::default(),
            inconsistent: Some(false),
        }));
        let l = root.as_ref().map_or(fallback, |s| &s.facts[..]);
        let result = k.keeping_found(|| {
            let goal = konst(st, "False");
            let known = facts(k, st, l);
            ex_falso(k, st, l, goal, &known).is_some()
                || decided_both_ways(k, st, l, true, &known).is_some()
                || absurd(k, st, l, goal, &known).is_some()
                || contradiction(k, st, l, goal, &known).is_some()
                || constructors_differ(k, st, l, goal, &known).is_some()
                || refine(k, st, l, goal).is_some()
                || super::table::prove(k, st, l, goal).is_some()
        });
        if let Some(root) = &mut root {
            root.inconsistent = Some(result);
        }
        scope.replace(root);
        result
    })
}

/// Which facts with two sides [`side_left`] tries. The order changes the work
/// of a search and not what it finds.
#[derive(Clone, Copy)]
enum Sides {
    /// The only one that names the newest local of the goal, a likely one
    /// that costs little to test: `i < n` in a loop is a side of the fact on
    /// `i`.
    Only,
    /// Those that name that local, where there are more.
    Near,
    /// The others.
    Far,
}

/// The goal from a fact with two sides, one of which the other facts rule
/// out (`logic.hole.ruled-out`), the facts that [`forward_step`] adds
/// included. Each test of a side is a search of its own, so all but
/// [`Sides::Only`] come after the steps that need none. While a side is
/// tested, no further fact is taken apart.
fn side_left(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    sides: Sides,
) -> Option<Tm> {
    if testing(l) {
        return None;
    }
    let mut names = l.iter().rev().map(|(x, _)| x);
    let newest = names.find(|x| goal.any_var(st, &|y| *x == y));
    let take = |st: &mut Store, l: &[(String, c::LogicalTy)], known: &Facts| {
        let names = |st: &Store, t: Tm| newest.is_some_and(|x| t.any_var(st, &|y| x == y));
        let far = matches!(sides, Sides::Far);
        let mut chosen = vec![];
        for &(h, t) in known {
            if !matches!(head_const(st, t), Some("Bool.rec" | "Or")) {
                continue;
            }
            // `i` is in the range's fact only at the matched value, `Some(i)`
            let near =
                names(st, t) || case_value_of(st, known, h, t).is_some_and(|(_, t)| names(st, t));
            if near != far {
                chosen.push((h, t));
            }
        }
        if !far && matches!(sides, Sides::Only) != (chosen.len() == 1) {
            return None;
        }
        cases(k, st, l, goal, &chosen, known, Use::SideLeft)
            .or_else(|| or_cases(k, st, l, goal, &chosen, Use::SideLeft))
            .flatten()
    };
    let known = facts(k, st, l);
    let added = forward_facts(k, st, l, &known);
    if added.is_empty() {
        return take(st, l, &known);
    }
    with_facts(st, l, FORWARD, &added, |st, wider| {
        let known = facts(k, st, wider);
        take(st, wider, &known)
    })
}

/// The goal `q` from a fact `h : p -> q` and a proof of `p`, found without
/// `h`, so a search never applies one implication through itself: `h(a)`.
fn modus_ponens(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    // a fact in scope, or a part of a conjunction in scope (the halves of
    // a `<==>`), without the fact it is part of while its premise is
    // derived
    known.iter().rev().find_map(|&(h, b)| {
        let (domain, q) = implication(st, b)?;
        if !same(k, st, l, q, goal) || !proof_domain(k, st, l, domain) {
            return None;
        }
        let mut root = h;
        while let Some(&a) = mk::spine(st, root).1.last() {
            root = a;
        }
        let x = mk::as_var(st, root)?.to_owned();
        let rest = without_facts(st, l, |y| y == x);
        let a = derive_t(k, st, &rest, domain)?;
        Some(mk::app(st, h, a))
    })
}

/// Whether `t` is `0` as an `Int`.
fn is_int_zero(st: &Store, t: Tm) -> bool {
    args_of(st, t, "Int.ofNat").is_some_and(|[n]| is_nat(st, n, "0"))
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
    e: Tm,
) -> Option<Tm> {
    let (head, _, args) = spine(st, e)?;
    let proof = match (head, &args[..]) {
        ("Int.ofNat", &[x]) => tm!(st, ["Nat.zero_le'" x]),
        ("Int.subNatNat", &[p, n]) => {
            let le = tm!(st, ["Nat.le" n p]);
            let h = derive_t(k, st, l, le)?;
            tm!(st, ["Int.subNatNat_nonneg" p n h])
        }
        ("Int.mul", &[c, x]) => {
            let [c] = args_of(st, c, "Int.ofNat")?;
            let h = int_nonneg(k, st, l, x)?;
            tm!(st, ["Int.mul_ofNat_nonneg" c x h])
        }
        ("Int.tmod", &[x, y]) => {
            let h = int_nonneg(k, st, l, x)?;
            tm!(st, ["Int.tmod_nonneg" x y h])
        }
        _ => return None,
    };
    let zero = mk::nat(st, 0);
    let goal = prop(tm!(st, ["Int.le" ["Int.ofNat" zero] e]));
    has_type(k, st, l, proof, &goal).then_some(proof)
}

/// How many facts `order` chains through.
const ORDER_DEPTH: u32 = 3;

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
    x: Tm,
    y: Tm,
    depth: u32,
    known: &Facts,
) -> Option<Tm> {
    let goal = prop(tm!(st, ["Nat.le" x y]));
    let fits = |st: &mut Store, t: Tm, u: Tm| {
        let t = prop(tm!(st, ["Nat.le" t u]));
        k.conv(st, l, &t, &goal)
    };
    if fits(st, x, x) {
        return Some(tm!(st, ["Nat.le.refl" x]));
    }
    if let Some([a, b]) = args_of(st, x, "Nat.sub")
        && fits(st, x, a)
    {
        return Some(tm!(st, ["Nat.sub_le" a b]));
    }
    if let Some([a, b]) = args_of(st, y, "Nat.add")
        && fits(st, a, y)
    {
        return Some(tm!(st, ["Nat.le_add" a b]));
    }
    // Keep the existing order of premises for `x <= m` and `x < m`.
    // Both propositions have the same inductive head and right side.
    // Compare their left operands by conversion, without building two
    // candidate applications for each premise. Strictness is tried second.
    // Each side is compared with all the premises at once, since asking the
    // kernel costs the length of the scope.
    let strict = tm!(st, ["Nat.succ" x]);
    let premises: Vec<(Tm, Tm, Tm)> = known
        .iter()
        .rev()
        .filter_map(|&(h, t)| args_of(st, t, "Nat.le").map(|[a, m]| (a, m, h)))
        .collect();
    let lefts: Vec<Tm> = premises.iter().map(|p| p.0).collect();
    let weak = k.same_each(st, l, x, &lefts);
    let rest: Vec<Tm> = (lefts.iter().zip(&weak))
        .filter_map(|(a, weak)| (!weak).then_some(*a))
        .collect();
    let mut less = k.same_each(st, l, strict, &rest).into_iter();
    let mut steps = vec![];
    for (&(_, m, h), weak) in premises.iter().zip(weak) {
        if weak {
            steps.push((m, h));
        } else if less.next() == Some(true) {
            // `x < m`, written so or by computation (`len(Cons(_, r))`
            // is `len(r) + 1`)
            steps.push((m, tm!(st, ["Nat.lt_le" x m h])));
        }
    }
    for &(m, h) in &steps {
        if fits(st, x, m) {
            return Some(h);
        }
    }
    if depth == 0 {
        return None;
    }
    // `a + b <= y` from `b + a <= y` (`Nat.le_add_comm`): a fact names a
    // sum in the order it was written, the normal form in its own.
    if let Some([a, b]) = args_of(st, x, "Nat.add") {
        let swapped = tm!(st, ["Nat.add" b a]);
        if let Some(h) = order(k, st, l, swapped, y, depth - 1, known) {
            return Some(tm!(st, ["Nat.le_add_comm" a b y h]));
        }
    }
    for (m, h) in steps {
        if let Some(rest) = order(k, st, l, m, y, depth - 1, known) {
            return Some(tm!(st, ["Nat.le_trans" x m y h rest]));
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
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    let (negated, comparison) = match negation(st, goal) {
        Some(p) => (true, p),
        None => (false, goal),
    };
    let decider = deciders::of(st, comparison)?;
    let decided = decider.term();
    // The decider's value, directly or through `Bool.not`.
    let is = bool_eq(st, decided, !negated);
    let h = match fact_from(k, st, l, is, known) {
        Some(h) => h,
        None => {
            let not = tm!(st, ["Bool.not" decided]);
            let is = bool_eq(st, not, negated);
            let h = fact_from(k, st, l, is, known)?;
            let lemma = konst(
                st,
                if negated {
                    "Bool.not.true"
                } else {
                    "Bool.not.false"
                },
            );
            tm!(st, [lemma decided h])
        }
    };
    Some(if negated {
        decider.refute(st, h)
    } else {
        decider.sound(st, h)
    })
}

/// `D xs = true` from a proof of the proposition `D` decides, by the
/// decider's `complete` lemma, and `d = v` for a connective `d` of `bool`s,
/// from a proof of what it decides or of its negation.
fn complete(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let (t, value) = decided_equation(st, goal)?;
    if decisions::is_connective(k, st, t) {
        return from_decision(k, st, l, t, value);
    }
    if !value {
        return None;
    }
    let (decider, prop) = deciders::read(k, st, t)?;
    let p = derive_t(k, st, l, prop)?;
    Some(decider.complete(st, p))
}

/// `t` and `v` of an equation `t = v` between a `bool` and a constant.
fn decided_equation(st: &Store, goal: Tm) -> Option<(Tm, bool)> {
    let [ty, t, v] = eq_parts(st, goal)?;
    Some((t, bool_value(st, v).filter(|_| is_const(st, ty, "Bool"))?))
}

/// `d = value` from a proof of what that says.
fn from_decision(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    d: Tm,
    value: bool,
) -> Option<Tm> {
    let decision = decisions::to_prove(k, st, d, value)?;
    let said = decision.said(st, value);
    let p = derive_t(k, st, l, said)?;
    Some(decision.goal(st, value, p))
}

/// An implication `P -> Q` whose `Q` does not mention its premise: `Q`
/// with a proof of `P` in scope, abstracted over it.
fn intro(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let (domain, body) = pi(st, goal)?;
    // A closed negation is its decider's, where it has one (`complete`).
    if is_const(st, body, "False") && closed(st, goal) && deciders::of(st, domain).is_some() {
        return None;
    }
    let h = format!("$intro{}", fresh(l, &["$intro"]));
    let mut inner = l.to_vec();
    inner.push((h.clone(), entry(st, domain)));
    // The body may use the hypothesis (`a && b` with `b` needing `a`).
    let var = mk::var(st, &h);
    let body = instantiate(st, body, var);
    // a new fact, so the forward step is taken again
    let proof = solve_with_new(k, st, l, &inner, body)?;
    if is_const(st, body, "False")
        && !proof.any_var(st, &|x| *x == h)
        && entry_inconsistent(k, st, l)
    {
        return None;
    }
    let proof = bind_var(st, proof, &h)?;
    Some(mk::lam(st, domain, proof))
}

/// A goal about a variable whose value a fact gives (`x === c`, `c` with no
/// variable): the goal at `c`, proved by the other procedures, moved back
/// along the fact (`Eq.rec`), as a branch on a `bool` place needs for
/// `!b`.
fn rewrite(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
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
    goal: Tm,
    depth: u32,
    known: &Facts,
    leaf: Leaf,
) -> Option<Tm> {
    let equations: Vec<Along> = known
        .iter()
        .filter_map(|&(h, b)| super::term::equation(st, b).map(|(at, t, v)| at.along(t, v, h)))
        .collect();
    for e in &equations {
        let Along { ty, t, v, .. } = *e;
        // A proof of P === Q is an ordinary proof value. Only a
        // written rewrite may transport a proof along it (logic.eq.use).
        if st.tm_view(ty) == (View::Sort { u: 0 })
            || closed(st, t)
            || occurs(st, t, v)
            || !occurs(st, t, goal)
        {
            continue;
        }
        // Case analysis can expose a constructor. An equation between
        // arbitrary variables does not give a case to analyze.
        // Bool atoms admit exhaustive case analysis, including a
        // comparison's result (logic.hole.fact).
        if !is_const(st, ty, "Bool") && !case_pattern(k, st, v) && !only_projected(k, st, t, goal) {
            continue;
        }
        // an `if` on `t` leaves the goal for one of its own branches, so a
        // chain of these ends
        if let Some((branch, prove)) = in_branch(st, goal, *e) {
            let Some(p) = derive_t(k, st, l, branch) else {
                continue;
            };
            return Some(prove(st, p));
        }
        // A builder can still be a lambda applied to the input. Expose
        // its constructor before projecting the selected field.
        let v = if matches!(st.tm_view(ty), View::ShapeTy { .. }) {
            beta_head(st, v)
        } else {
            v
        };
        let (Some(body), Some(at)) = (abstract_term(st, goal, t, 1), rewrite_term(st, goal, t, v))
        else {
            continue;
        };
        // The goal may hold a proof about `t`, such as the range of a length
        // (`s[1..]` ends at `s.len()`): of `v` that would prove nothing.
        let about = abstract_term(st, goal, t, 0)?;
        let motive = mk::lam(st, ty, about);
        let sort = mk::sort(st, 0);
        let family = mk::pi(st, ty, sort);
        if !has_type(k, st, l, motive, &prop(family)) {
            continue;
        }
        // Along a value that no equation in scope rewrites (a constructor
        // at type variables, a numeral), any derivation of the goal: `t`
        // leaves it and nothing rewritable enters, so a chain of rewrites
        // ends; along one that names a rewritten term (a variant's
        // payload), only reflexivity, `True`, a fact in scope, or a
        // further rewrite of the payload, at most `depth` equations deep,
        // so a chain of rewrites ends.
        let ends = !equations.iter().any(|r| occurs(st, r.t, v));
        let p = if ends && matches!(leaf, Leaf::Search) {
            derive_t(k, st, l, at)
        } else {
            reflexivity(k, st, l, at)
                .or_else(|| trivial(k, st, l, at))
                .or_else(|| fact_t(k, st, l, at))
                .or_else(|| {
                    (depth > 0)
                        .then(|| rewrite_within(k, st, l, at, depth - 1, known, leaf))
                        .flatten()
                })
        };
        let Some(p) = p else {
            continue;
        };
        return Some(e.transport(st, body, p));
    }
    None
}

/// The goal with a logical `if` on `d`, one of whose branches reads its
/// proof of the condition, replaced by the branch that `e`, `d = v`, takes,
/// and what makes a proof of the goal from one of that. Such a branch is a
/// term only while its `if` is on `d`, so the goal cannot be read with `d`
/// alone at `v`. `None` where the goal has no such `if`.
fn in_branch(
    st: &mut Store,
    goal: Tm,
    e: Along,
) -> Option<(Tm, impl use<> + FnOnce(&mut Store, Tm) -> Tm)> {
    let Along { t: d, v, h, .. } = e;
    let value = bool_value(st, v)?;
    let refl = tm!(st, ["Eq.refl" @[1] ["Bool"] d]);
    let mut on_d = vec![];
    visit(st, goal, &mut |u, _| {
        if !has_loose(st, u)
            && let Some(("Bool.rec", levels, args)) = spine(st, u)
            && levels == [1]
            && let [motive, no, yes, on, at] = args[..]
            && (on, at) == (d, refl)
        {
            on_d.push((u, [motive, no, yes]));
        }
        false
    });
    let mut reads_proof = |arm: Tm| match st.tm_view(arm) {
        View::Lam { body, .. } => unshift(st, body, 1).is_none(),
        _ => true,
    };
    let (found, [motive, no, yes]) =
        (on_d.into_iter()).find(|(_, [_, no, yes])| reads_proof(*no) || reads_proof(*yes))?;
    // the goal, with the `if` its bound variable
    let open = abstract_term(st, goal, found, 0)?;
    let branch = {
        let taken = mk::app(st, if value { yes } else { no }, h);
        let taken = beta_head(st, taken);
        let taken = zeta_head(st, taken);
        instantiate(st, open, taken)
    };
    // the goal with the `if` on `x`, under a proof of `d = x`
    let on = |st: &mut Store, x: Tm| {
        let branches = tm!(st, ["Bool.rec" @[1] motive no yes x {0}]);
        instantiate(st, open, branches)
    };
    let motive = {
        let x = mk::bound(st, 1);
        let at_x = on(st, x);
        tm!(st, [fun ["Bool"] [pi ["Eq" @[1] ["Bool"] d {0}] at_x]])
    };
    // the branch not taken, where `d` would have both values
    let other = {
        let v = bool_const(st, !value);
        let at_other = on(st, v);
        let lemma = if value {
            "Bool.eq_true.ne"
        } else {
            "Bool.eq_false.ne"
        };
        let differ = konst(st, lemma);
        let is = bool_eq(st, d, !value);
        tm!(st, [fun is ["False.elim" @[0] at_other [differ d h {0}]]])
    };
    let prove = move |st: &mut Store, p: Tm| {
        let is = bool_eq(st, d, value);
        let p = shift(st, p, 1);
        let p = mk::lam(st, is, p);
        let (no, yes) = if value { (other, p) } else { (p, other) };
        tm!(st, ["Bool.rec" @[0] motive no yes d refl])
    };
    Some((branch, prove))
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
    goal: Tm,
) -> Option<Tm> {
    // the `Int.subNatNat a b` terms that name no binder of the goal
    let mut found: Vec<(Tm, Tm, Tm)> = vec![];
    each(st, goal, plain_parts, &mut |t| {
        if let Some([a, b]) = args_of(st, t, "Int.subNatNat")
            && !has_loose(st, t)
        {
            found.push((t, a, b));
        }
        false
    });
    for (t, a, b) in found {
        let le = tm!(st, ["Nat.le" b a]);
        let Ok(h) = super::linear::prove(k, st, l, le) else {
            continue;
        };
        let v = tm!(st, ["Int.ofNat" ["Nat.sub" a b]]);
        let eq = tm!(st, ["Int.subNatNat_ofNat" a b h]);
        let (Some(body), Some(at)) = (abstract_term(st, goal, t, 1), rewrite_term(st, goal, t, v))
        else {
            continue;
        };
        let Some(p) = derive_t(k, st, l, at) else {
            continue;
        };
        let int = konst(st, "Int");
        let proof = Along::new(int, t, v, eq).transport(st, body, p);
        // a proof written into the goal may name the difference, and then
        // says nothing of the natural
        if has_type(k, st, l, proof, &prop(goal)) {
            return Some(proof);
        }
    }
    None
}

/// `logic.match.refine`: a fact that names a variable `x` with a known
/// `x = v`, `v` a constructor applied to terms, is also known at `v`: the
/// goal is that fact at `v`, or the fact at `v` is `False`.
fn refine(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let props: Vec<(Tm, Tm)> = l
        .iter()
        .rev()
        .filter_map(|(x, b)| Some((mk::var(st, x), prop_of(b)?)))
        .collect();
    // every fact at each value an equation in scope fixes, with its proof;
    // compared with the goal, and with `False`, in one pass each
    let (mut ats, mut proofs) = (vec![], vec![]);
    for &(h, b) in &props {
        let Some((at_ty, x, v)) = super::term::equation(st, b) else {
            continue;
        };
        let Some(name) = mk::as_var(st, x).map(str::to_owned) else {
            continue;
        };
        if v.any_var(st, &|y| y == name) || !case_pattern(k, st, v) {
            continue;
        }
        for &(g, f) in &props {
            if g == h || !f.any_var(st, &|y| y == name) {
                continue;
            }
            let Some(body) = abstract_term(st, f, x, 1) else {
                continue;
            };
            ats.push(subst_var(st, f, &name, v));
            proofs.push(at_ty.along(x, v, h).forward(st, body, g));
        }
    }
    if ats.is_empty() {
        return None;
    }
    if let Some(i) = first_same(k, st, l, goal, &ats) {
        return Some(proofs[i]);
    }
    let falsity = konst(st, "False");
    let p = proofs[first_same(k, st, l, falsity, &ats)?];
    if goal != falsity && entry_inconsistent(k, st, l) {
        return None;
    }
    Some(tm!(st, ["False.elim" @[0] goal p]))
}

/// The conjuncts of `t`, proved from `p`, each with its proof.
fn split_and(st: &mut Store, p: Tm, t: Tm, out: &mut Vec<(Tm, Tm)>) {
    if let Some([a, b]) = args_of(st, t, "And") {
        let left = tm!(st, ["And.left" a b p]);
        split_and(st, left, a, out);
        let right = tm!(st, ["And.right" a b p]);
        split_and(st, right, b, out);
    } else {
        out.push((p, t));
    }
}

/// The fact `f`, proved by `g`, at the constructor's value `v` of each
/// variable `x` whose model it reads that a fact `x = v` of `known` gives
/// (`logic.match.refine`: the substitution is `forward` along `x = v`):
/// the arm's value read into what a call's `gives` stated of its result.
/// `None` if it reads none.
fn case_value_of(st: &mut Store, known: &Facts, mut g: Tm, mut f: Tm) -> Option<(Tm, Tm)> {
    let mut changed = false;
    for &(h, b) in known {
        let Some((at_ty, x, v)) = super::term::equation(st, b) else {
            continue;
        };
        if !matches!(st.tm_view(x), View::Var { .. })
            || !constructor_headed(st, v)
            || occurs(st, x, v)
            || !model_of_var(st, f, x)
        {
            continue;
        }
        let (Some(body), Some(at)) = (abstract_term(st, f, x, 1), rewrite_term(st, f, x, v)) else {
            continue;
        };
        g = at_ty.along(x, v, h).forward(st, body, g);
        f = at;
        changed = true;
    }
    changed.then_some((g, f))
}

/// Whether `t` reads the model of the variable `x`, `M[x]`: what a fact
/// about a value the program matched on states (a call's `gives`).
fn model_of_var(st: &Store, t: Tm, x: Tm) -> bool {
    let mut found = false;
    each(st, t, value_parts, &mut |t| {
        found |= modeled(st, t) == Some(x);
        found
    });
    found
}

/// An equality between records entails the equality of corresponding
/// fields (logic.hole.fact), and one between sequences that of their
/// elements, and so of their lengths. Restrict substitution to those
/// projections. In particular a second, bare occurrence must not travel
/// with a field.
fn only_projected(k: &c::kernel::Kernel<'_>, st: &Store, t: Tm, goal: Tm) -> bool {
    // Logical records project with a one-constructor recursor.
    // The arm must simply select a field, not compute a result.
    let projection = |f: Tm, args: &[Tm]| {
        let View::Const { name, levels } = st.tm_view(f) else {
            return false;
        };
        let (rec, levels) = (st.name(name), st.items(levels));
        // the elements of a sequence's snapshot, without the proof beside
        // them
        if let ("PSigma.fst", &[elements, bound]) = (rec, args) {
            return head_const(st, elements) == Some("List")
                && !occurs(st, t, elements)
                && !occurs(st, t, bound);
        }
        let Some((name, _)) = eliminator(rec, levels, 1) else {
            return false;
        };
        let Some(ind) = k.inductive(name) else {
            return false;
        };
        let params = ind.params as usize;
        if ind.ctors.len() != 1
            || args.len() != params + 2
            || args.iter().any(|a| occurs(st, t, *a))
        {
            return false;
        }
        let mut arm = args[params + 1];
        let mut fields = 0;
        while let View::Lam { body, .. } = st.tm_view(arm) {
            fields += 1;
            arm = body;
        }
        matches!(st.tm_view(arm), View::Bound { i } if i < fields)
    };
    /// Whether each `t` in `u` is read by a `projection`, given as what is
    /// applied to `t`.
    fn only(
        st: &Store,
        (u, t): (Tm, Tm),
        projection: &dyn Fn(Tm, &[Tm]) -> bool,
        seen: &mut FxMap<Tm, ()>,
    ) -> bool {
        if u != t && seen.insert(u, ()).is_some() {
            return true;
        }
        match st.tm_view(u) {
            // A path reads each intermediate field, too. Stop at the
            // first non-field so an enclosing computation cannot hide a
            // second use of the whole record. The motive is type checked
            // before transport, including through dependent fields.
            View::Field { t: mut base, .. } if u != t => {
                while base != t {
                    let View::Field { t: parent, .. } = st.tm_view(base) else {
                        return !occurs(st, t, base);
                    };
                    base = parent;
                }
                true
            }
            View::App { f, args } if u != t => {
                let args = st.args_items(args);
                // a field that is a function may be applied at once
                let (read, rest) = match args.iter().position(|a| *a == t) {
                    Some(at) => (projection(f, &args[..at]), &args[at + 1..]),
                    None => (only(st, (f, t), projection, seen), &args[..]),
                };
                read && (rest.iter()).all(|a| only(st, (*a, t), projection, seen))
            }
            _ => !occurs(st, t, u),
        }
    }
    only(st, (goal, t), &projection, &mut FxMap::default())
}

/// Distinguish a pattern from an arbitrary constant application. In
/// particular, knowing x = f(y) never opens f or installs a rewrite.
pub(super) fn case_pattern(k: &c::kernel::Kernel<'_>, st: &Store, v: Tm) -> bool {
    if matches!(
        st.tm_view(v),
        View::Record { .. } | View::Variant { .. } | View::Nat { .. }
    ) {
        return true;
    }
    let Some((name, _, args)) = spine(st, v) else {
        return false;
    };
    match name {
        "Bool.true" | "Bool.false" | "Nat.zero" => args.is_empty(),
        "Nat.succ" | "Int.ofNat" | "Int.negSucc" => args.len() == 1,
        _ => k.constructor(name).is_some(),
    }
}

/// A struct or variant value, or a constant applied to terms.
fn constructor_headed(st: &Store, v: Tm) -> bool {
    matches!(
        st.tm_view(head(st, v)),
        View::Const { .. } | View::Record { .. } | View::Variant { .. }
    )
}

/// A goal that converts to `True`.
fn trivial(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let truth = prop(konst(st, "True"));
    k.conv(st, l, &prop(goal), &truth)
        .then(|| konst(st, "True.intro"))
}

/// What `find` proves with the facts `opened` ([`opened_matches`]) in scope.
fn with_opened(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    opened: Vec<(String, Tm, Tm)>,
    find: impl FnOnce(&mut Store, &[(String, c::LogicalTy)]) -> Option<Tm>,
) -> Option<Tm> {
    if opened.is_empty() {
        return None;
    }
    let mut inner = l.to_vec();
    inner.extend(opened.iter().map(|(x, f, _)| (x.clone(), prop(*f))));
    let p = find(st, &inner)?;
    lets(st, p, &opened)
}

/// The facts of `l` that match on a known value, each as its arm: name,
/// proposition and proof. None where some are open already.
fn opened_matches(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(String, Tm, Tm)> {
    let mut opened = Vec::new();
    if l.iter().any(|(x, _)| x.contains("$open.")) {
        return opened;
    }
    // the values the enclosing cases matched (`self` is `V(a0, a1)`)
    let eqs = case_values(k, st, l);
    let mut moves = Moves::new(st, None, &eqs, Moved::default());
    for (x, a) in l {
        let Some(p) = prop_of(a).filter(|p| is_elimination(st, *p)) else {
            continue;
        };
        let x = mk::var(st, x);
        let (p, pf, _) = moves.fact(st, p, x, 0);
        let mut t = p;
        while is_elimination(st, t)
            && let Some(r) = reduce_head(k, st, l, t)
        {
            t = r;
        }
        // a snapshot's payload, read off the pair it is written as
        let t = pair_parts(st, t, &mut FxMap::default());
        // a match left stuck on its value does not compute
        if (t != p || pf != x) && !is_elimination(st, t) {
            opened.push((format!("$open.{}", opened.len()), t, pf));
        }
    }
    opened
}

/// `t` with each `PSigma.fst`/`PSigma.snd` of a written pair read as the
/// part it projects (iota on the pair; conversion agrees).
fn pair_parts(st: &mut Store, t: Tm, memo: &mut FxMap<Tm, Tm>) -> Tm {
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let mut r = match st.tm_view(t) {
        View::App { f, args } => {
            let f = pair_parts(st, f, memo);
            let args = st.args_items(args).into_iter();
            let args: TmIds = args.map(|a| pair_parts(st, a, memo)).collect();
            mk::apps(st, f, args)
        }
        View::Pi { domain, body } => {
            let (domain, body) = (pair_parts(st, domain, memo), pair_parts(st, body, memo));
            mk::pi(st, domain, body)
        }
        View::Lam { domain, body } => {
            let (domain, body) = (pair_parts(st, domain, memo), pair_parts(st, body, memo));
            mk::lam(st, domain, body)
        }
        _ => t,
    };
    let (f, args) = mk::spine(st, r);
    if let Some(second) = match mk::as_const(st, f) {
        Some("PSigma.fst") => Some(false),
        Some("PSigma.snd") => Some(true),
        _ => None,
    } && let [_, _, m, rest @ ..] = &args[..]
        && let Some([_, _, x, y]) = args_of(st, *m, "PSigma.mk")
    {
        // a part that is a function may be applied at once
        r = mk::apps(st, if second { y } else { x }, rest.iter().copied());
    }
    memo.insert(t, r);
    r
}

/// `Eq.refl.{1} Bool b`, the certificate that a decider returned `b`.
pub(super) fn decided_as(st: &mut Store, b: bool) -> Tm {
    let b = bool_const(st, b);
    tm!(st, ["Eq.refl" @[1] ["Bool"] b])
}

/// `logic.prove.procedure`: the caller supplies the proposition after
/// explicit rewrites. Computation uses no local facts or proof search.
/// Core still checks the final proof after filling the current-value slots.
pub(super) fn by_compute(k: &c::kernel::Kernel<'_>, st: &mut Store, goal: Tm) -> Option<Tm> {
    compute_branch(st, goal, &mut |st, claim, proof| {
        has_type(k, st, &[], proof, &prop(claim))
    })
}

/// The proof of `goal` that evaluation gives, by its parts. `verify` says
/// whether a term proves a closed part.
fn compute_branch(
    st: &mut Store,
    goal: Tm,
    verify: &mut impl FnMut(&mut Store, Tm, Tm) -> bool,
) -> Option<Tm> {
    // During elaboration, parameters can still be de Bruijn indices.
    // Ordinary search sees them only after opening those binders.
    if !has_loose(st, goal)
        && closed(st, goal)
        && let Some(t) = compute(st, goal)
    {
        return verify(st, goal, t).then_some(t);
    }
    let (head, levels, args) = spine(st, goal)?;
    match (head, &args[..]) {
        ("Eq", &[ty, x, y]) => same_site(st, x, y).then(|| {
            let refl = mk::c(st, "Eq.refl", &levels);
            tm!(st, [refl ty x])
        }),
        ("Nat.le", &[x, y]) => same_site(st, x, y).then(|| tm!(st, ["Nat.le.refl" x])),
        ("And", &[p, q]) => {
            let hp = compute_branch(st, p, verify)?;
            let hq = compute_branch(st, q, verify)?;
            Some(tm!(st, ["And.intro" p q hp hq]))
        }
        ("Or", &[p, q]) => {
            if let Some(left) = compute_branch(st, p, verify) {
                return Some(tm!(st, ["Or.inl" p q left]));
            }
            let right = compute_branch(st, q, verify)?;
            Some(tm!(st, ["Or.inr" p q right]))
        }
        _ => None,
    }
}

/// Each occurrence of a read has a different fill slot. Within one
/// statement reads of the same local observe the same version.
pub(super) fn same_site(st: &mut Store, a: Tm, b: Tm) -> bool {
    a == b || by_place(st, a) == by_place(st, b)
}

/// The last fact of the scope that states `goal`, word for word.
fn by_a_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    super::readings::reading(k, st, l, |read, st| {
        read.stating(goal).map(|x| mk::var(st, x))
    })
}

/// The proof of a closed goal that its deciders compute.
fn by_computation(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    if !closed(st, goal) {
        return None;
    }
    // The length of an array is known: a decider that computed it would
    // count the elements.
    if let Some(known) = AtLengths::of_closed(k, st, l, goal) {
        let p = by_computation(k, st, l, known.goal)?;
        let p = known.back(st, p);
        return has_type(k, st, l, p, &prop(goal)).then_some(p);
    }
    // `compute` proposes the decider's proof whatever the decider returns
    let t = compute(st, goal)?;
    has_type(k, st, l, t, &prop(goal)).then_some(t)
}

/// The proof of a goal by cases on a value, as `matches!` writes one (with a
/// `let` for the value), where the scope has the value and its case says
/// `True`.
fn by_the_case(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let (head, _) = mk::spine(st, goal);
    let by_cases = matches!(st.tm_view(head), View::Cases { .. } | View::LetE { .. })
        || mk::as_const(st, head).is_some_and(|h| h.ends_with(".rec"));
    if !by_cases {
        return None;
    }
    let said = k.whnf(st, l, &goal)?;
    let proof = match spine(st, said)? {
        ("True", ..) => konst(st, "True.intro"),
        // as `True` is written in the logic of `bool`
        ("Eq", _, args) if is_const(st, args[0], "Bool") => compute(st, said)?,
        _ => return None,
    };
    has_type(k, st, l, proof, &prop(goal)).then_some(proof)
}

/// A proof of the closed proposition `goal` by its deciders, when the
/// prelude has one for its form: `True`, `And`, a comparison
/// ([`deciders::of`]), the value of a `bool`, and the negation of a
/// comparison, by the decider's `refute` lemma at `false`.
fn compute(st: &mut Store, goal: Tm) -> Option<Tm> {
    if let Some(p) = negation(st, goal) {
        let decider = deciders::of(st, p)?;
        let certificate = decided_as(st, false);
        return Some(decider.refute(st, certificate));
    }
    if let Some(decider) = deciders::of(st, goal) {
        let certificate = decided_as(st, true);
        return Some(decider.sound(st, certificate));
    }
    let (head, _, args) = spine(st, goal)?;
    match (head, &args[..]) {
        ("True", []) => Some(konst(st, "True.intro")),
        ("Eq", &[ty, _, value]) if is_const(st, ty, "Bool") => {
            Some(tm!(st, ["Eq.refl" @[1] ty value]))
        }
        ("And", &[p, q]) => {
            let (hp, hq) = (compute(st, p)?, compute(st, q)?);
            Some(tm!(st, ["And.intro" p q hp hq]))
        }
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
    /// The goal, with no further fact taken apart.
    GoalOnly,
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
        goal: Tm,
    ) -> Option<Tm> {
        if let Ask::Goal = self {
            return solve_with_new(k, st, l, inner, goal);
        }
        let mut inner = inner.to_vec();
        inner.push((TESTED.into(), prop(konst(st, "Nat"))));
        if let Ask::GoalOnly = self {
            return solve_with_new(k, st, l, &inner, goal);
        }
        let falsity = konst(st, "False");
        let p = solve_with_new(k, st, l, &inner, falsity)?;
        if goal != falsity && entry_inconsistent(k, st, l) {
            return None;
        }
        Some(tm!(st, ["False.elim" @[0] goal p]))
    }
}

/// How a fact that has two sides is used.
#[derive(Clone, Copy)]
enum Use {
    /// By the side that is left where the other facts rule one out.
    SideLeft,
    /// By cases, which a hole does not do: only to tell the programmer that
    /// they would prove the goal ([`split_needed`]). No further fact is
    /// taken apart in either.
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
    mut case: impl FnMut(&mut Store, bool, Ask) -> Option<Tm>,
) -> Taken<(Tm, Tm)> {
    if let Use::EachSide = sides {
        let no = case(st, false, Ask::GoalOnly)?;
        return Some(Some((no, case(st, true, Ask::GoalOnly)?)));
    }
    if let Some(no) = case(st, false, Ask::Contradiction) {
        return Some(case(st, true, Ask::Goal).map(|yes| (no, yes)));
    }
    let yes = case(st, true, Ask::Contradiction)?;
    Some(case(st, false, Ask::Goal).map(|no| (no, yes)))
}

/// `l` without the fact `h` where it is a hypothesis. A part of one stays:
/// the other parts are facts too.
fn without(st: &mut Store, l: &[(String, c::LogicalTy)], h: Tm) -> Vec<(String, c::LogicalTy)> {
    match mk::as_var(st, h).map(str::to_owned) {
        Some(x) => without_facts(st, l, |y| y == x),
        None => l.to_vec(),
    }
}

/// Whether `l` has a branch `fun e: d = v => P` of a logical `if`, which
/// [`cases`] leaves there: the condition's value and `P` under it.
fn taken(st: &mut Store, l: &[(String, c::LogicalTy)], branch: Tm) -> bool {
    let View::Lam { domain, body } = st.tm_view(branch) else {
        return false;
    };
    l.windows(2).any(|pair| {
        let [(x, condition), (_, fact)] = pair else {
            return false;
        };
        prop_of(condition) == Some(domain) && {
            let x = mk::var(st, x);
            prop_of(fact) == Some(instantiate(st, body, x))
        }
    })
}

/// The goal from one of the facts `chosen` that is a logical `if`
/// (`logic.if`), one of whose branches the other facts, all of them in
/// `known`, rule out (`logic.hole.ruled-out`): the fact
/// `h : Bool.rec M F T c (refl c)` (the `if` on the decider `c`, each
/// branch under the decision) gives, in each case of `c`, that branch's
/// proposition and the decision, in place of `h`.
fn cases(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    chosen: &Facts,
    known: &Facts,
    sides: Use,
) -> Taken<Tm> {
    for &(h, b) in chosen {
        if bool_rec(st, b).is_none() {
            continue;
        }
        // the fact at the values the program matched its results on
        let (fact, b) = case_value_of(st, known, h, b).unwrap_or((h, b));
        let Some([m, f, t, d, e]) = bool_rec(st, b) else {
            continue;
        };
        if [f, t].into_iter().any(|branch| taken(st, l, branch)) {
            continue;
        }
        let rest = without(st, l, h);
        // The case of `d` at `b`, from its branch `fun e: d = b => P`.
        let branch = |st: &mut Store, value: bool, ask: Ask| -> Option<Tm> {
            let View::Lam { domain, body } = st.tm_view(if value { t } else { f }) else {
                return None;
            };
            let n = fresh(l, &["$case", "$fact"]);
            let (x, y) = (format!("$case{n}"), format!("$fact{n}"));
            let decision = mk::var(st, &x);
            let fact = instantiate(st, body, decision);
            let mut inner = rest.clone();
            inner.push((x.clone(), prop(domain)));
            inner.push((y.clone(), prop(fact)));
            // each field of an equation of the case between values of one
            // constructor, which the facts after it may need
            let mut fact_parts = vec![];
            let proof = mk::var(st, &y);
            split_and(st, proof, fact, &mut fact_parts);
            // only an equation with a constructor written on one side
            fact_parts.retain(|(_, t)| {
                eq_parts(st, *t)
                    .is_some_and(|[_, a, b]| constructor_headed(st, a) || constructor_headed(st, b))
            });
            let fields = injections_of(k, st, &inner, &fact_parts);
            let names: Vec<String> = (0..fields.len()).map(|i| format!("{y}.{i}")).collect();
            for (z, (_, q)) in names.iter().zip(&fields) {
                inner.push((z.clone(), prop(*q)));
            }
            let p = ask.answer(k, st, l, &inner, goal)?;
            let p = apply_facts(st, p, &names, &fields)?;
            let p = bind_var(st, p, &y)?;
            let p = mk::lam(st, fact, p);
            let p = bind_var(st, p, &x)?;
            Some(mk::lam(st, domain, p))
        };
        let Some(found) = ruled_out(st, sides, branch) else {
            continue;
        };
        let Some((no, yes)) = found else {
            return Some(None);
        };
        // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e -> goal`
        let motive = {
            let at = shift(st, d, 1);
            let [m, f, t] = [m, f, t].map(|t| shift(st, t, 2));
            let goal = shift(st, goal, 3);
            tm!(st, [fun ["Bool"] [pi ["Eq" @[1] ["Bool"] at {0}]
                [pi ["Bool.rec" @[1] m f t {1} {0}] goal]]])
        };
        return Some(Some(tm!(st, ["Bool.rec" @[0] motive no yes d e fact])));
    }
    None
}

/// The goal from one of the facts `chosen` that is a disjunction,
/// `h : P || Q`, one of whose sides
/// the other facts rule out (`logic.hole.ruled-out`): from the other side
/// in place of `h` (`Or.elim`). A disjunction one of whose sides is already
/// in scope is left alone: that side adds nothing, and a disjunction
/// derived again from it (forward from the facts the case keeps) would be
/// taken apart again without end.
fn or_cases(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    chosen: &Facts,
    sides: Use,
) -> Taken<Tm> {
    for &(either, u) in chosen.iter().rev() {
        let Some([p, q]) = args_of(st, u, "Or") else {
            continue;
        };
        let rest = without(st, l, either);
        if [p, q]
            .into_iter()
            .any(|side| fact_t(k, st, &rest, side).is_some())
        {
            continue;
        }
        let case = |st: &mut Store, second: bool, ask: Ask| -> Option<Tm> {
            let side = if second { q } else { p };
            let h = format!("$side{}", fresh(l, &["$side"]));
            let mut inner = rest.clone();
            inner.push((h.clone(), prop(side)));
            let proof = ask.answer(k, st, l, &inner, goal)?;
            let proof = bind_var(st, proof, &h)?;
            Some(mk::lam(st, side, proof))
        };
        let Some(found) = ruled_out(st, sides, case) else {
            continue;
        };
        return Some(found.map(|(left, right)| tm!(st, ["Or.elim" p q goal either left right])));
    }
    None
}

/// The fact whose two cases would each prove the goal, where a hole fails
/// for that reason: a hole does not try two cases (`logic.hole.ruled-out`).
fn split_needed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let known = facts(k, st, l);
    let split = known.iter().find(|&fact| {
        let one = std::slice::from_ref(fact);
        cases(k, st, l, goal, one, &known, Use::EachSide).is_some()
            || or_cases(k, st, l, goal, one, Use::EachSide).is_some()
    });
    split.map(|(h, _)| *h)
}

/// What the program can write where the facts contradict each other
/// (`logic.unreachable.logic`).
const IMPOSSIBLE: &str = "the facts here contradict each other, so this case can't happen; write `unreachable(_)` for it";

/// What the program can write where [`split_needed`] finds `fact`.
/// `names` has the program's name of each local that goes by another here.
fn split_advice(st: &Store, fact: Tm, names: &[(String, String)]) -> String {
    let named =
        mk::as_var(st, fact).and_then(|x| match names.iter().find(|(local, _)| local == x) {
            Some((_, name)) => Some(name.as_str()),
            None => (!x.contains('$')).then_some(x),
        });
    let fact = named.map_or("a fact in scope".to_owned(), |x| format!("the fact `{x}`"));
    format!(
        "it holds in each case of {fact}, but `_` does not try two cases; \
         write an `if` on the condition of that fact, or a `match` on it where it is \
         a `||`, with the proof in each branch"
    )
}

/// The `Bool` atoms of `t`, the terms its connectives join, each once.
fn bool_atoms(st: &Store, t: Tm, out: &mut Vec<Tm>) {
    let operands = |st: &Store, t: Tm| match spine(st, t) {
        Some(("Bool.not" | "Bool.and" | "Bool.or" | "Bool.xor", _, args)) => args,
        _ => TmIds::new(),
    };
    each(st, t, operands, &mut |t| {
        let connective = matches!(
            head_const(st, t),
            Some("Bool.not" | "Bool.and" | "Bool.or" | "Bool.xor" | "Bool.true" | "Bool.false")
        );
        if !connective && !out.contains(&t) {
            out.push(t);
        }
        false
    });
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
    goal: Tm,
    known: &Facts,
) -> Taken<Tm> {
    // `X = Y` on `Bool`: a fact of the connectives over atoms, which each
    // case of an atom carries at its value
    let connective_fact = |st: &Store, u: Tm| {
        eq_parts(st, u).and_then(|[ty, x, y]| is_const(st, ty, "Bool").then_some((x, y)))
    };
    // A `bool` equation splits on its own atoms; a disjunction on the
    // atoms of a `bool` fact, whose cases each decide one side.
    let mut found = vec![];
    let disjunction = args_of::<2>(st, goal, "Or").is_some();
    if disjunction {
        for (_, u) in known {
            if let Some((x, v)) = connective_fact(st, *u)
                && bool_value(st, v).is_some()
            {
                bool_atoms(st, x, &mut found);
            }
        }
    } else {
        let (x, y) = connective_fact(st, goal)?;
        bool_atoms(st, x, &mut found);
        bool_atoms(st, y, &mut found);
    }
    // the atoms each connective fact is over
    let over: Vec<Vec<Tm>> = known
        .iter()
        .map(|(_, u)| {
            let mut atoms = vec![];
            if let Some((x, y)) = connective_fact(st, *u) {
                bool_atoms(st, x, &mut atoms);
                bool_atoms(st, y, &mut atoms);
            }
            atoms
        })
        .collect();
    found.retain(|&b| {
        let yes = bool_eq(st, b, true);
        let decides = |u: Tm| {
            connective_fact(st, u).is_some_and(|(x, y)| {
                x == b && bool_value(st, y).is_some() || y == b && bool_value(st, x).is_some()
            })
        };
        !known.iter().any(|(_, u)| decides(*u))
            && (disjunction
                || known
                    .iter()
                    .zip(&over)
                    .any(|((_, u), atoms)| occurs(st, yes, *u) || atoms.contains(&b)))
    });
    // For a disjunction, the facts that mention `b` are taken along at its
    // value, so `a || c` reads `c` alone; for an equation, the connective
    // facts over it, which then compute.
    found.into_iter().find_map(|b| {
        let carried = known
            .iter()
            .zip(&over)
            .filter(|((_, u), atoms)| {
                if disjunction {
                    occurs(st, b, *u)
                } else {
                    atoms.contains(&b)
                }
            })
            .map(|(fact, _)| *fact)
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
    goal: Tm,
    b: Tm,
    carried: Vec<(Tm, Tm)>,
) -> Taken<Tm> {
    // at `b`'s value, with the connectives whose operands are then all
    // constants computed (the kernel's conversion unfolds them)
    let at = |st: &mut Store, u: Tm, v: Tm| -> Option<Tm> {
        let u = rewrite_term(st, u, b, v)?;
        Some(fold_bool(st, u, &mut FxMap::default()))
    };
    // `b = v`, `F1[v]`, ..: the hypotheses of the case at `v`
    let premises = |st: &mut Store, v: Tm| -> Option<Vec<Tm>> {
        let mut ps = vec![tm!(st, ["Eq" @[1] ["Bool"] b v])];
        for (_, u) in &carried {
            ps.push(at(st, *u, v)?);
        }
        Some(ps)
    };
    let n = fresh(l, &["$split"]);
    let names: Vec<String> = (0..=carried.len())
        .map(|i| format!("$split{n}.{i}"))
        .collect();
    let branch = |st: &mut Store, v: bool, ask: Ask| -> Option<Tm> {
        let v = bool_const(st, v);
        let ps = premises(st, v)?;
        let mut inner = l.to_vec();
        for (x, p) in names.iter().zip(&ps) {
            inner.push((x.clone(), prop(*p)));
        }
        let goal = at(st, goal, v)?;
        let p = ask.answer(k, st, l, &inner, goal)?;
        // none of the hypotheses names another
        let p = under(st, p, &names)?;
        let ps: Vec<Tm> = (0..).zip(ps).map(|(i, p)| shift(st, p, i)).collect();
        Some(lams(st, &ps, p))
    };
    let Some((no, yes)) = ruled_out(st, Use::SideLeft, branch)? else {
        return Some(None);
    };
    // `fun x: Bool => b = x -> F1[x] -> .. -> goal`
    let motive = {
        let x = format!("$split{n}.x");
        let v = mk::var(st, &x);
        let ps = premises(st, v)?;
        let goal = at(st, goal, v)?;
        let last = ps.len() as u32;
        let mut body = shift(st, goal, last);
        for (i, p) in (0..last).zip(ps).rev() {
            let p = shift(st, p, i);
            body = mk::pi(st, p, body);
        }
        let body = bind_var(st, body, &x)?;
        tm!(st, [fun ["Bool"] body])
    };
    let split = tm!(st, ["Bool.rec" @[0] motive no yes b ["Eq.refl" @[1] ["Bool"] b]]);
    Some(Some(mk::apps(st, split, carried.iter().map(|(h, _)| *h))))
}

/// `t` with each `Bool.not`, `Bool.and`, `Bool.or` and `Bool.xor` whose
/// operands are constants replaced by its value, innermost first.
fn fold_bool(st: &mut Store, t: Tm, memo: &mut FxMap<Tm, Tm>) -> Tm {
    let View::App { f, args } = st.tm_view(t) else {
        return t;
    };
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let args = st.args_items(args).into_iter();
    let args: TmIds = args.map(|a| fold_bool(st, a, memo)).collect();
    let made = mk::apps(st, f, args);
    let value = spine(st, made).and_then(|(op, _, args)| {
        let values: Option<Vec<bool>> = args.iter().map(|a| bool_value(st, *a)).collect();
        match (op, &values?[..]) {
            ("Bool.not", [x]) => Some(!x),
            ("Bool.and", [x, y]) => Some(*x && *y),
            ("Bool.or", [x, y]) => Some(*x || *y),
            ("Bool.xor", [x, y]) => Some(x != y),
            _ => None,
        }
    });
    let r = value.map_or(made, |b| bool_const(st, b));
    memo.insert(t, r);
    r
}

/// A value whose head reduction (no unfolding) is a constructor of an
/// inductive type of the program, at its parameters and fields.
pub(super) struct CtorValue<'p> {
    pub(super) ind: &'p proverb_core::proof_kernel::Inductive,
    pub(super) ctor: usize,
    pub(super) levels: Vec<u32>,
    pub(super) params: Vec<Tm>,
    pub(super) fields: Vec<Tm>,
    /// the fields as written, where the value was written as this
    /// constructor applied: what an equation of a field states
    pub(super) written: Option<Vec<Tm>>,
}

impl<'p> CtorValue<'p> {
    /// `t`, where it is written as a constructor applied.
    pub(super) fn written(k: &c::kernel::Kernel<'p>, st: &Store, t: Tm) -> Option<Self> {
        let (name, levels, args) = spine(st, t)?;
        let (ind, ctor) = k.constructor(name)?;
        let params = ind.params as usize;
        if args.len() < params || levels.len() != ind.level_params as usize {
            return None;
        }
        let (params, fields) = args.split_at(params);
        Some(CtorValue {
            ind,
            ctor,
            levels,
            params: params.to_vec(),
            fields: fields.to_vec(),
            written: Some(fields.to_vec()),
        })
    }

    fn of(
        k: &c::kernel::Kernel<'p>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        as_written: Tm,
    ) -> Option<Self> {
        let t = reduce_head(k, st, l, as_written).unwrap_or(as_written);
        let (name, levels, args) = spine(st, t)?;
        let (ind, ctor) = k.constructor(name)?;
        let n = ind.params as usize;
        if args.len() < n || levels.len() != ind.level_params as usize {
            return None;
        }
        let written = spine(st, as_written)
            .filter(|(w, us, wargs)| *w == name && *us == levels && wargs.len() == args.len())
            .map(|(_, _, wargs)| wargs[n..].to_vec());
        let memo = &mut FxMap::default();
        let fields = args[n..].iter().map(|a| reduced(k, st, l, *a, memo));
        let fields = fields.collect();
        Some(CtorValue {
            ind,
            ctor,
            levels,
            params: args[..n].to_vec(),
            fields,
            written,
        })
    }

    /// The constructor `j`'s field types at the parameters, each under the
    /// fields before it, and for how many of them its case has an induction
    /// hypothesis, if it has `hypotheses`; `None` then for a field that has
    /// the type inside another.
    pub(super) fn telescope(
        &self,
        st: &mut Store,
        j: usize,
        hypotheses: bool,
    ) -> Option<(Vec<Tm>, usize)> {
        let declared = c::tree::embed(&self.ind.ctors[j].r#type);
        let t = c::tree::id(st, &declared);
        let mut t = c::instantiate_levels(st, t, &self.levels)?;
        // Count recursive fields on the declaration. Substituting first
        // would make the parameter of Option<Option<T>> look recursive.
        let mut declared = t;
        for _ in &self.params {
            declared = pi(st, declared)?.1;
        }
        let mut recursive = 0;
        let me = mk::c(st, &self.ind.name, &self.levels);
        while hypotheses && let Some((domain, body)) = pi(st, declared) {
            if head_const(st, domain) == Some(&self.ind.name) {
                recursive += 1;
            } else if occurs(st, me, domain) {
                return None;
            }
            declared = body;
        }
        for a in &self.params {
            let (_, body) = pi(st, t)?;
            t = instantiate(st, body, *a);
        }
        let mut fields = vec![];
        while let Some((domain, body)) = pi(st, t) {
            fields.push(domain);
            t = body;
        }
        Some((fields, recursive))
    }

    /// `fun z _ => T.rec params (fun _ => Prop) minors z` under the two
    /// binders of [`Along::forward`]'s motive: a proposition about `z` by
    /// its constructor, `at(j, fields)` for constructor `j`'s fields (bound
    /// variables, the last field innermost) and `True` for the others
    /// when `only` names one.
    pub(super) fn by_cases(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        at: impl Fn(&mut Store, usize, usize) -> Tm,
        only: Option<usize>,
    ) -> Option<Tm> {
        let sort = mk::sort(st, 0);
        let by = c::snaps::Eliminator::for_cases(k.types(), self.ind);
        let mut minors = vec![];
        for j in 0..self.ind.ctors.len() {
            let (mut fields, recursive) = self.telescope(st, j, by.hypotheses())?;
            let body = match only {
                Some(o) if o != j => konst(st, "True"),
                _ => {
                    // under the fields and the recursive hypotheses
                    let stated = at(st, j, fields.len());
                    shift(st, stated, recursive as u32)
                }
            };
            fields.resize(fields.len() + recursive, sort);
            minors.push(lams(st, &fields, body));
        }
        let name = mk::c(st, &self.ind.name, &self.levels);
        let self_ty = mk::apps(st, name, self.params.iter().copied());
        let motive = mk::lam(st, self_ty, sort);
        let value = mk::bound(st, 1);
        let args = self.params.iter().copied().chain([motive]);
        let rec = by.at(st, &self.ind.name, &self.levels, 1);
        Some(mk::apps(st, rec, args.chain(minors).chain([value])))
    }
}

/// `t` with the parts of each application reduced before its head (no unfolding):
/// a field of a value read back from its encoding (`PSigma.fst (..)`).
fn reduced(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    memo: &mut FxMap<Tm, Tm>,
) -> Tm {
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    // Recurse on the original syntax only. Reducing an open arithmetic
    // expression may expose one successor per unit of a machine bound.
    // Descending into the new argument would materialize the whole chain.
    let parts = match st.tm_view(t) {
        View::App { f, args } => {
            let f = reduced(k, st, l, f, memo);
            let args = st.args_items(args).into_iter();
            let args: TmIds = args.map(|a| reduced(k, st, l, a, memo)).collect();
            mk::apps(st, f, args)
        }
        _ => t,
    };
    let r = reduce_head(k, st, l, parts).unwrap_or(parts);
    memo.insert(t, r);
    r
}

/// The equations among the facts `known` of type `Eq ty x y` whose sides
/// are constructor values of one inductive type.
fn constructor_equations_of<'p>(
    k: &c::kernel::Kernel<'p>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(Along, CtorValue<'p>, CtorValue<'p>)> {
    let mut out = vec![];
    for &(h, b) in known {
        let Some((level @ 1.., [ty, t, v])) = eq_at(st, b) else {
            continue;
        };
        if let Some(x) = CtorValue::of(k, st, l, t)
            && let Some(y) = CtorValue::of(k, st, l, v)
            && std::ptr::eq(x.ind, y.ind)
        {
            out.push((Along { level, ty, t, v, h }, x, y));
        }
    }
    out
}

/// `False` from an equation in scope between two different constructors
/// of one inductive type (after head reduction, no unfolding): along it,
/// `T.rec` at `fun _ => Prop` with `True` at the left constructor and
/// `False` at every other turns `True.intro` into a proof of `False`.
pub(super) fn constructors_differ(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    if !is_const(st, goal, "False") {
        return None;
    }
    // Apply the shared negative tag proof to this case equation.
    for &(h, b) in known {
        let Some([ty, x, y]) = eq_parts(st, b) else {
            continue;
        };
        let Some((s, v, _)) = variant(st, y) else {
            continue;
        };
        let Some(tags) = variants(k, st, s) else {
            continue;
        };
        let motive = excluded_tag(st, s, &tags, v);
        let prop = instantiate(st, motive, h);
        let prop = instantiate(st, prop, x);
        if let Some(&(proof, _)) = known.iter().find(|(_, p)| *p == prop) {
            return Some(Along::new(ty, x, y, h).forward(st, motive, proof));
        }
    }
    if let Some(p) = variants_differ(k, st, known) {
        return Some(p);
    }
    for (e, x, y) in constructor_equations_of(k, st, l, known) {
        if x.ctor == y.ctor {
            continue;
        }
        let left = x.ctor;
        let at = |st: &mut Store, j, _| konst(st, if j == left { "True" } else { "False" });
        let Some(motive) = x.by_cases(k, st, at, None) else {
            continue;
        };
        let intro = konst(st, "True.intro");
        return Some(e.forward(st, motive, intro));
    }
    None
}

/// On an unmoved enum a case equation proves the absence of each
/// other tag. The proposition is independent of the payload names, so
/// paths with different actual tags can pass the same fact to a join.
pub(super) fn exclusions(k: &c::kernel::Kernel<'_>, st: &mut Store, h: Tm, b: Tm) -> Vec<(Tm, Tm)> {
    let Some([ty, x, y]) = eq_parts(st, b) else {
        return vec![];
    };
    let Some((s, actual, _)) = variant(st, y) else {
        return vec![];
    };
    let Some(tags) = variants(k, st, s) else {
        return vec![];
    };
    let mut facts = vec![];
    for (excluded, _) in &tags {
        if *excluded == actual {
            continue;
        }
        let motive = excluded_tag(st, s, &tags, *excluded);
        let intro = konst(st, "True.intro");
        let proof = Along::new(ty, x, y, h).transport(st, motive, intro);
        let prop = instantiate(st, motive, h);
        facts.push((instantiate(st, prop, x), proof));
    }
    facts
}

fn excluded_tag(st: &mut Store, s: c::Shape, tags: &[(Sym, Vec<Tm>)], excluded: Sym) -> Tm {
    let arms: Vec<_> = tags
        .iter()
        .map(|(v, fields)| {
            let body = konst(st, if *v == excluded { "False" } else { "True" });
            lams(st, fields, body)
        })
        .collect();
    let snap = mk::shape_ty(st, s);
    let prop = mk::sort(st, 0);
    let family = mk::lam(st, snap, prop);
    let value = mk::bound(st, 1);
    mk::cases(st, s, value, family, 1, &arms)
}

/// `False` from an equation of two written variants of one enum snapshot
/// that differ at some variant, `V(..)` against `W(..)` or, through equal
/// variants, inside a payload (`Item(Ready(..)) = Item(Later(..))`): the
/// decision whether a value has the left side's variants down to that
/// point, `cases` into `Bool` (as `Kernel::is_variant` states one), is
/// `true` at the left side, so also at the right, where it computes
/// `false`; the prelude's `Bool.eq_false.ne` refutes the two.
fn variants_differ(k: &c::kernel::Kernel<'_>, st: &mut Store, known: &Facts) -> Option<Tm> {
    for &(h, b) in known {
        let Some(e) = Along::of(st, h, b) else {
            continue;
        };
        if let Some(p) = refute_variants(k, st, e) {
            return Some(p);
        }
    }
    // The test and the move bind the same payload under different names.
    // Transport the tested field's tag along the payload equation before
    // comparing it with the tag found when taking the field by value.
    let mut tags = vec![];
    for &(h, fact) in known {
        if let Some(f) = Along::of(st, h, fact)
            && matches!(st.tm_view(f.t), View::Field { .. })
            && let Some((_, tag, _)) = variant(st, f.v)
        {
            tags.push((tag, f, fact));
        }
    }
    if tags.len() < 2 {
        return None;
    }
    for &(h, fact) in known {
        let Some(equation) = Along::of(st, h, fact) else {
            continue;
        };
        for e in payload_equations(k, st, equation) {
            for &(tag, tested, prop) in &tags {
                let Some(other) = rewrite_term(st, tested.t, e.t, e.v) else {
                    continue;
                };
                let Some(&(_, moved, _)) = tags
                    .iter()
                    .find(|&&(v, f, _)| other == f.t && v != tag && f.ty == tested.ty)
                else {
                    continue;
                };
                let body = abstract_term(st, prop, e.t, 1)?;
                let at_other = e.forward(st, body, tested.h);
                let at = At {
                    ty: tested.ty,
                    level: tested.level,
                };
                let equality = {
                    let first = mk::bound(st, 1);
                    at.eq(st, first, moved.v)
                };
                let different = at
                    .along(other, tested.v, at_other)
                    .forward(st, equality, moved.h);
                return refute_variants(k, st, at.along(tested.v, moved.v, different));
            }
        }
    }
    None
}

fn refute_variants(k: &c::kernel::Kernel<'_>, st: &mut Store, eq: Along) -> Option<Tm> {
    let Along { t: x, v: y, .. } = eq;
    let value = mk::bound(st, 1);
    let decide = variant_decider(k, st, x, y, value)?;
    let at = bool_eq(st, decide, true);
    let refl = decided_as(st, true);
    let is_left = eq.forward(st, at, refl);
    let decided = variant_decider(k, st, x, y, y)?;
    let not_left = decided_as(st, false);
    Some(tm!(st, ["Bool.eq_false.ne" decided not_left is_left]))
}

/// For written variants `x` and `y` that differ at a variant, the `Bool`
/// decision at `z` whether `z` has `x`'s variants along the way to that
/// point: `true` at `x`, `false` at `y`. `None` where no such point is
/// written out.
fn variant_decider(k: &c::kernel::Kernel<'_>, st: &mut Store, x: Tm, y: Tm, z: Tm) -> Option<Tm> {
    let ((s, left, xs), (_, right, ys)) = (variant(st, x)?, variant(st, y)?);
    let (left, same_variant) = (left, left == right);
    let variants = variants(k, st, s)?;
    // under the payload's binders, the decision for the component that
    // differs; `true` alone where the variants already differ
    let inner = if same_variant {
        xs.iter().zip(&ys).enumerate().find_map(|(i, (a, b))| {
            // equal components differ nowhere
            if a == b {
                return None;
            }
            let component = mk::bound(st, (xs.len() - 1 - i) as u32);
            variant_decider(k, st, *a, *b, component)
        })?
    } else {
        bool_const(st, true)
    };
    let arms: Vec<Tm> = variants
        .iter()
        .map(|(w, fields)| {
            let body = if *w == left {
                inner
            } else {
                bool_const(st, false)
            };
            lams(st, fields, body)
        })
        .collect();
    let to_bool = {
        let snap = mk::shape_ty(st, s);
        tm!(st, [fun snap ["Bool"]])
    };
    Some(mk::cases(st, s, z, to_bool, 1, &arms))
}

/// The field equations of the equations in scope between values of one
/// constructor, each with its proof: field `i` of `C xs = C ys` is
/// `xs_i = ys_i`, along the equation from `Eq.refl xs_i` at the motive
/// that is `xs_i = z_i` at `C`'s fields `z` (and `True` elsewhere).
pub(super) fn injections_of(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(Tm, Tm)> {
    let mut out = vec![];
    for (e, x, y) in constructor_equations_of(k, st, l, known) {
        if x.ctor != y.ctor {
            continue;
        }
        let Some((tys, _)) = x.telescope(st, x.ctor, false) else {
            continue;
        };
        for (i, &fty) in tys.iter().enumerate() {
            let (xi, yi) = (x.fields[i], y.fields[i]);
            // a field type that depends on earlier fields is left alone
            if xi == yi || has_loose(st, fty) {
                continue;
            }
            // A large constructor may mix small and large fields.
            let u = if e.level == 1 {
                1
            } else {
                let Some((_, u)) = k.known_type_of(st, l, &xi) else {
                    continue;
                };
                u
            };
            // under the fields (field i is bound k - 1 - i) and
            // the motive's two binders
            let at = |st: &mut Store, _, k: usize| {
                let field = (k - 1 - i) as u32;
                tm!(st, ["Eq" @[u] fty xi {field}])
            };
            let Some(motive) = x.by_cases(k, st, at, Some(x.ctor)) else {
                continue;
            };
            let refl = tm!(st, ["Eq.refl" @[u] fty xi]);
            // stated at the fields as written where they were, so that the
            // equation meets the other facts about them: a written value's
            // head is the constructor already, so its written and reduced
            // fields differ only by `reduced`, and the kernel accepts the
            // proof by conversion
            let side = |v: &CtorValue<'_>, r: Tm| v.written.as_ref().map_or(r, |w| w[i]);
            let (a, b) = (side(&x, xi), side(&y, yi));
            let proof = e.forward(st, motive, refl);
            out.push((proof, tm!(st, ["Eq" @[u] fty a b])));
        }
    }
    out
}

/// `states` of `ys` from `proof`, which proves `states` of `xs`, and each
/// field's equation: `Eq.rec` along each field's proof in turn. `prove`
/// gives the equation of the field `i` that differs.
fn by_fields(
    st: &mut Store,
    mut proof: Tm,
    (xs, ys): (&[Tm], &[Tm]),
    states: &dyn Fn(&mut Store, &[Tm]) -> Tm,
    prove: &mut dyn FnMut(&mut Store, usize) -> Option<Along>,
) -> Option<Tm> {
    let mut state = xs.to_vec();
    for i in 0..xs.len() {
        if xs[i] == ys[i] {
            continue;
        }
        let e = prove(st, i)?;
        // the fields `ys_<i z xs_>i`
        state[i] = mk::bound(st, 1);
        let body = states(st, &state);
        proof = e.forward(st, body, proof);
        state[i] = ys[i];
    }
    Some(proof)
}

/// The logic fn `get` applied to all but the register it reads, as the goal
/// or a fact in scope writes it for registers of the type with `params`:
/// after these it takes evidence, which the search doesn't make.
fn read_of(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    get: &str,
    params: &[Tm],
) -> Option<Tm> {
    let stated = l.iter().rev().filter_map(|(_, b)| prop_of(b));
    for t in std::iter::once(goal).chain(stated) {
        let mut found = None;
        any(st, t, &mut |u| {
            if let View::App { f, .. } = st.tm_view(u)
                && !has_loose(st, f)
                && spine(st, u).is_some_and(|(name, _, args)| {
                    name == get && args.len() > params.len() && args.starts_with(params)
                })
            {
                found = Some(f);
            }
            found.is_some()
        });
        if found.is_some() {
            return found;
        }
    }
    None
}

/// `r = Set(e)` for a register or flag `r`, from proofs that `r` is `Set`
/// and that `r.get()` is `e` (`asm.reg.facts`), by the cases of `r`:
/// `Unset` contradicts the first, and `Set(a).get()` is `a`. The name only
/// selects a candidate: no other type has this step in a hole.
fn register_holds(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let [ty, r, set] = eq_parts(st, goal)?;
    let (name, _, params) = spine(st, ty)?;
    let (name, params) = (name.to_string(), params.to_vec());
    let union = name.strip_suffix(".model")?;
    if !union.starts_with("foundation::arch::") {
        return None;
    }
    let (rec, get) = (format!("{name}.rec"), format!("{union}::get"));
    let (made, _, args) = spine(st, set)?;
    if made != format!("{name}.Set") || args.len() != params.len() + 1 {
        return None;
    }
    let e = args[params.len()];
    // `set` without its last argument, the value
    let set = match st.tm_view(set) {
        View::App { f, args } => {
            let items = st.args_items(args);
            mk::apps(st, f, items[..items.len() - 1].iter().copied())
        }
        _ => return None,
    };
    let held = {
        let ind = k.inductive(&name)?;
        let [_, ctor] = &ind.ctors[..] else {
            return None;
        };
        let mut t = c::tree::id(st, &c::tree::embed(&ctor.r#type));
        for p in &params {
            let (_, body) = pi(st, t)?;
            t = instantiate(st, body, *p);
        }
        pi(st, t)?.0
    };
    // `matches!(x, Set(_))` and `x.get() = e` at a value `x`
    let is_set = |st: &mut Store, x: Tm| {
        let rec = mk::c(st, &rec, &[1]);
        let rec = mk::apps(st, rec, params.iter().copied());
        let prop = mk::sort(st, 0);
        tm!(st, [rec [fun ty prop] ["False"] [fun held ["True"]] x])
    };
    let get = read_of(st, l, goal, &get, &params)?;
    let reads = |st: &mut Store, x: Tm| tm!(st, ["Eq" @[1] held [get x] e]);
    let (is_set_r, reads_r) = (is_set(st, r), reads(st, r));
    let h = derive_t(k, st, l, is_set_r)?;
    let read = derive_t(k, st, l, reads_r)?;
    // `matches!(x, Set(_)) -> x.get() = e -> x = Set(e)`
    let motive = |st: &mut Store, x: Tm| {
        let (p, q) = (is_set(st, x), reads(st, x));
        tm!(st, [pi p [pi q ["Eq" @[1] ty x [set e]]]])
    };
    let (x, a) = ("$register", "$held");
    let unset = {
        let unset = konst(st, &format!("{}.Unset", rec.strip_suffix(".rec")?));
        let unset = mk::apps(st, unset, params.iter().copied());
        let (p, q) = (is_set(st, unset), reads(st, unset));
        tm!(st, [fun p [fun q ["False.elim" @[0] ["Eq" @[1] ty unset [set e]] {1}]]])
    };
    let is = {
        let a_var = mk::var(st, a);
        let at = mk::app(st, set, a_var);
        let (p, q) = (is_set(st, at), reads(st, at));
        let h = mk::bound(st, 0);
        let same = tm!(st, ["Eq" @[1] ty at [set {1}]]);
        let refl = tm!(st, ["Eq.refl" @[1] ty at]);
        let along = Along::new(held, a_var, e, h).forward(st, same, refl);
        let body = tm!(st, [fun p [fun q along]]);
        let body = bind_var(st, body, a)?;
        mk::lam(st, held, body)
    };
    let motive = {
        let x_var = mk::var(st, x);
        let body = motive(st, x_var);
        let body = bind_var(st, body, x)?;
        mk::lam(st, ty, body)
    };
    let rec = mk::c(st, &rec, &[0]);
    let by_cases = mk::apps(st, rec, params.iter().copied());
    Some(tm!(st, [by_cases motive unset is r h read]))
}

/// A record value written out (after head reduction): its shape and
/// field values.
fn record_value(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<(c::Shape, Vec<Tm>)> {
    // a tuple's model is the tuple of its components' models
    // (`core.model.tuple`, as the kernel reads it)
    if let View::Model { t: inner, r } = st.tm_view(t)
        && let View::ShapeTy { s } = st.tm_view(r)
        && let ShapeView::Record { name, fields } = st.shape_view(s)
        && st.name(name) == "()"
    {
        let fields = mk::parts_named(st, fields);
        let values = fields
            .iter()
            .map(|(f, fs)| {
                let field = mk::field(st, inner, f);
                let r = field_type(st, *fs);
                let m = mk::model(st, field, r);
                // as the facts state it: the model the kernel reads (a
                // type parameter's model function applied, say), with the
                // component written as a field again
                match (k.as_read(st, l, &m), k.as_read(st, l, &field)) {
                    (Some(r), Some(fr)) if !has_loose(st, r) => {
                        rewrite_term(st, r, fr, field).unwrap_or(m)
                    }
                    _ => m,
                }
            })
            .collect();
        return Some((s, values));
    }
    let t = reduce_head(k, st, l, t).unwrap_or(t);
    match st.tm_view(t) {
        View::Record { s, values } => Some((s, st.tms_items(values))),
        _ => None,
    }
}

/// The type of a record field of shape `s`.
fn field_type(st: &mut Store, s: c::Shape) -> Tm {
    match st.shape_view(s) {
        ShapeView::Scalar { r#type } | ShapeView::Proof { prop: r#type } => r#type,
        _ => mk::shape_ty(st, s),
    }
}

/// A field of a record shape.
struct RecordField {
    name: String,
    /// Under the binders of the fields before it, the nearest innermost.
    ty: Tm,
    proof: bool,
}

/// The `n` fields of a record shape.
fn record_fields_of(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    s: c::Shape,
    n: usize,
) -> Option<Vec<RecordField>> {
    let s = if let ShapeView::Named { name, args } = st.shape_view(s) {
        let d = k.types().snap(st.name(name))?;
        let args = st.tms_items(args);
        d.record_at(k, st, l, &args)?
    } else {
        s
    };
    let fields = k.types().fields_of(st, s)?;
    (fields.len() == n).then(|| {
        fields
            .into_iter()
            .map(|(name, s)| RecordField {
                name: st.name(name).to_string(),
                ty: field_type(st, s),
                proof: matches!(st.shape_view(s), ShapeView::Proof { .. }),
            })
            .collect()
    })
}

/// `x = R` for the record `R` of shape `s` whose data is `values`, for any
/// proofs its proof fields take: `forall ps, x = R { values, ps }`. The
/// values at proof fields are not read.
fn equals_record(
    st: &mut Store,
    level: u32,
    [ty, x]: [Tm; 2],
    (s, fields): (c::Shape, &[RecordField]),
    values: &[Tm],
) -> Tm {
    // the proofs' propositions, outermost first, and the fields' values
    // under the binders made so far
    let mut domains = vec![];
    let mut at: Vec<Tm> = vec![];
    for (field, value) in fields.iter().zip(values) {
        if !field.proof {
            let value = shift(st, *value, domains.len() as u32);
            at.push(value);
            continue;
        }
        let prop = (0..at.len()).rev().fold(field.ty, |prop, i| {
            let value = shift(st, at[i], i as u32);
            instantiate(st, prop, value)
        });
        domains.push(prop);
        for value in &mut at {
            *value = shift(st, *value, 1);
        }
        at.push(mk::bound(st, 0));
    }
    let binders = domains.len() as u32;
    let (ty, x) = (shift(st, ty, binders), shift(st, x, binders));
    let made = mk::record(st, s, &at);
    let body = tm!(st, ["Eq" @[level] ty x made]);
    domains
        .into_iter()
        .rev()
        .fold(body, |b, d| mk::pi(st, d, b))
}

/// `x = y` between two values of one record shape (a tuple's model, say)
/// from each field's equation: `Eq.rec` along each field's proof in turn
/// from `Eq.refl x`. Two proofs of one proposition are equal, so a proof field needs no equation:
/// the steps hold for any proof there, and the last one takes `y`'s.
fn same_record(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    let (level, [ty, x, y]) = eq_at(st, goal)?;
    let (s, xs) = record_value(k, st, l, x)?;
    let (sy, ys) = record_value(k, st, l, y)?;
    if s != sy || xs.len() != ys.len() || xs == ys {
        return None;
    }
    let fields = record_fields_of(k, st, l, s, xs.len())?;
    // `forall ps, x = x`, whose binders are those of the first step
    let states =
        |st: &mut Store, values: &[Tm]| equals_record(st, level, [ty, x], (s, &fields), values);
    let mut refl = tm!(st, ["Eq.refl" @[level] ty x]);
    let mut first = states(st, &xs);
    let mut proofs = vec![];
    while let View::Pi { domain, body } = st.tm_view(first) {
        proofs.push(domain);
        first = body;
    }
    refl = shift(st, refl, proofs.len() as u32);
    for domain in proofs.into_iter().rev() {
        refl = mk::lam(st, domain, refl);
    }
    let data: Vec<Tm> = (0..xs.len())
        .map(|i| if fields[i].proof { xs[i] } else { ys[i] })
        .collect();
    let same = by_fields(st, refl, (&xs, &data), &states, &mut |st, i| {
        let (ty, t, v) = (fields[i].ty, xs[i], ys[i]);
        // the type of one side is not the type of the other
        if has_loose(st, ty) {
            return None;
        }
        // each field by a fact as it stands, else by the whole search: its
        // facts are often halves of the components' `<==>` gives
        let level = k.type_of(st, l, &t)?.1;
        let eq = tm!(st, ["Eq" @[level] ty t v]);
        let h = match known.iter().find(|(_, fact)| *fact == eq) {
            Some(&(h, _)) => h,
            None => solve_t(k, st, l, eq)?,
        };
        Some(Along { level, ty, t, v, h })
    })?;
    let given = fields.iter().zip(ys).filter(|(f, _)| f.proof);
    Some(mk::apps(st, same, given.map(|(_, p)| p)))
}

/// The field equations of the equations in scope between values of one
/// record shape: field `f` of `x = y` is `x.f = y.f`, along the equation
/// from `Eq.refl x.f`.
fn record_fields_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
) -> Vec<(Tm, Tm)> {
    let mut out = vec![];
    for &(h, b) in known {
        let Some((at, x, y)) = super::term::equation(st, b) else {
            continue;
        };
        let Some((s, xs)) = record_value(k, st, l, x) else {
            continue;
        };
        let Some((sy, ys)) = record_value(k, st, l, y) else {
            continue;
        };
        if s != sy || xs.len() != ys.len() {
            continue;
        }
        let Some(fields) = record_fields_of(k, st, l, s, xs.len()) else {
            continue;
        };
        for (
            i,
            RecordField {
                name,
                ty: fty,
                proof,
            },
        ) in fields.into_iter().enumerate()
        {
            let (xi, yi) = (xs[i], ys[i]);
            if xi == yi || proof || has_loose(st, fty) {
                continue;
            }
            let field = {
                let value = mk::bound(st, 1);
                mk::field(st, value, &name)
            };
            // A tuple's level can be the maximum of independent field levels.
            let Some((_, level)) = k.known_type_of(st, l, &xi) else {
                continue;
            };
            let component = At { ty: fty, level };
            let body = component.eq(st, xi, field);
            let refl = component.refl(st, xi);
            let proof = at.along(x, y, h).forward(st, body, refl);
            out.push((proof, component.eq(st, xi, yi)));
        }
    }
    out
}

/// A side of an equation between values of one struct.
struct StructSide {
    value: Tm,
    /// `value` with a model function at its head applied.
    applied: Tm,
    /// The place or value whose model the side is, with its fields' names.
    model_of: Option<(Tm, Vec<String>)>,
}

impl StructSide {
    /// `value`, of the model type `model`.
    fn of(
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        value: Tm,
        model: &str,
    ) -> StructSide {
        let applied = beta_head(st, value);
        let model_of = if let View::Model { t: inner, .. } = st.tm_view(applied)
            && let Some(s) = place_shape(k, st, l, inner)
            && let ShapeView::Named { name, .. } = st.shape_view(s)
            && model.strip_suffix(".model") == Some(st.name(name))
            && let Some(fields) = k.types().fields_of(st, s)
        {
            let names = fields.into_iter().map(|(f, _)| st.name(f).to_string());
            Some((inner, names.collect()))
        } else {
            None
        };
        StructSide {
            value,
            applied,
            model_of,
        }
    }

    /// The field `f` takes from the side, as the facts state it: of a place,
    /// its own field.
    fn field(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        f: Tm,
    ) -> Tm {
        let read = mk::app(st, f, self.value);
        let mut read = reduce_head(k, st, l, read).unwrap_or(read);
        let Some((inner, fields)) = &self.model_of else {
            return read;
        };
        for name in fields {
            let field = mk::field(st, *inner, name);
            if let Some(as_read) = k.as_read(st, l, &field)
                && let Some(written) = rewrite_term(st, read, as_read, field)
            {
                read = written;
            }
        }
        read
    }
}

/// The equations of the fields that the goal or a fact reads of a side of an
/// equation in scope between two values of one struct: `x.f = y.f` from
/// `x = y`, where `x.f` or `y.f` occurs. Such a side may be unknown, as what
/// an accessor's contract says its place holds, where [`injections_of`]
/// needs both written out. A field that nothing reads adds no fact.
fn field_reads_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
    new: &[Tm],
) -> Vec<(Tm, Tm)> {
    let mut equations = vec![];
    for &(h, b) in known {
        if !new.iter().any(|&x| occurs(st, x, h)) {
            continue;
        }
        let Some((at, x, y)) = super::term::equation(st, b) else {
            continue;
        };
        let Some(model) = head_const(st, at.ty).map(str::to_string) else {
            continue;
        };
        let of = k.inductive(&model);
        if x == y || of.is_none_or(|i| i.ctors.len() != 1) {
            continue;
        }
        let sides = [x, y].map(|side| StructSide::of(k, st, l, side, &model));
        equations.push((h, at, sides, vec![]));
    }
    if equations.is_empty() {
        return vec![];
    }
    // what reads each: the function from the struct to the field
    let scope: Vec<Tm> = known.iter().map(|&(_, t)| t).chain([goal]).collect();
    let (mut of_calls, mut of_places) = (vec![], vec![]);
    each_of(st, &scope, value_parts, &mut |u| {
        match st.tm_view(u) {
            View::App { .. } => of_calls.extend(struct_read(st, u).map(|at| (u, at))),
            View::Field { t, f } => of_places.push((t, st.name(f).to_string())),
            _ => {}
        }
        false
    });
    for (_, source, [x, y], reads) in &mut equations {
        for &(call, at) in &of_calls {
            let (f, args) = mk::spine(st, call);
            if [&*x, &*y]
                .into_iter()
                .any(|side| args[at] == side.value || args[at] == side.applied)
            {
                reads.push(mk::apps(st, f, args[..at].iter().copied()));
            }
        }
        for (at, name) in &of_places {
            let position = [&*x, &*y].into_iter().find_map(|side| {
                let (inner, fields) = side.model_of.as_ref()?;
                let i = fields.iter().position(|f| f == name)?;
                (inner == at).then_some((i, fields.len()))
            });
            if let Some((i, n)) = position
                && let Some(f) = field_reader(k, st, l, source.ty, i, n)
            {
                reads.push(f);
            }
        }
    }
    // A field read of one side is read of the other, which another equation
    // may take further: what an object held before two calls, between them
    // and after them.
    let mut read_of: FxMap<Tm, Vec<Tm>> = FxMap::default();
    loop {
        let mut grew = false;
        for (_, _, sides, reads) in &mut equations {
            let values = [sides[0].applied, sides[1].applied];
            for of in values {
                add_new(reads, read_of.get(&of).map_or(&[][..], |fs| fs));
            }
            for of in values {
                grew |= add_new(read_of.entry(of).or_default(), reads);
            }
        }
        if !grew {
            break;
        }
    }
    let mut out = vec![];
    for (h, source, [x, y], _) in equations {
        for f in read_of[&x.applied].clone() {
            let Some(field) = field_type_read(st, f) else {
                continue;
            };
            let at_x = mk::app(st, f, x.value);
            let value = mk::bound(st, 1);
            let read = mk::app(st, f, value);
            let body = field.eq(st, at_x, read);
            let refl = field.refl(st, at_x);
            let proof = source.along(x.value, y.value, h).forward(st, body, refl);
            let [a, b] = [&x, &y].map(|side| side.field(k, st, l, f));
            if a != b {
                out.push((proof, field.eq(st, a, b)));
            }
        }
    }
    out
}

/// Adds to `all` those of `more` it lacks, in order; whether there were any.
fn add_new(all: &mut Vec<Tm>, more: &[Tm]) -> bool {
    let had = all.len();
    for t in more {
        if !all.contains(t) {
            all.push(*t);
        }
    }
    all.len() > had
}

/// The shape of `t`, a variable or a field of one.
pub(super) fn place_shape(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<c::Shape> {
    match st.tm_view(t) {
        View::Var { x } => {
            let x = st.name(x);
            let (_, ty) = l.iter().rev().find(|(y, _)| y == x)?;
            match ty {
                c::LogicalTy::Snap { s } => Some(*s),
                _ => None,
            }
        }
        View::Field { t, f } => {
            let of = place_shape(k, st, l, t)?;
            let fields = k.types().fields_of(st, of)?;
            fields.into_iter().find(|(name, _)| *name == f).map(|p| p.1)
        }
        _ => None,
    }
}

/// The function that takes a value of the struct type `ty`, of `n` fields, to
/// its field `i`, as elaboration writes a field read (`project_field`).
/// `None` where the type of a field names another.
fn field_reader(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    ty: Tm,
    i: usize,
    n: usize,
) -> Option<Tm> {
    let (name, levels, args) = spine(st, ty)?;
    let ind = k.inductive(name)?;
    let value = CtorValue {
        ind,
        levels,
        ctor: 0,
        params: args.to_vec(),
        fields: vec![],
        written: None,
    };
    let (fields, _) = value.telescope(st, 0, false)?;
    if fields.len() != n || fields.iter().any(|f| has_loose(st, *f)) {
        return None;
    }
    let motive = mk::lam(st, ty, fields[i]);
    let mut case = mk::bound(st, (n - 1 - i) as u32);
    for f in fields.iter().rev() {
        case = mk::lam(st, *f, case);
    }
    let by = c::snaps::Eliminator::for_cases(k.types(), ind);
    let u = k.sort_of(st, l, &fields[i])?;
    let rec = by.at(st, &ind.name, &value.levels, u);
    Some(mk::apps(st, rec, args.into_iter().chain([motive, case])))
}

/// The argument of the call `t` that is a struct whose field it reads, which
/// is the one after a function of [`field_type_read`].
fn struct_read(st: &Store, t: Tm) -> Option<usize> {
    let (name, levels, args) = spine(st, t)?;
    (2..args.len()).find(|&at| field_type_of(st, name, &levels, &args[..at]).is_some())
}

/// The type of the field that `f` takes a struct to, where `f` is the
/// struct's recursor whose one case is that field, and the type names no
/// other field.
fn field_type_read(st: &Store, f: Tm) -> Option<At> {
    let (name, levels, args) = spine(st, f)?;
    field_type_of(st, name, &levels, &args)
}

/// [`field_type_read`] of the function `name` with the arguments `args`.
fn field_type_of(st: &Store, name: &str, levels: &[u32], args: &[Tm]) -> Option<At> {
    let [.., motive, case] = *args else {
        return None;
    };
    // The sort of the field being read.
    let (_, by) = c::snaps::Eliminator::read(name)?;
    let level = into(name, by, levels)?;
    if level == 0 || args.iter().any(|&a| has_loose(st, a)) {
        return None;
    }
    let View::Lam { body: ty, .. } = st.tm_view(motive) else {
        return None;
    };
    let (mut case, mut fields) = (case, 0);
    while let View::Lam { body, .. } = st.tm_view(case) {
        (case, fields) = (body, fields + 1);
    }
    let field = matches!(st.tm_view(case), View::Bound { i } if i < fields);
    (field && !has_loose(st, ty)).then_some(At { ty, level })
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
) -> Option<Tm> {
    let compares = |st: &mut Store, t: Tm| closed(st, t) && deciders::of(st, t).is_some();
    for &(h, u) in known {
        // A negation may have already introduced its premise. A false
        // range flag then refutes that hypothesis directly.
        if layout_range(st, u) {
            let proof = tm!(st, ["Bool.decides.differ" ["False"] h]);
            let no = konst(st, "False");
            if has_type(k, st, l, proof, &prop(no)) {
                return Some(proof);
            }
        }
        let (h, p) = if let Some((domain, q)) = implication(st, u) {
            if !compares(st, q) {
                continue;
            }
            let Some(a) = premise_fact(k, st, l, domain, known) else {
                continue;
            };
            (mk::app(st, h, a), q)
        } else if compares(st, u) {
            (h, u)
        } else {
            continue;
        };
        let not = tm!(st, [pi p ["False"]]);
        if let Some(r) = by_computation(k, st, l, not) {
            return Some(mk::app(st, r, h));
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
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    let falsity = konst(st, "False");
    // directly, so that this step, tried at every goal, never searches
    if goal == falsity {
        return false_fact(k, st, l, known).or_else(|| refuted(k, st, l, known));
    }
    let any = |st: &mut Store| {
        false_fact(k, st, l, known)
            .or_else(|| decided_both_ways(k, st, l, true, known))
            .or_else(|| constructors_differ(k, st, l, falsity, known))
            .or_else(|| refuted(k, st, l, known))
    };
    let p = follows(k, st, l, |read| &mut read.falsity, any)?;
    if entry_inconsistent(k, st, l) {
        return None;
    }
    Some(tm!(st, ["False.elim" @[0] goal p]))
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
) -> Option<Tm> {
    known
        .iter()
        .find(|(_, t)| is_const(st, *t, "False") || reduces_to_false(k, st, l, *t))
        .map(|(p, _)| *p)
}

/// Whether `t`, its `let`s read through, is a `match` on a known value
/// whose arm there is `False` (iota, unfolding no definition).
fn reduces_to_false(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> bool {
    let t = zeta_head(st, t);
    is_elimination(st, t) && reduce_head(k, st, l, t).is_some_and(|r| is_const(st, r, "False"))
}

/// Any goal from facts `n : P -> False` and `p : P` both in scope (the
/// negation of a comparison its decider refuted, and the comparison).
fn absurd(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    let denied = |st: &mut Store| {
        known.iter().find_map(|&(n, b)| {
            let p = negation(st, b)?;
            let proof = premise_fact(k, st, l, p, known)?;
            Some(mk::app(st, n, proof))
        })
    };
    let falsity = follows(k, st, l, |read| &mut read.absurd, denied)?;
    if is_const(st, goal, "False") {
        return Some(falsity);
    }
    if entry_inconsistent(k, st, l) {
        return None;
    }
    Some(tm!(st, ["False.elim" @[0] goal falsity]))
}

/// The goal from the facts read at the constructors that the context fixes:
/// all of them ([`known_values_read`]), else one ([`read_one_fact`]).
fn read_known_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    known_values_read(k, st, l, goal).or_else(|| read_one_fact(k, st, l, goal))
}

/// Read a fact at a constructor already fixed by the context. This
/// fallback never introduces a branch or guesses a constructor.
fn read_one_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    // a fact that opens with a definition (a match on a value it names)
    // is read with it
    // a proof bound by a `let` (`let full = h;`) is a fact as well
    let props: Vec<(Tm, Tm)> = l
        .iter()
        .filter(|(_, b)| match b {
            c::LogicalTy::Ty { .. } => true,
            c::LogicalTy::Defined { r#type, .. } => matches!(**r#type, c::LogicalTy::Ty { .. }),
            _ => false,
        })
        .filter_map(|(x, b)| {
            let t = prop_of(b)?;
            Some((mk::var(st, x), zeta_head(st, t)))
        })
        .collect();
    known_snapshots(k, st, l, goal, &props).or_else(|| returned_match(k, st, l, goal, &props))
}

/// A written match may be on a call result. For example, replace gives
/// M[result] = M[old]. Transport just the match predicate on M[old]
/// across that one equation. No equality closure or recursive search.
fn returned_match(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    props: &Facts,
) -> Option<Tm> {
    let selector = eq_parts(st, goal).and_then(|[_, tag, b]| match st.tm_view(tag) {
        View::Cases { t, .. } if bool_value(st, b) == Some(true) => Some(t),
        _ => None,
    });
    let known = facts(k, st, l);
    let wanted = prop(goal);
    let stated = selector.and_then(|t| stated_part(k, st, l, t, props.iter().chain(&known)));
    let (selector, goal) = match stated.and_then(|t| Some((t, tag_of(st, goal, t)?))) {
        Some((t, goal)) => (Some(t), goal),
        None => (selector, goal),
    };
    let tags = selector.map_or_else(Vec::new, |t| written_tags(k, st, l, t, &known));
    // a fact in a conjunction, too
    let parts = known.iter().filter(|part| !props.contains(part));
    for &(proof, fact) in props.iter().chain(&tags).chain(parts) {
        let Some((.., args)) = elimination(st, fact, 1) else {
            continue;
        };
        // A generic enum maps its payloads with explicit cases. The
        // resulting certificate is checked against the original goal.
        let Some((model, t)) = args.last().and_then(|m| Some((*m, modeled(st, *m)?))) else {
            continue;
        };
        if selector == Some(t)
            && let Some(p) = tag_certificate(k, st, l, goal, fact, proof)
            && has_type(k, st, l, p, &wanted)
        {
            return Some(p);
        }
        for &(h, eq) in &known {
            let Some(e) = Along::of(st, h, eq) else {
                continue;
            };
            let Along {
                t: left, v: right, ..
            } = e;
            let new = beta_head(st, left);
            let Some(result) = modeled(st, new) else {
                continue;
            };
            let old = beta_head(st, right);
            if !same(k, st, l, old, model) || new == model {
                continue;
            }
            let moved = rewrite_term(st, fact, model, new)?;
            let body = abstract_term(st, fact, model, 1)?;
            let p = e.transport(st, body, proof);
            if selector == Some(result)
                && let Some(q) = tag_certificate(k, st, l, goal, moved, p)
                && has_type(k, st, l, q, &wanted)
            {
                return Some(q);
            }
            if let Some((q, _)) = known_values(st, &known, p, moved)
                && has_type(k, st, l, q, &wanted)
            {
                return Some(q);
            }
        }
    }
    None
}

/// The function that a part of a value is read by, and the fields taken of
/// what it gives, outermost first: `List.get` and `s` for `a[i].s`.
fn read_by(st: &Store, mut t: Tm) -> Option<(String, Vec<Sym>)> {
    let mut fields = vec![];
    while let View::Field { t: of, f } = st.tm_view(t) {
        fields.push(f);
        t = of;
    }
    let (name, ..) = spine(st, t)?;
    Some((name.to_string(), fields))
}

/// How a fact writes the part `t` of a value that it is about, where it
/// writes it in another way: in a fact, the index of `a[0]` is a number, and
/// in Core it is an integer constant with that model. The proof that an index
/// is in bounds may differ, too.
fn stated_part<'f>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    facts: impl Iterator<Item = &'f (Tm, Tm)>,
) -> Option<Tm> {
    let read = read_by(st, t)?;
    let mut others = vec![];
    for &(_, fact) in facts {
        let about = match eq_parts(st, fact) {
            Some([_, x, y]) => vec![x, y],
            None => (elimination(st, fact, 1))
                .and_then(|(.., args)| args.last().copied())
                .into_iter()
                .collect(),
        };
        for u in about.into_iter().filter_map(|m| modeled(st, m)) {
            if u == t {
                return None;
            }
            if !others.contains(&u) && read_by(st, u).as_ref() == Some(&read) {
                others.push(u);
            }
        }
    }
    let i = first_same(k, st, l, t, &others)?;
    Some(others[i])
}

/// The test `goal` of a value's tag, as a test of `t`.
fn tag_of(st: &mut Store, goal: Tm, t: Tm) -> Option<Tm> {
    let [_, tag, _] = eq_parts(st, goal)?;
    let View::Cases { s, r, u, arms, .. } = st.tm_view(tag) else {
        return None;
    };
    let tag = st.tm(View::Cases { s, t, r, u, arms });
    Some(bool_eq(st, tag, true))
}

/// A source union match selects one variant using a proof of its tag.
/// Core's tag test `goal` of a snapshot from a `fact` that matches on its
/// model. No arm is searched: at the variant the test accepts, the test
/// computes to `true = true`; at any other, the fact must compute to `False`
/// (`matches!`) or to the test itself (a `match` into `bool`). The kernel
/// checks the certificate, so that the fact really excludes those variants.
fn tag_certificate(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    fact: Tm,
    proof: Tm,
) -> Option<Tm> {
    let (_, _, args) = spine(st, goal)?;
    let View::Cases { s, t, arms, .. } = st.tm_view(*args.get(1)?) else {
        return None;
    };
    // the fact and the goal about any value of the shape
    let (from, to) = (
        abstract_term(st, fact, t, 0)?,
        abstract_term(st, goal, t, 1)?,
    );
    let family = {
        let snap = mk::shape_ty(st, s);
        tm!(st, [fun snap [pi from to]])
    };
    let arms = st.tms_items(arms);
    let arms = variants(k, st, s)?
        .into_iter()
        .zip(arms)
        .map(|((variant, fields), mut arm)| {
            for _ in &fields {
                let View::Lam { body, .. } = st.tm_view(arm) else {
                    return None;
                };
                arm = body;
            }
            let accepted = bool_value(st, arm)?;
            let variant = st.name(variant).to_string();
            let values: Vec<Tm> = (0..fields.len() as u32)
                .rev()
                .map(|i| mk::bound(st, i))
                .collect();
            let value = mk::variant(st, s, &variant, &values);
            let given = instantiate(st, from, value);
            let tested = bool_eq(st, arm, true);
            let shown = if accepted {
                let refl = decided_as(st, true);
                tm!(st, [fun given refl])
            } else {
                // the fact read at a payload of new names
                let mut scope = l.to_vec();
                let names: Vec<Tm> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, field)| {
                        let x = format!("$payload{i}");
                        scope.push((x.clone(), prop(*field)));
                        mk::var(st, &x)
                    })
                    .collect();
                let named = mk::variant(st, s, &variant, &names);
                let at_names = instantiate(st, from, named);
                let read = computed_values(k, st, &scope, at_names);
                if is_const(st, read, "False") {
                    tm!(st, [fun given ["False.elim" @[0] tested {0}]])
                } else {
                    tm!(st, [fun tested {0}])
                }
            };
            Some(lams(st, &fields, shown))
        })
        .collect::<Option<Vec<_>>>()?;
    let tag = mk::cases(st, s, t, family, 0, &arms);
    Some(mk::app(st, tag, proof))
}

/// Which constructor the model of `selected` has, by an equation in scope
/// between it and a written one: each as a `match` that is `True` there and
/// `False` elsewhere, with its proof.
fn written_tags(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    selected: Tm,
    known: &Facts,
) -> Vec<(Tm, Tm)> {
    let mut out = vec![];
    for &(h, b) in known {
        let Some(e) = Along::of(st, h, b) else {
            continue;
        };
        let Along { t: x, v: y, .. } = e;
        // the equation from the written value to the model
        let e = if modeled(st, y) == Some(selected) {
            e
        } else if modeled(st, x) == Some(selected) {
            e.back(st)
        } else {
            continue;
        };
        let Some(written) = CtorValue::of(k, st, l, e.t) else {
            continue;
        };
        let ctor = written.ctor;
        let at = |st: &mut Store, j, _| konst(st, if j == ctor { "True" } else { "False" });
        let Some(motive) = written.by_cases(k, st, at, None) else {
            continue;
        };
        let intro = konst(st, "True.intro");
        let proof = e.forward(st, motive, intro);
        // the motive is under the value and its equation
        let fact = instantiate(st, motive, h);
        out.push((proof, instantiate(st, fact, e.v)));
    }
    out
}

/// `t` with each model and case analysis of a value written out computed
/// (its head reduced): what a fact at a variant says of it.
fn computed_values(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Tm {
    computed(k, st, l, t, &mut Scoped::default())
}

/// [`computed_values`], each term's answer kept in `memo`.
fn computed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    memo: &mut Scoped<Tm, Tm>,
) -> Tm {
    if let Some(r) = memo.get(t) {
        return r;
    }
    let read = beta_head(st, t);
    let mut r = zeta_head(st, read);
    if let Some(v) = modeled(st, r) {
        if matches!(st.tm_view(v), View::Variant { .. } | View::Record { .. })
            && let Some(arm) = reduce_head(k, st, l, r)
            && arm != r
        {
            r = computed(k, st, l, arm, memo);
        }
    } else if let View::App { f, args } = st.tm_view(r) {
        let f = computed(k, st, l, f, memo);
        let args = st.args_items(args).into_iter();
        let args: TmIds = args.map(|a| computed(k, st, l, a, memo)).collect();
        let made = mk::apps(st, f, args);
        r = beta_head(st, made);
        // a projection or match of what is now a value written out
        // computes too
        let eliminates = spine(st, r).is_some_and(|(h, _, args)| {
            (h == "PSigma.fst" || h == "PSigma.snd" || c::snaps::eliminates(h).is_some())
                && match Eliminator::named(k, st, h) {
                    Some(by) => args.get(by.of()),
                    None => args.last(),
                }
                .is_some_and(|v| constructor_headed(st, *v))
        });
        if eliminates
            && let Some(arm) = arm_at(k, st, l, r)
            && arm != r
        {
            r = computed(k, st, l, arm, memo);
        }
    }
    memo.insert(l.len(), t, r);
    r
}

/// `t`, a match or projection of a value written out, one step on: the
/// match's arm as it is written, where the kernel's own reduction would
/// also open the models of the other values the arm names.
fn arm_at(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    super::linear::projected(k, st, t).or_else(|| reduce_head(k, st, l, t))
}

/// `let x := v; b` at its head as `b[v]`, the definitions it opens with
/// read in.
fn zeta_head(st: &mut Store, mut t: Tm) -> Tm {
    while let View::LetE { value, body, .. } = st.tm_view(t) {
        t = instantiate(st, body, value);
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
    goal: Tm,
) -> Option<Tm> {
    let defs = definitions(k, st, l);
    let goal = goal.subst(st, &defs);
    let (read, at) = read_at_known(k, st, l, goal)?;
    // as it is written, before what is read of it
    let known = facts(k, st, l);
    let stands = reflexivity(k, st, l, goal).or_else(|| fact_from(k, st, l, goal, &known));
    if stands.is_some() {
        return stands;
    }
    let p = solve_new(k, st, l, read.scope(), &prop(at), &mut None)?;
    read.prove(st, p)
}

/// A scope read at the values that it fixes, each reading from the one before
/// it, until one adds nothing. It is the same for every goal ([`follows`]).
pub(super) struct Known {
    /// The equations that fix the values.
    eqs: Vec<Along>,
    rounds: Vec<Round>,
}

/// One reading of a scope.
struct Round {
    /// along how many of the equations
    eqs: usize,
    scope: Vec<(String, c::LogicalTy)>,
    /// what it adds: name, proposition and proof
    facts: Vec<(String, Tm, Tm)>,
}

impl Known {
    fn of(k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[(String, c::LogicalTy)]) -> Known {
        let mut eqs = known_constructors(k, st, l, 0, &[]);
        let mut rounds: Vec<Round> = vec![];
        let mut read = (0, 0);
        for n in 0..MATCH_ROUNDS {
            let from = rounds.last().map_or(l, |r| &r.scope);
            let along = Eqs { all: &eqs, read };
            let prefix = format!("$known{n}:");
            let facts = scope_along(k, st, from, along, &prefix, computed_at_known);
            if facts.is_empty() {
                break;
            }
            let scope = with_read(from, &facts);
            // What this read states is still to be read: it may open a value
            // that was known before. Only that can fix one that was not.
            read = (from.len(), eqs.len());
            let more = known_constructors(k, st, &scope, from.len(), &eqs);
            let along = eqs.len();
            eqs.extend(more);
            rounds.push(Round {
                eqs: along,
                scope,
                facts,
            });
        }
        Known { eqs, rounds }
    }
}

/// How a goal was read at the values its scope fixes ([`read_at_known`]).
struct AtKnown<'a> {
    l: &'a [(String, c::LogicalTy)],
    known: Rc<Known>,
    /// By reading, the equations the goal moved along ([`moved_goal`]).
    back: Vec<Vec<(Along, Tm)>>,
}

impl AtKnown<'_> {
    /// The scope with all that was read.
    fn scope(&self) -> &[(String, c::LogicalTy)] {
        self.known.rounds.last().map_or(self.l, |r| &r.scope)
    }

    /// The proof of the goal as it was, from `p`, its proof as read.
    fn prove(self, st: &mut Store, mut p: Tm) -> Option<Tm> {
        for (n, back) in self.back.into_iter().enumerate().rev() {
            p = moved_back(st, back, p);
            if let Some(round) = self.known.rounds.get(n) {
                p = lets(st, p, &round.facts)?;
            }
        }
        Some(p)
    }
}

/// The scope `l` and `goal` read at the values that `l` fixes, with the goal
/// as read. `None` where nothing is to be read.
fn read_at_known<'a>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &'a [(String, c::LogicalTy)],
    mut goal: Tm,
) -> Option<(AtKnown<'a>, Tm)> {
    let known = follows(
        k,
        st,
        l,
        |read| &mut read.known,
        |st| Rc::new(Known::of(k, st, l)),
    );
    let mut back = vec![];
    for n in 0..MATCH_ROUNDS {
        let round = known.rounds.get(n);
        let eqs = round.map_or(known.eqs.len(), |r| r.eqs);
        let (at, moved) = moved_goal(st, goal, &known.eqs[..eqs]);
        if round.is_none() && moved.is_empty() {
            break;
        }
        goal = at;
        back.push(moved);
    }
    (!back.is_empty()).then_some((AtKnown { l, known, back }, goal))
}

/// [`solve_grown`] where a new fact may fix a value: one search, with the
/// scope and the goal read at the values that are known.
fn solve_with_new(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    inner: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let Some((read, at)) = read_at_known(k, st, inner, goal) else {
        return solve_grown(k, st, l, inner, goal);
    };
    let p = solve_grown(k, st, l, read.scope(), at)?;
    read.prove(st, p)
}

/// The values the facts in scope fix to a constructor by sameness, each as
/// the equation `t = C(..)` with `t` a variable or the model of a run-time
/// place, written either way round. One equation per value, the last in
/// scope. Left out are the facts that the first `from` entries of the scope
/// state, and the values that `before` fixes.
fn known_constructors(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    from: usize,
    before: &[Along],
) -> Vec<Along> {
    let mut out: Vec<Along> = vec![];
    for (h, b) in facts_after(k, st, l, from) {
        let Some((at, x, y)) = super::term::equation(st, b) else {
            continue;
        };
        // a run-time constant's model is a projection of the value written out
        let [x, y] = [x, y].map(|v| super::linear::projected(k, st, v).unwrap_or(v));
        let e = at.along(x, y, h);
        let e = if named_value(st, x) && case_pattern(k, st, y) {
            e
        } else if named_value(st, y) && case_pattern(k, st, x) {
            e.back(st)
        } else {
            continue;
        };
        if occurs(st, e.t, e.v)
            || before.iter().chain(&out).any(|o| {
                o.t == e.t
                    || modeled(st, e.t).is_some()
                        && modeled(st, o.t) == modeled(st, e.t)
                        && same(k, st, l, o.t, e.t)
            })
        {
            continue;
        }
        out.push(e);
    }
    out
}

/// Whether `t` is a variable, or the model of a run-time place. That of an
/// integer is the number it holds, its first component, and that of a
/// `bool` or a `char` is the place's snapshot itself.
fn named_value(st: &Store, t: Tm) -> bool {
    fn number(st: &Store, t: Tm) -> Option<Tm> {
        let [ty, _, of] = args_of(st, t, "PSigma.fst")?;
        (is_const(st, ty, "Nat") || is_const(st, ty, "Int")).then_some(of)
    }
    let place = modeled(st, t).or_else(|| number(st, t)).unwrap_or(t);
    snapshot_place(st, place).is_some()
}

/// The fact `g : f`, a match on a value that equations of `known` fix,
/// at that value and computed to its arm: its proof and proposition.
/// `None` if `f` is no match or does not compute.
fn read_match(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &Facts,
    (mut g, mut f): (Tm, Tm),
) -> Option<(Tm, Tm)> {
    elimination(st, f, 1)?;
    let mut moved = false;
    // each round reads one more known value, then computes
    for _ in 0..MATCH_ROUNDS {
        let read = known_values(st, known, g, f);
        let read_any = read.is_some();
        (g, f) = read.unwrap_or((g, f));
        match reduce_head(k, st, l, f) {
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

/// The goal from a fact that mentions a run-time value's snapshot `x` that
/// an equation in scope fixes to a value written out, `x = V(..)` (a
/// match's arm): the fact at `V(..)`, its models and case analyses of it
/// computed ([`computed_values`]), in place of the fact. The fact leaves
/// the scope, so each is read so once.
fn known_snapshots(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    props: &Facts,
) -> Option<Tm> {
    let is_field = |st: &Store, t: Tm| matches!(st.tm_view(t), View::Field { .. });
    let mut known = facts(k, st, l);
    known.retain(|(_, b)| {
        eq_at(st, *b).is_some_and(|(_, [_, at, v])| {
            matches!(st.tm_view(v), View::Variant { .. } | View::Record { .. })
                && snapshot_place(st, at).is_some_and(|x| {
                    is_field(st, at)
                        || matches!(c::kernel::lookup(l, x), Some(c::LogicalTy::Snap { .. }))
                })
        })
    });
    if known.is_empty() {
        return None;
    }
    for &(h, fact) in props.iter().rev() {
        let mut others = vec![];
        let reading = if known.iter().any(|(p, _)| *p == h) {
            // not the equations themselves, but
            // an equation on a field (`self.slot === Uninit`, an arm's) read
            // through the others on that field (`self.slot === Init(v)`)
            if !eq_at(st, fact).is_some_and(|(_, [_, at, _])| is_field(st, at)) {
                continue;
            }
            others.extend(known.iter().filter(|(p, _)| *p != h).copied());
            &others
        } else {
            &known
        };
        let Some((g, f)) = known_values(st, reading, h, fact) else {
            continue;
        };
        let f = computed_values(k, st, l, f);
        let n = fresh(l, &["$known"]);
        let from = mk::as_var(st, h).unwrap_or_default();
        let y = format!("$known{n}.{from}");
        let mut inner: Vec<_> = l
            .iter()
            .filter(|(x, _)| mk::as_var(st, h) != Some(x))
            .cloned()
            .collect();
        inner.push((y.clone(), prop(f)));
        let p = solve_new(k, st, l, &inner, &prop(goal), &mut None)?;
        return apply_facts(st, p, &[y], &[(g, f)]);
    }
    None
}

/// The fact `f`, proved by `g`, at the constructor's value `v` of each
/// variable `x` it mentions that a fact `x = v` of `known` gives, along
/// `x = v` ([`Along::forward`]); `None` if it mentions none.
fn known_values(st: &mut Store, known: &Facts, mut g: Tm, mut f: Tm) -> Option<(Tm, Tm)> {
    let mut changed = false;
    for &(h, b) in known {
        let Some(e) = Along::of(st, h, b) else {
            continue;
        };
        let Along { t: at, v, .. } = e;
        // a variable, or a field of one (`self.slot`, a match's arm on a
        // field of a snapshot)
        if snapshot_place(st, at).is_none()
            || !constructor_headed(st, v)
            || !occurs(st, at, f)
            || occurs(st, at, v)
        {
            continue;
        }
        let (Some(body), Some(here)) = (abstract_term(st, f, at, 1), rewrite_term(st, f, at, v))
        else {
            continue;
        };
        g = e.forward(st, body, g);
        f = here;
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
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    for &(p, f) in known {
        if !matches!(st.tm_view(p), View::Var { .. }) {
            continue;
        }
        let Some((proof, arm)) = read_match(k, st, l, known, (p, f)) else {
            continue;
        };
        let mut parts = Vec::new();
        split_fact(k, st, proof, arm, &mut parts);
        let props: Vec<Tm> = parts.iter().map(|(_, t)| *t).collect();
        if let Some(i) = first_same(k, st, l, goal, &props) {
            return Some(parts[i].0);
        }
    }
    None
}

/// The variable a place term reads: the variable itself, or the root of
/// a chain of fields of it (`self.grant.slot`).
fn snapshot_place(st: &Store, mut t: Tm) -> Option<&str> {
    while let View::Field { t: base, .. } = st.tm_view(t) {
        t = base;
    }
    mk::as_var(st, t)
}

#[cfg(test)]
mod comparison_tests {
    #[test]
    fn nested_shape_annotations_preserve_equal_concrete_fields_by_position() {
        use super::{AbstractSnapshots, FxMap, mk};
        let st = &mut c::new_store();
        let boolean = id(st, &konst("Bool"));
        let s = mk::var(st, "$some0");
        let t = mk::var(st, "$some1");
        for fields in [[s, boolean], [boolean, s], [s, t]] {
            let mut pair = |[left, right]: [Tm; 2]| {
                let left = mk::scalar(st, left);
                let right = mk::scalar(st, right);
                let shape = mk::record_shape(st, "()", &[("0".into(), left), ("1".into(), right)]);
                mk::shape_ty(st, shape)
            };
            let concrete = pair([boolean, boolean]);
            let public = pair(fields);
            let mut annotations = FxMap::default();
            AbstractSnapshots::annotations(st, concrete.0, public.0, &mut annotations);
            assert_eq!(annotations.get(&concrete), Some(&public));
            assert!(!annotations.contains_key(&boolean));
        }
    }

    use super::super::trees::prop;
    use super::*;
    use c::TmTree as T;
    use c::tree::apps;
    use c::tree::{and_prop, eq, id, lam, not_prop, var};
    use proverb_core::proof_kernel::{Ctor, Inductive, Term};
    use std::sync::Arc;

    fn konst(name: &str) -> T {
        c::tree::c(name, &[])
    }

    /// The search of a hole for `goal` in `l`.
    fn solve_new_scope(
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        goal: &c::LogicalTy,
    ) -> Option<Tm> {
        solve_whole(k, st, l, goal, &mut None)
    }

    /// Each level of such a goal was searched for more than once, in the scope
    /// as it was and in each that a step made from it. At this depth that
    /// would not end.
    #[test]
    fn an_unrepresented_type_inside_a_shared_shape_is_still_seen() {
        use c::check::Search;
        let st = &mut c::new_store();
        let f = mk::c(st, "f", &[]);
        let x = mk::var(st, "x");
        let ty = mk::unrepresented(st, "recursive field");
        let arg = mk::app(st, f, x);
        for (inner, expected) in [(arg, false), (ty, true)] {
            let scalar = mk::scalar(st, inner);
            let shape = mk::shape_ty(st, scalar);
            let body = mk::apps(st, f, [arg, shape, shape]);
            let t = mk::pi(st, f, body);
            assert_eq!(unrepresented(st, &super::prop(t)), expected);
            let local = st.tm(View::Local {
                level: 0,
                ty: inner,
                value: None,
            });
            let param = mk::app(st, f, local);
            assert_eq!(unrepresented(st, &super::prop(param)), expected);
            assert_eq!(
                FactSearch.rejected_goal(st, &super::prop(param)),
                expected.then(|| Why::Note(UNREPRESENTED.into()))
            );
        }
    }

    #[test]
    fn a_goal_of_many_premises_is_taken_apart_once() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let implies = |p: T, q: T| c::tree::pi(p, q);
        let names: Vec<String> = (0..24).map(|i| format!("P{i}")).collect();
        let known = ["R", "S", "Q"];
        let mut l: Vec<(String, c::LogicalTy)> = (names.iter().map(String::as_str))
            .chain(known)
            .map(|x| (x.to_owned(), prop(st, &T::Sort { u: 0.into() })))
            .collect();
        // a fact that the others give, so the search has a scope to add it to
        l.push(("r".into(), prop(st, &var("R"))));
        l.push(("rs".into(), prop(st, &implies(var("R"), var("S")))));
        let goal = |last: T| {
            let premises = names.iter().rev().map(|x| var(x));
            premises.fold(last, |goal, p| implies(p, goal))
        };
        for (last, proved) in [
            (var("P0"), true),
            (var("S"), true),
            (and_prop(var("S"), var("P5")), true),
            (var("Q"), false),
            (and_prop(var("S"), var("Q")), false),
        ] {
            let goal = prop(st, &goal(last));
            let found = solve_new_scope(&k, st, &l, &goal);
            assert_eq!(found.is_some(), proved);
            assert!(found.is_none_or(|p| has_type(&k, st, &l, p, &goal)));
        }
        // a premise that a fact denies proves the rest
        l.push(("no".into(), prop(st, &not_prop(var("P7")))));
        let goal = prop(st, &goal(var("Q")));
        let found = solve_new_scope(&k, st, &l, &goal).unwrap();
        assert!(has_type(&k, st, &l, found, &goal));
    }

    #[test]
    fn a_written_field_is_the_value_that_an_equation_gives() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = c::tree::c("Nat", &[]);
        let scalar = c::ShapeTree::Scalar {
            r#type: Arc::new(nat.clone()),
        };
        let pair = T::ShapeTy {
            s: Arc::new(c::tree::positional("Pair", vec![scalar.clone(), scalar])),
        };
        let l = vec![
            ("old".into(), prop(st, &pair)),
            ("fresh".into(), prop(st, &nat)),
            ("next".into(), prop(st, &nat)),
            (
                "given".into(),
                prop(st, &eq(nat.clone(), var("fresh"), var("next"))),
            ),
        ];
        let updated = T::SetField {
            t: Arc::new(var("old")),
            f: "0".into(),
            v: Arc::new(var("fresh")),
        };
        let goal = |field: &str| {
            eq(
                nat.clone(),
                T::Field {
                    t: Arc::new(updated.clone()),
                    f: field.into(),
                },
                var("next"),
            )
        };
        let [first, second] = ["0", "1"].map(|f| id(st, &goal(f)));
        let [first, second] = [first, second].map(super::prop);
        let proof = check(&k, st, &l, &first, &mut None).unwrap();
        assert!(has_type(&k, st, &l, proof, &first));
        assert!(check(&k, st, &l[..3], &first, &mut None).is_none());
        assert!(check(&k, st, &l, &second, &mut None).is_none());
    }

    #[test]
    fn a_field_assigned_the_value_it_had_is_no_change() {
        let st = &mut c::new_store();
        let field = |t: &T, f: &str| T::Field {
            t: Arc::new(t.clone()),
            f: f.into(),
        };
        let set = |t: T, f: &str, v: T| T::SetField {
            t: Arc::new(t),
            f: f.into(),
            v: Arc::new(v),
        };
        let old = var("old");
        let kept = set(old.clone(), "0", field(&old, "0"));
        let both = set(kept.clone(), "1", field(&old, "1"));
        let other = set(old.clone(), "0", field(&old, "1"));
        let changed = set(set(old.clone(), "0", var("new")), "0", field(&old, "0"));
        let whole = id(st, &old);
        for (t, expected) in [
            (&kept, whole),
            (&both, whole),
            (&other, id(st, &other)),
            (&changed, id(st, &changed)),
        ] {
            let t = id(st, t);
            let read = written_fields(&LayeredVec::default(), st, t, &mut FxMap::default());
            assert_eq!(read, expected);
        }
    }

    #[test]
    fn a_fact_moved_along_an_equation_keeps_its_universe() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let ty = T::Sort { u: 1.into() };
        let pred = c::tree::pi(ty.clone(), T::Sort { u: 0.into() });
        let eq = apps(c::tree::c("Eq", &[2]), [ty.clone(), var("x"), var("y")]);
        let at = |x| apps(var("P"), [var(x)]);
        for (source, target) in [("x", "y"), ("y", "x")] {
            let l = vec![
                ("x".into(), prop(st, &ty)),
                ("y".into(), prop(st, &ty)),
                ("P".into(), prop(st, &pred)),
                ("$rewrite0".into(), prop(st, &eq)),
                ("given".into(), prop(st, &at(source))),
            ];
            let goal = id(st, &at(target));
            let ty = super::prop(goal);
            let states = id(st, &eq);
            let (level, [of, x, y]) = eq_at(st, states).unwrap();
            let h = mk::var(st, "$rewrite0");
            let mut eqs = vec![Along {
                level,
                ..Along::new(of, x, y, h)
            }];
            let proof = along(&k, st, &l, goal, &eqs, "$test:").unwrap();
            assert!(has_type(&k, st, &l, proof, &ty));
            eqs[0].level = 1;
            let lowered = along(&k, st, &l, goal, &eqs, "$test:").unwrap();
            assert!(!has_type(&k, st, &l, lowered, &ty));
        }
    }

    #[test]
    fn predicate_search_depends_on_transparency_and_saturation_even_on_first_use() {
        let mut program = c::prelude().clone();
        let sort = || Box::new(Term::Sort { level: 0.into() });
        for (name, opaque_body) in [("test::relation", false), ("test::equiv", true)] {
            program
                .definitions
                .push(proverb_core::proof_kernel::Definition {
                    level_params: 0,
                    name: name.into(),
                    r#type: Term::Pi {
                        domain: sort(),
                        body: sort(),
                    }
                    .into(),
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
            let memo = &mut FxMap::default();
            let order = id(st, &apps(konst("Int.le"), [var("x"), var("x")]));
            let int = prop(st, &konst("Int"));
            let arithmetic = component_comparisons(&k, st, &[("x".into(), int)], order, memo);
            assert_eq!(arithmetic, order);
            let same = eq(konst("Nat"), c::tree::nat(1), c::tree::nat(1));
            let call = |name| apps(konst(name), [same.clone()]);
            let transparent = call("test::relation");
            let opaque = call("test::equiv");
            let g = id(st, &and_prop(transparent.clone(), opaque.clone()));
            let g = component_comparisons(&k, st, &[], g, memo);
            assert_eq!(g, id(st, &and_prop(same.clone(), opaque.clone())));
            // `forall |n: Nat| relation(n === n)`: the index of `n` is not
            // the local of the same number
            let nat = prop(st, &konst("Nat"));
            let n = c::TmTree::Bound { i: 0 };
            let under = c::TmTree::Pi {
                domain: Arc::new(konst("Nat")),
                body: Arc::new(apps(
                    konst("test::relation"),
                    [eq(konst("Nat"), n.clone(), n)],
                )),
            };
            let under = id(st, &under);
            let opened =
                component_comparisons(&k, st, &[("m".into(), nat)], under, &mut FxMap::default());
            assert_eq!(opened, under);
            assert!(!k.transparent_predicate(st, "test::relation", 0));
            assert!(!k.transparent_predicate(st, "test::relation", 2));
            let target = prop(st, &transparent);
            let proof = check(&k, st, &[], &target, &mut None).expect("reflexive predicate");
            assert!(has_type(&k, st, &[], proof, &target));
            let closed = prop(st, &opaque);
            assert!(check(&k, st, &[], &closed, &mut None).is_none());
        }
    }

    #[test]
    fn terms_compared_together_are_equal_as_they_are_one_by_one() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let alias = c::LogicalTy::Defined {
            r#type: nat.clone().into(),
            value: id(st, &var("x")),
        };
        let l = [
            ("x".into(), nat.clone()),
            ("alias".into(), alias),
            ("y".into(), nat),
        ];
        // `z` is not in scope, and `True` has another type
        let terms = ["x", "alias", "y", "z"].map(|v| id(st, &var(v)));
        let mut us = terms.to_vec();
        us.push(id(st, &konst("True")));
        let mut found = vec![];
        for t in terms {
            let one_by_one: Vec<bool> = us.iter().map(|u| k.same(st, &l, &t, u)).collect();
            assert_eq!(k.same_each(st, &l, t, &us), one_by_one);
            found.push(one_by_one);
        }
        assert_eq!(found[0], [true, true, false, false, false]);
        assert_eq!(found[3], [false, false, false, true, false]);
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
        let [x, z] = ["x", "z"].map(|v| id(st, &var(v)));
        let order_le = |k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[_], x, y| {
            let known = facts(k, st, l);
            order(k, st, l, x, y, ORDER_DEPTH, &known)
        };
        let proof = order_le(&k, st, &l, x, z).unwrap();
        let goal = prop(st, &le(var("x"), var("z")));
        assert!(has_type(&k, st, &l, proof, &goal));
        assert!(order_le(&k, st, &l, z, x).is_none());
        l.push((format!("{END_FACT}h"), prop(st, &konst("True"))));
        let visible = visible(&k, st, &l);
        assert!(order_le(&k, st, &visible, x, z).is_none());
    }

    #[test]
    fn failed_arithmetic_reports_only_the_requested_goal() {
        use super::super::linear::GaveUp;
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let l = vec![("x".into(), nat.clone()), ("y".into(), nat)];
        let le = apps(konst("Nat.le"), [var("x"), var("y")]);
        let goal = prop(st, &le);
        assert_eq!(solve_hole(&k, st, &l, &goal), Err(Some(GaveUp::NotImplied)));
        // A failed conjunct runs arithmetic, but does not explain
        // failure at the enclosing conjunction.
        let both = prop(st, &and_prop(le, konst("True")));
        assert_eq!(solve_hole(&k, st, &l, &both), Err(None));
    }

    #[test]
    fn a_definition_that_mentions_a_split_fact_keeps_its_value() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let either = apps(konst("Or"), [konst("False"), konst("True")]);
        let yes = konst("Bool.true");
        let value = apps(lam(either.clone(), yes.clone()), [var("h")]);
        let read = c::LogicalTy::Defined {
            r#type: prop(st, &konst("Bool")).into(),
            value: id(st, &value),
        };
        let scope = vec![("h".into(), prop(st, &either)), ("read".into(), read)];
        let goal = apps(c::tree::c("Eq", &[1]), [konst("Bool"), var("read"), yes]);
        let goal = id(st, &goal);
        let known = facts(&k, st, &scope);
        let proof = or_cases(&k, st, &scope, goal, &known, Use::SideLeft)
            .flatten()
            .expect("read the definition in the side that is left");
        assert!(has_type(&k, st, &scope, proof, &super::prop(goal)));
        // the split fact is not offered again
        let rest = without_facts(st, &scope, |x| x == "h");
        assert_eq!(facts(&k, st, &rest).len(), 1);
    }

    #[test]
    fn a_fact_that_uses_a_premise_is_not_moved_away_from_it() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = super::konst(st, "Nat");
        let [v, h, e] = ["v", "h", "e"].map(|x| mk::var(st, x));
        let [zero, three] = [0, 3].map(|n| mk::nat(st, n));
        let is_three = tm!(st, ["Eq" @[1] nat v three]);
        let is_zero = tm!(st, ["Eq" @[1] nat v zero]);
        let mut l = vec![
            ("v".to_owned(), super::prop(nat)),
            ("h".to_owned(), super::prop(is_three)),
            ("e".to_owned(), super::prop(is_zero)),
        ];
        let eqs = [Along::new(nat, v, zero, e)];
        // `h` proves `v = 3` and not `0 = 3`
        let uses = tm!(st, ["Eq" @[0] is_three h h]);
        let proof = tm!(st, ["Eq.refl" @[0] is_three h]);
        for _ in 0..2 {
            assert!(has_type(&k, st, &l, proof, &super::prop(uses)));
            let (t, pf, changed) =
                Moves::new(st, Some((&k, &l)), &eqs, Moved::default()).fact(st, uses, proof, 0);
            assert_eq!((t, pf, changed), (uses, proof, false));
            // the same where `h` is set aside
            l = without_facts(st, &l, |x| x == "h");
        }
        // what uses no such premise moves
        let le = tm!(st, ["Nat.le" v v]);
        let proof = tm!(st, ["Nat.le.refl" v]);
        let (t, pf, changed) =
            Moves::new(st, Some((&k, &l)), &eqs, Moved::default()).fact(st, le, proof, 0);
        assert!(changed && t == tm!(st, ["Nat.le" zero zero]));
        assert!(has_type(&k, st, &l, pf, &super::prop(t)));
    }

    #[test]
    fn a_disjunction_is_used_once_and_only_where_a_side_is_ruled_out() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let goal = konst("True");
        let disjunction = apps(konst("Or"), [konst("False"), goal.clone()]);
        let goal = id(st, &goal);
        let mut scope = vec![("h".into(), prop(st, &disjunction))];
        let known = facts(&k, st, &scope);
        let proof = or_cases(&k, st, &scope, goal, &known, Use::SideLeft)
            .flatten()
            .expect("rule out the false side");
        assert!(has_type(&k, st, &scope, proof, &super::prop(goal)));
        for side in ["True", "False"] {
            scope.push(("known".into(), prop(st, &konst(side))));
            let known = facts(&k, st, &scope);
            assert!(
                or_cases(&k, st, &scope, goal, &known, Use::SideLeft).is_none(),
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
            domain: Arc::new(a.clone()),
            body: Arc::new(b.clone()),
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
            assert!(solve_new_scope(&k, st, &l, &goal).is_none(), "{name}");
            let wanted = id(st, &r);
            let split = split_needed(&k, st, &l, wanted).expect("a split proves it");
            let why = split_advice(st, split, &[]);
            assert!(why.contains(name), "{why}");
            l.push(("not_p".into(), prop(st, &not_prop(p.clone()))));
            let proof = solve_new_scope(&k, st, &l, &goal).expect("`p` is ruled out");
            assert!(has_type(&k, st, &l, proof, &goal), "{name}");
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
            group: vec![],
            level_params: 0,
            name: "test::S".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![
                Ctor {
                    name: "test::S.none".into(),
                    r#type: constant("test::S").into(),
                },
                Ctor {
                    name: "test::S.one".into(),
                    r#type: Term::Pi {
                        domain: Box::new(constant("Nat")),
                        body: Box::new(constant("test::S")),
                    }
                    .into(),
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
        assert!(has_type(&k, st, &l, proof, &both));
        let either = apps(konst("Or"), [one("x"), one("y")]);
        l.push(("h".into(), prop(st, &either)));
        let goal = prop(st, &not_prop(none));
        let proof = solve_new_scope(&k, st, &l, &goal).expect("neither side holds");
        assert!(has_type(&k, st, &l, proof, &goal));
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
        assert!(has_type(&k, st, &l, proof, &goal));
    }

    /// Comparisons joined by `&&` and under premises are proved part by part,
    /// also where the premise is denied; other goals are left to the search.
    #[test]
    fn joined_comparisons_are_proved_part_by_part() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(st, &konst("Nat"));
        let le = |a, b| apps(konst("Nat.le"), [var(a), var(b)]);
        let under = |p, q| T::Pi {
            domain: Arc::new(p),
            body: Arc::new(q),
        };
        let l = vec![
            ("x".into(), nat.clone()),
            ("y".into(), nat.clone()),
            ("z".into(), nat),
            ("xy".into(), prop(st, &le("x", "y"))),
            ("not_yx".into(), prop(st, &not_prop(le("y", "x")))),
        ];
        let mut direct = |goal: &T| {
            let ty = prop(st, goal);
            let c::LogicalTy::Ty { r#type: goal } = ty else {
                unreachable!()
            };
            let proof = joined_comparisons(&k, st, &l, goal)?;
            Some(has_type(&k, st, &l, proof, &ty))
        };
        let both = under(le("y", "z"), and_prop(le("x", "z"), le("x", "y")));
        assert_eq!(direct(&both), Some(true));
        assert_eq!(direct(&under(le("y", "x"), le("z", "x"))), Some(true));
        assert_eq!(direct(&and_prop(le("x", "y"), le("y", "z"))), None);
        assert_eq!(
            direct(&and_prop(le("x", "y"), not_prop(le("y", "x")))),
            None
        );
        // one comparison is not joined
        assert_eq!(direct(&le("x", "y")), None);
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
            domain: Arc::new(r.clone()),
            body: Arc::new(goal.clone()),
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
        assert!(has_type(&k, st, &l, refuted, &ty));
        l.push(("holds".into(), prop(st, &r)));
        let direct = derive(&k, st, &l, &ty).expect("from the rule");
        assert_eq!(direct, id(st, &apps(var("rule"), [var("holds")])));
        assert!(has_type(&k, st, &l, direct, &ty));
    }

    /// Check the direct candidate itself. A failed candidate otherwise
    /// disappears into general case search and the same verdict is very
    /// expensive for long tuples.
    #[test]
    fn final_ordering_after_equal_prefix_is_a_proof() {
        let name = "std::cmp::Ordering.model";
        let mut program = c::prelude().clone();
        let sort = || Box::new(Term::Sort { level: 0.into() });
        program
            .definitions
            .push(proverb_core::proof_kernel::Definition {
                level_params: 0,
                name: "test::wrap".into(),
                r#type: Term::Pi {
                    domain: sort(),
                    body: sort(),
                }
                .into(),
                value: Term::Lam {
                    domain: sort(),
                    body: Box::new(Term::Bound { index: 0 }),
                }
                .into(),
                opaque_body: false,
            });
        program.inductives.push(Inductive {
            group: vec![],
            level_params: 0,
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: ["Less", "Equal", "Greater"]
                .map(|arm| Ctor {
                    name: format!("{name}.{arm}"),
                    r#type: Term::Constant {
                        name: name.into(),
                        levels: vec![],
                    }
                    .into(),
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
                    lam(order.clone(), T::Sort { u: 0.into() }),
                    not_prop(p.clone()),
                    p.clone(),
                    not_prop(p),
                    at,
                ],
            )
        };
        let first = T::Model {
            t: Arc::new(var("x")),
            r: Arc::new(order.clone()),
        };
        let locals = vec![
            ("P".into(), prop(st, &T::Sort { u: 0.into() })),
            ("Q".into(), prop(st, &T::Sort { u: 0.into() })),
            ("x".into(), x),
            ("hx".into(), prop(st, &contract(var("P"), first))),
            (
                "matched".into(),
                prop(
                    st,
                    &eq(
                        T::ShapeTy {
                            s: Arc::new(c::ShapeTree::Scalar {
                                r#type: Arc::new(order.clone()),
                            }),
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
        let goal = id(st, &goal);
        let t = ordering_prefix(&k, st, &locals, goal).expect("direct candidate");
        let a = super::prop(goal);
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

        // The conjunction is stated again under binders of its own, so
        // one that names a binder outside it, or has a hole, is not opened.
        for open in [T::Bound { i: 0 }, T::Hole { id: 0 }] {
            let both = c::tree::app(konst("test::wrap"), and_prop(var("P"), open));
            let target = prop(st, &contract(both, var("y")));
            assert_eq!(stored_comparison(&k, st, &locals, &target), None);
        }
    }

    /// A search inside another asks for no more goals than that one has left,
    /// and what it asks for counts for both.
    #[test]
    fn a_search_stops_after_the_goals_it_may_ask_for() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let asks = |n: usize| (0..n).filter(|_| k.may_ask()).count();
        assert_eq!(asks(9), 9, "no search, no limit");
        k.asking_at_most(5, || {
            assert_eq!(k.asking_at_most(2, || asks(4)), 2);
            assert_eq!(k.keeping_found(|| asks(1)), 1);
            assert_eq!(k.asking_at_most(7, || asks(9)), 2);
            assert_eq!(asks(1), 0);
        });
        assert_eq!(k.keeping_found(|| asks(9)), 9);

        // a goal that a fact states needs no search
        let (p, q) = (tm!(st, ["P"]), tm!(st, ["Q"]));
        let l = [("h".to_string(), super::prop(p))];
        k.asking_at_most(0, || {
            assert_eq!(solve_t(&k, st, &l, p), Some(mk::var(st, "h")));
            assert_eq!(solve_t(&k, st, &l, q), None);
        });
    }

    #[test]
    fn a_goal_is_searched_for_once_in_a_scope_of_a_hole() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let nat = super::prop(tm!(st, ["Nat"]));
        let [x, y] = ["x", "y"].map(|v| mk::var(st, v));
        let (goal, less) = (
            tm!(st, ["Nat.le" x y]),
            tm!(st, ["Nat.le" ["Nat.succ" x] y]),
        );
        let l = [
            ("x".to_string(), nat.clone()),
            ("y".to_string(), nat),
            ("h".to_string(), super::prop(less)),
        ];
        let proof = derive_t(&k, st, &l, goal).expect("no hole, so nothing is kept");
        k.keeping_found(|| {
            assert_eq!(derive_t(&k, st, &l, goal), Some(proof));
            assert_eq!(k.found(&l, goal), Some(Some(proof)));
            // another scope, though it begins with the same facts
            assert_eq!(k.found(&l[..2], goal), None);
            assert_eq!(derive_t(&k, st, &l[..2], goal), None);
            assert_eq!(k.found(&l[..2], goal), Some(None));
            // the answer kept is the one given
            k.keep_found(&l, goal, None);
            assert_eq!(derive_t(&k, st, &l, goal), None);
        });
        // the next hole starts anew
        assert_eq!(k.found(&l, goal), None);
        assert_eq!(derive_t(&k, st, &l, goal), Some(proof));
    }

    #[test]
    fn projecting_a_single_component_matches_the_full_split() {
        let st = &mut c::new_store();
        let both = and_prop(and_prop(var("a"), var("b")), and_prop(var("c"), var("d")));
        let both = id(st, &both);
        let mut fields = vec![];
        let h = mk::bound(st, 0);
        split_and(st, h, both, &mut fields);
        for (i, (expected, _)) in fields.iter().enumerate() {
            let (actual, last) = comparison_field(st, both, i).unwrap();
            assert_eq!(actual, *expected);
            assert_eq!(last, i + 1 == fields.len());
        }
        assert_eq!(comparison_field(st, both, fields.len()), None);
    }
}
