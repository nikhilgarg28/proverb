//! The search for `_`, asked with terms of the store.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::{id, tree};
use proverb_store::terms::Store;

use super::super::linear::{self, GaveUp, Plans};
use super::super::search::{self, ProofSearch};
use super::super::term::Tm;

type Context = [(String, c::LogicalTy)];

pub(super) fn prop(t: Tm) -> c::LogicalTy {
    c::LogicalTy::Ty { r#type: t }
}

pub(super) fn prop_of(a: &c::LogicalTy) -> Option<Tm> {
    match a {
        c::LogicalTy::Ty { r#type } => Some(*r#type),
        c::LogicalTy::Defined { r#type, .. } => prop_of(r#type),
        _ => None,
    }
}

pub(super) fn has_type(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &Context,
    t: Tm,
    a: &c::LogicalTy,
) -> bool {
    k.has_type(st, l, &t, a)
}

pub(super) fn by_compute(st: &mut Store, goal: Tm) -> Option<Tm> {
    let proof = search::by_compute(&tree(st, goal))?;
    Some(id(st, &proof))
}

pub(super) fn check(
    search: &ProofSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &Context,
    a: &c::LogicalTy,
) -> Option<Tm> {
    let proof = search.check(k, st, l, a)?;
    Some(id(st, &proof))
}

pub(super) fn linear(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &Context,
    goal: Tm,
    plans: Option<&Plans>,
) -> Result<Tm, GaveUp> {
    let goal = tree(st, goal);
    linear::prove_id(k, st, l, &goal, plans)
}

pub(super) fn constructors_differ(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &Context,
    goal: Tm,
    known: &[(Tm, Tm)],
) -> Option<Tm> {
    let known = trees(st, known);
    let goal = tree(st, goal);
    let proof = search::constructors_differ(k, st, l, &goal, &known)?;
    Some(id(st, &proof))
}

pub(super) fn injections_of(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &Context,
    known: &[(Tm, Tm)],
) -> Vec<(Tm, Tm)> {
    let known = trees(st, known);
    let found = search::injections_of(k, st, l, &known);
    let found = found.iter().map(|(h, p)| (id(st, h), id(st, p)));
    found.collect()
}

fn trees(st: &Store, known: &[(Tm, Tm)]) -> Vec<(c::TmTree, c::TmTree)> {
    let known = known.iter().map(|(h, p)| (tree(st, *h), tree(st, *p)));
    known.collect()
}
