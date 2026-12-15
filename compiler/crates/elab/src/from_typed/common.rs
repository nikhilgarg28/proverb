//! Common facts at joins (`elab.join.common`, owner decisions 6 and 11).
//!
//! A join point, and a loop's exit, keeps what every arrival at it knows.
//! Elaboration leaves each one a placeholder parameter and each jump to
//! it a hole ([`mark`]); while filling, the checker records the facts at
//! every arrival and asks [`common`] for those all of them share, then
//! checks each proof at its jump. The facts become ordinary parameters of
//! the join, so the Core that is finally checked states them explicitly.
//!
//! A fact is shared only if, once written in the join's own terms, it is
//! the same term on every arrival: each listed place's content there
//! becomes the variable naming it at the join, and a primitive result
//! named only on that path becomes its definition. Nothing else is
//! proved: a fact that holds on each path for a different reason, or a
//! weaker consequence of each, is not found (decision 6). Facts naming
//! what is not in scope after the join (a branch's own locals, the guard
//! of a `case`, a loop's own names) are not kept, nor is a fact whose
//! source block ended on that path; permissions are not facts.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::terms::Store;
use std::collections::{BTreeSet, HashMap};

const PLACEHOLDER: &str = "$common";

/// Leave a join point's (or a loop exit's) parameters `params` a
/// placeholder for its common facts, hole `id`: the parameter `$common{id}`
/// whose type is the hole. Its facts become `$common{id}.0`, `.1`, ...;
/// the name is returned, so that its block can end them.
pub(super) fn placeholder(
    st: &mut Store,
    id: u32,
    params: &mut Vec<(String, c::LogicalTy)>,
) -> String {
    let x = format!("{PLACEHOLDER}{id}");
    let t = mk::hole(st, id);
    params.push((x.clone(), c::LogicalTy::Ty { r#type: t }));
    x
}

/// The placeholder a common fact `x` was found for, if it is one.
pub(super) fn found_for(x: &str) -> Option<&str> {
    x.rsplit_once('.')
        .map(|(p, _)| p)
        .filter(|p| p.starts_with(PLACEHOLDER))
}

fn hole(st: &mut Store, next_id: &mut u32) -> c::Tm {
    let id = *next_id;
    *next_id += 1;
    mk::hole(st, id)
}

fn has_placeholder(params: &[(String, c::LogicalTy)]) -> bool {
    params.iter().any(|(x, _)| x.starts_with(PLACEHOLDER))
}

/// Leave each jump and `break` to a join point or loop with a placeholder
/// a hole for the proofs of its common facts. `next_id` is the body's
/// next free hole.
pub(super) fn mark(st: &mut Store, body: &mut c::Stmt, next_id: &mut u32) {
    let mut marked: BTreeSet<String> = BTreeSet::new();
    body.each_mut(&mut |s| match s {
        c::Stmt::Join { j, params, .. } if has_placeholder(params) => {
            marked.insert(j.clone());
        }
        c::Stmt::Loop { l, exit_params, .. } if has_placeholder(exit_params) => {
            marked.insert(format!("{l}.exit"));
        }
        c::Stmt::Jump { j, args } if marked.contains(j.as_str()) => {
            args.push(c::LArg::Term {
                t: hole(st, next_id),
            });
        }
        c::Stmt::Break { l, args } if marked.contains(&format!("{l}.exit")) => {
            args.push(c::LArg::Term {
                t: hole(st, next_id),
            });
        }
        _ => {}
    });
}

/// How many times a primitive result's definition is read through: a
/// definition names earlier results, each at most this deep.
const DEFINITION_DEPTH: usize = 8;

/// The facts of one arrival, in the join's terms, each with its proof (the
/// fact's own name there).
/// Each also with its proposition as the arrival states it.
fn edge_facts(
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
    e: &c::check::CommonEdge<'_>,
) -> Vec<(c::Tm, c::Tm, c::Tm)> {
    let visible = join.visible;
    // each listed place's content, a variable not in scope after the join,
    // read as the variable naming the place there
    let mut renamed: Vec<(String, c::Tm)> = vec![];
    for (t, v) in e.contents {
        if let View::Var { x } = st.tm_view(*t) {
            let x = st.name(x).to_owned();
            if !visible(&x) && !renamed.iter().any(|r| r.0 == x) {
                let v = mk::var(st, v);
                renamed.push((x, v));
            }
        }
    }
    // a primitive result named on this path only, read as its definition
    let defined: Vec<(String, c::Tm)> = e
        .fresh
        .iter()
        .filter_map(|&i| match &e.logic[i] {
            (x, c::LogicalTy::Defined { value, .. }) if !renamed.iter().any(|r| r.0 == *x) => {
                Some((x.clone(), *value))
            }
            _ => None,
        })
        .collect();
    // a fact whose source block has ended on this path is not known there
    //, and an end marker is no fact
    let ended: BTreeSet<&str> = e
        .logic
        .iter()
        .filter_map(|(x, _)| x.strip_prefix(super::search::END_FACT))
        .collect();
    let mut out = vec![];
    for &i in &e.fresh {
        let (x, c::LogicalTy::Ty { r#type }) = &e.logic[i] else {
            continue;
        };
        if x.starts_with(super::search::END_FACT)
            || ended.contains(x.as_str())
            || found_for(x).is_some_and(|p| ended.contains(p))
        {
            continue;
        }
        let mut p = *r#type;
        for _ in 0..DEFINITION_DEPTH {
            if !p.any_var(st, &|y| defined.iter().any(|d| d.0 == y)) {
                break;
            }
            p = p.subst(st, &defined);
        }
        let p = p.subst(st, &renamed);
        if p.any_var(st, &|y| !visible(y)) {
            continue;
        }
        out.push((p, mk::var(st, x), *r#type));
    }
    out
}

/// The facts every arrival knows, in the first arrival's order, each with
/// its proof at each arrival (`elab.join.common`). A fact is kept only if
/// it is a proposition: a logical variable of some type is not a fact. The
/// first arrival's are checked to be: the rest must be the same term.
pub(super) fn common(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
) -> Vec<(c::Tm, Vec<c::Tm>)> {
    let Some((first, others)) = join.edges.split_first() else {
        return vec![];
    };
    let prop = c::LogicalTy::Ty {
        r#type: mk::sort(st, 0),
    };
    let mut shared: Vec<(c::Tm, Vec<c::Tm>)> = vec![];
    for (p, q, stated) in edge_facts(st, join, first) {
        if !shared.iter().any(|e| e.0 == p) && k.has_type(st, first.logic, &stated, &prop) {
            shared.push((p, vec![q]));
        }
    }
    for e in others {
        if shared.is_empty() {
            break;
        }
        let here: HashMap<c::Tm, c::Tm> = edge_facts(st, join, e)
            .into_iter()
            .rev()
            .map(|(p, q, _)| (p, q))
            .collect();
        shared.retain_mut(|(p, qs)| match here.get(p) {
            Some(q) => {
                qs.push(*q);
                true
            }
            None => false,
        });
    }
    shared
}
