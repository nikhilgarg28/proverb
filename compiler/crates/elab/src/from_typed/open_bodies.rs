//! Calls of `open` logic fns as proof search reads them: by their bodies
//! (`logic.fn.open`).
//!
//! The search compares terms as they are written, so a goal or a fact that
//! calls an `open` fn is searched with the call replaced by the body at its
//! arguments, and the calls that the body has replaced in turn. The proof
//! found is one of the goal as it was, since the definitions are transparent
//! to the kernel.

use super::term::{Tm, any_part, replace};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk};
use proverb_store::terms::Store;

/// How many calls are opened for one goal, at most. `open` fns are not
/// recursive, but each can call the one before it twice.
const CALLS: usize = 256;

/// The scope `l` and the goal `a` with their calls of `open` fns opened;
/// `None` where they have none, or more than the search opens.
pub(super) fn opened(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<(Vec<(String, c::LogicalTy)>, c::LogicalTy)> {
    let mentions = |st: &mut Store, a: &c::LogicalTy| -> bool {
        super::readings::parts(k, st, |st, has| {
            super::embedded::parts_of(a, &mut |t| {
                any_part(
                    st,
                    t,
                    &mut has.open,
                    &mut |t| matches!(st.tm_view(t), View::Const { name, .. } if k.is_open(st.name(name))),
                )
            })
        })
    };
    // the entries that were in scope for the last goal were read for it
    let read = |read: &mut super::readings::Readings, _: &mut Store| {
        let calls = read.calls_open.last().copied().unwrap_or(false);
        (read.calls_open.len(), calls)
    };
    let (from, mut calls) = super::readings::reading(k, st, l, read);
    let mut new = vec![];
    for (_, b) in &l[from..] {
        calls = calls || mentions(st, b);
        new.push(calls);
    }
    if !new.is_empty() {
        super::readings::reading(k, st, l, |read, _| read.calls_open.extend(new));
    }
    let calls = calls || mentions(st, a);
    if !calls {
        return None;
    }
    let mut left = CALLS;
    let mut open = |st: &mut Store, t: Tm| body(k, st, t, &mut left);
    let goal = super::embedded::entry(st, a, &mut open);
    let scope = l
        .iter()
        .map(|(x, b)| (x.clone(), super::embedded::entry(st, b, &mut open)))
        .collect();
    (left > 0).then_some((scope, goal))
}

/// `t` with each call of an `open` fn replaced by its body, `left` of them
/// at most.
pub(super) fn body(k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm, left: &mut usize) -> Tm {
    replace(st, t, &|_, _| false, &mut |st, t, _| {
        let (head, args) = mk::spine(st, t);
        let name = mk::as_const(st, head)?.to_owned();
        if !k.is_open(&name) {
            return member(k, st, t, &name, left);
        }
        let (_, levels, _) = super::term::spine(st, head)?;
        let value = k.body(st, &name)?;
        let mut value = c::instantiate_levels(st, value, &levels)?;
        for &arg in &args {
            let View::Lam { body, .. } = st.tm_view(value) else {
                return None;
            };
            value = instantiate(st, body, arg);
        }
        // a call without all of its arguments is a function, left as it is
        if matches!(st.tm_view(value), View::Lam { .. }) {
            return None;
        }
        *left = left.checked_sub(1)?;
        Some(body(k, st, value, left))
    })
}

/// `t`, where it calls a trait's member through the evidence of an
/// implementation that is written out, as the implementation's own `open`
/// fn, opened too. The body of a generic `open` fn has such a call once its
/// parameters are known.
fn member(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    t: Tm,
    name: &str,
    left: &mut usize,
) -> Option<Tm> {
    if !name.contains(".interface") {
        return None;
    }
    let call = super::linear::projected(k, st, t)?;
    let (head, _) = mk::spine(st, call);
    mk::as_const(st, head).filter(|name| k.is_open(name))?;
    Some(body(k, st, call, left))
}
