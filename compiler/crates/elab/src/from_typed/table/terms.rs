//! What a term of the table is, and what it computes to.

use super::{Cx, Op};
use crate::from_typed::search::{CtorValue, case_pattern, lams, prop_of, reduce_head, variants};
use crate::from_typed::term::{
    Tm, args_of, beta_head, bool_value, head_const, konst, rewrite_term,
};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::snaps::{CHECK, Eliminator, eliminates};
use proverb_core::chapter13::terms::{ShapeId, Terms, View, instantiate, is_tm, mk, shift};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, Sym};

/// Whether `t` is a constructor at its fields.
pub(super) fn is_value(k: &c::kernel::Kernel<'_>, st: &Store, t: Tm) -> bool {
    case_pattern(k, st, t) || args_of::<4>(st, t, "PSigma.mk").is_some()
}

/// Whether `head` is a function that decides a proposition, or a connective
/// of `bool`s.
pub(super) fn decides(head: &str) -> bool {
    head.starts_with("Bool.")
        && !head.ends_with(".rec")
        && !matches!(head, "Bool.true" | "Bool.false")
        || matches!(
            head,
            "Nat.beq" | "Nat.ble" | "Nat.blt" | "Int.beq" | "Int.ble" | "Int.blt"
        )
}

/// Which of the `count` arguments of a call of `name`, a recursor or a derived
/// comparison's check of a value, it is by cases on.
pub(super) fn scrutinee(k: &c::kernel::Kernel<'_>, name: &str, count: usize) -> Option<usize> {
    if name == CHECK {
        return count.checked_sub(1);
    }
    let of = eliminates(name)?;
    if let Some(ind) = k.inductive(of) {
        return Some(ind.params as usize + 1 + ind.ctors.len());
    }
    (of == "Bool").then_some(3)
}

/// Where a call of `name` has its motive and arms, if it is a `match`.
pub(super) fn arms(k: &c::kernel::Kernel<'_>, name: &str) -> std::ops::Range<usize> {
    let Some((of, on)) = eliminates(name).zip(scrutinee(k, name, 0)) else {
        return 0..0;
    };
    let params = k.inductive(of).map_or(0, |ind| ind.params as usize);
    params + 1..on + 1
}

/// The value `d` that `t` is by cases on, where the cases take the proof of
/// which one it is (`X.rec M .. d (Eq.refl d)`), and `t` at another value and
/// proof.
pub(super) fn given(
    k: &c::kernel::Kernel<'_>,
    st: &Store,
    t: Tm,
) -> Option<(Tm, impl Fn(&mut Store, Tm, Tm) -> Tm + use<>)> {
    let (head, args) = mk::spine(st, t);
    let &proof = args.last()?;
    let [_, d] = args_of(st, proof, "Eq.refl")?;
    let at = match st.tm_view(head) {
        View::Cases { t, .. } => (t == d && args.len() == 1).then_some(None)?,
        _ => {
            let at = scrutinee(k, mk::as_const(st, head)?, args.len())?;
            (args.len() == at + 2 && args[at] == d).then_some(Some(at))?
        }
    };
    let open = move |st: &mut Store, value: Tm, proof: Tm| {
        let (mut head, mut args) = (head, args.clone());
        match at {
            Some(at) => args[at] = value,
            None => {
                if let View::Cases { s, r, u, arms, .. } = st.tm_view(head) {
                    let t = value;
                    head = st.tm(View::Cases { s, t, r, u, arms });
                }
            }
        }
        *args.last_mut().expect("the proof") = proof;
        mk::apps(st, head, args)
    };
    Some((d, open))
}

/// `t`, by cases on a constructor at its fields, at its case. A call that
/// is not one is computed as far as its head goes.
pub(super) fn case(cx: Cx, st: &mut Store, t: Tm) -> Option<Tm> {
    let (head, args) = mk::spine(st, t);
    if let View::Cases { s, t, arms, .. } = st.tm_view(head)
        && let View::Variant { v, values, .. } = st.tm_view(t)
    {
        let at = variants(cx.k, st, s)?.iter().position(|(w, _)| *w == v)?;
        let arm = st.tms_items(arms)[at];
        let values = st.tms_items(values);
        return Some(mk::apps(st, arm, values.into_iter().chain(args)));
    }
    if let Some(name) = mk::as_const(st, head)
        && let Some(at) = scrutinee(cx.k, name, args.len())
        && let Some((_, by)) = Eliminator::read(name)
        && let Some(&value) = args.get(at)
        && let Some(value) = CtorValue::written(cx.k, st, value)
        && value.telescope(st, value.ctor, by.hypotheses())?.1 == 0
    {
        let arm = args[value.params.len() + 1 + value.ctor];
        let rest = args[at + 1..].iter().copied();
        return Some(mk::apps(st, arm, value.fields.into_iter().chain(rest)));
    }
    reduce_head(cx.k, st, cx.l, t)
}

/// The number that `t`, an operation at numbers, is.
pub(super) fn number(cx: Cx, st: &mut Store, t: Tm) -> Option<Tm> {
    let mut n = cx.k.whnf(st, cx.l, &t)?;
    // an integer's own number may still be an operation (`Int.land`)
    let (head, args) = mk::spine(st, n);
    if let (Some("Int.ofNat" | "Int.negSucc"), &[part]) = (mk::as_const(st, head), &args[..])
        && !is_literal(st, n)
    {
        let part = cx.k.whnf(st, cx.l, &part)?;
        n = mk::app(st, head, part);
    }
    (is_literal(st, n) || bool_value(st, n).is_some()).then_some(n)
}

/// `t`, by cases on the snapshot `on` or its model, as the kernel spells it:
/// one way for the two.
pub(super) fn spelled(cx: Cx, st: &mut Store, t: Tm, on: Tm) -> Option<Tm> {
    let whole = cx.k.as_read(st, cx.l, &t)?;
    let read = cx.k.as_read(st, cx.l, &on)?;
    if read == on {
        return Some(whole);
    }
    rewrite_term(st, whole, read, on)
}

/// `t` with every redex in it reduced: two terms that differ only by one are
/// one term of the table.
pub(super) fn plain(st: &mut Store, memo: &mut FxMap<Id, Id>, t: Id) -> Id {
    if let Some(&known) = memo.get(&t) {
        return known;
    }
    let head = match is_tm(st, t) {
        true => beta_head(st, t.into()).0,
        false => t,
    };
    if is_tm(st, head)
        && let View::LetE { value, body, .. } = st.tm_view(head.into())
    {
        let body = instantiate(st, body, value);
        let whole = plain(st, memo, body.0);
        memo.insert(t, whole);
        return whole;
    }
    let mut whole = st.map_children(head, &mut |st, part, _| plain(st, memo, part));
    // the field of a snapshot, as the kernel writes it
    if is_tm(st, whole)
        && let Some((_, f)) = head_const(st, whole.into()).and_then(|h| h.split_once(".snap.get#"))
    {
        let f = f.to_owned();
        let (t, f) = (mk::spine(st, whole.into()).1.pop(), st.sym(&f));
        if let Some(t) = t
            && matches!(st.tm_view(t), View::Var { .. } | View::Field { .. })
        {
            whole = st.tm(View::Field { t, f }).0;
        }
    }
    memo.insert(t, whole);
    whole
}

/// What a call of a function computes to, as far as the table asks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Computes {
    No,
    /// By cases on one argument.
    ByCases,
    /// From numbers alone. `linear` knows the rest.
    Numbers,
}

impl Computes {
    pub(super) fn of(head: &str) -> Computes {
        let numbers = [
            "add",
            "sub",
            "mul",
            "div",
            "mod",
            "beq",
            "ble",
            "blt",
            "tdiv",
            "tmod",
            "fdivNat",
            "subNatNat",
            "toNat",
            "land",
            "lor",
            "xor",
            "shiftLeft",
            "shiftRight",
        ];
        match head.split_once('.') {
            Some(("Eq", _)) => Computes::No,
            _ if eliminates(head).is_some() || head == CHECK || head == "List.length" => {
                Computes::ByCases
            }
            Some(("PSigma", "fst" | "snd")) | Some(("Bool", "and" | "or" | "not" | "xor")) => {
                Computes::ByCases
            }
            Some(("Nat" | "Int", f)) if numbers.contains(&f) => Computes::Numbers,
            _ => Computes::No,
        }
    }
}

/// Whether `t` is a number written out.
pub(super) fn is_literal(st: &Store, t: Tm) -> bool {
    let whole = args_of(st, t, "Int.ofNat").or_else(|| args_of(st, t, "Int.negSucc"));
    let t = whole.map_or(t, |[n]| n);
    matches!(st.tm_view(t), View::Nat { .. })
}

/// `ty`, the type of a parameter under those before it, at their values.
pub(super) fn at_all(st: &mut Store, ty: Tm, values: &[Tm]) -> Tm {
    let ty = (values.iter()).fold(ty, |body, _| {
        let any = konst(st, "Nat");
        mk::lam(st, any, body)
    });
    let call = mk::apps(st, ty, values.iter().copied());
    beta_head(st, call)
}

/// The operation `op` at `parts`.
pub(super) fn made(st: &mut Store, op: Op, parts: &[Tm]) -> Tm {
    match op {
        Op::App => mk::apps(st, parts[0], parts[1..].iter().copied()),
        Op::Implies => {
            let body = shift(st, parts[1], 1);
            mk::pi(st, parts[0], body)
        }
        Op::Field(f) => st.tm(View::Field { t: parts[0], f }),
        Op::IsBool(value) => st.tm(View::IsBool { t: parts[0], value }),
        Op::Record(s) => mk::record(st, s, parts),
        Op::Variant(s, v) => {
            let values = st.tms(parts);
            st.tm(View::Variant { s, v, values })
        }
        Op::Cases(rest) => {
            let View::Cases { s, r, u, arms, .. } = st.tm_view(rest) else {
                unreachable!("a `match`");
            };
            let t = parts[0];
            st.tm(View::Cases { s, t, r, u, arms })
        }
        Op::Model(r) => st.tm(View::Model { t: parts[0], r }),
        Op::Leaf(t) => t,
    }
}

/// The proposition that a `match` on `value` gives, by `arm` for each
/// variant.
pub(super) fn cases_of(
    cx: Cx,
    st: &mut Store,
    s: ShapeId,
    value: Tm,
    arm: impl Fn(&mut Store, Sym) -> Tm,
) -> Option<Tm> {
    let mut arms = vec![];
    for (w, fields) in variants(cx.k, st, s)? {
        let body = arm(st, w);
        arms.push(lams(st, &fields, body));
    }
    let (snap, prop) = (mk::shape_ty(st, s), mk::sort(st, 0));
    let to_prop = mk::lam(st, snap, prop);
    Some(mk::cases(st, s, value, to_prop, 1, &arms))
}

/// Whether `t` is written as a `Nat`.
pub(super) fn is_number(st: &Store, t: Tm) -> bool {
    matches!(st.tm_view(t), View::Nat { .. })
        || head_const(st, t).is_some_and(|h| h.starts_with("Nat."))
}

/// Whether `t` is a type of values, not a proposition, as far as its head
/// tells. A proposition that is taken for one is not read.
pub(super) fn is_type(cx: Cx, st: &Store, t: Tm) -> bool {
    match st.tm_view(t) {
        View::ShapeTy { .. } | View::Sort { .. } => return true,
        View::Var { x } => {
            let x = st.name(x);
            let of = cx.l.iter().rev().find(|(y, _)| y == x);
            let of = of.and_then(|(_, a)| prop_of(a));
            return !of.is_some_and(|a| matches!(st.tm_view(a), View::Sort { u: 0 }));
        }
        _ => {}
    }
    head_const(st, t).is_some_and(|h| {
        matches!(
            h,
            "Nat" | "Bool" | "List" | "Int" | "PSigma" | "Unit" | "PUnit"
        ) || h.ends_with(".model")
            || h.ends_with("::model")
    })
}
