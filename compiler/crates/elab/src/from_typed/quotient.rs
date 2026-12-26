//! What a `Nat` quotient `a / m` or a remainder `a % m` gives where it is
//! written (owner decision of 2026-12-10: `%` acts as a call whose `gives`
//! carry the facts; no rule yet).

use super::term::{any, each, has_loose, tm};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel as k;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::terms::Store;

type Tm = c::Tm;

/// Whether `t` names a quotient at all.
pub(super) fn divides(st: &Store, t: Tm) -> bool {
    any(st, t, &mut |t| {
        matches!(mk::as_const(st, t), Some("Nat.mod" | "Nat.div"))
    })
}

/// The quotients `a / m` and `a % m` written in `t` that mention no
/// variable bound inside `t`, as `(a, m)`, each pair once, in the order
/// met.
pub(super) fn quotients(st: &Store, t: Tm) -> Vec<(Tm, Tm)> {
    let mut out = vec![];
    each(st, t, parts, &mut |t| {
        if let View::App { f, a: m } = st.tm_view(t)
            && let View::App { f: op, a } = st.tm_view(f)
            && let View::Const { name, .. } = st.tm_view(op)
            && matches!(st.name(name), "Nat.mod" | "Nat.div")
            && [a, m].into_iter().all(|t| operand(st, t))
            && !out.contains(&(a, m))
        {
            out.push((a, m));
        }
        false
    });
    out
}

/// The parts a quotient is looked for in.
fn parts(st: &Store, t: Tm) -> Vec<Tm> {
    match st.tm_view(t) {
        View::App { f, a } => vec![f, a],
        View::Lam { domain, body } | View::Pi { domain, body } => vec![domain, body],
        View::LetE { ty, value, body } => vec![ty, value, body],
        View::Field { t, .. } | View::IsBool { t, .. } => vec![t],
        _ => vec![],
    }
}

/// Whether the facts may name `t`: it has no loose binder, and is made of
/// names, applications, functions and fields only.
fn operand(st: &Store, t: Tm) -> bool {
    let mut plain = !has_loose(st, t);
    each(st, t, parts, &mut |t| {
        plain &= matches!(
            st.tm_view(t),
            View::Var { .. }
                | View::Bound { .. }
                | View::Const { .. }
                | View::Nat { .. }
                | View::Sort { .. }
                | View::Now { .. }
                | View::App { .. }
                | View::Lam { .. }
                | View::Pi { .. }
                | View::Field { .. }
        );
        !plain
    });
    plain
}

/// What `a % m` and `a / m` give, as `(proposition, proof)`: the
/// remainder is below a positive divisor (outright when the divisor is a
/// positive numeral), and `a = (a / m) * m + a % m`, by the prelude's
/// `Nat.mod_lt` and `Nat.div_mod_eq`.
pub(super) fn gives(st: &mut Store, a: Tm, m: Tm) -> [(Tm, Tm); 2] {
    let positive = match st.tm_view(m) {
        View::Nat { n } => st.name(n).bytes().any(|b| b != b'0'),
        _ => false,
    };
    facts(st, a, m, positive)
}

/// [`gives`] for a divisor known positive, such as a power of two at a
/// numeral, whose `1 <= m` the kernel decides by computing.
pub(super) fn gives_positive(st: &mut Store, a: Tm, m: Tm) -> [(Tm, Tm); 2] {
    facts(st, a, m, true)
}

/// What the run-time `a / m` or `a % m` gives, `nonzero` a proof of `m !=
/// 0`: `a / m <= a` or `a % m < m`, as its proposition and proof. A program
/// has many divisions, so both are built in the store, where the operands
/// are shared.
pub(super) fn of_operation(st: &mut Store, op: c::ArithOp, a: Tm, m: Tm, nonzero: Tm) -> (Tm, Tm) {
    let div = op == c::ArithOp::Div;
    let lemma = mk::c(st, if div { "Nat.div_le" } else { "Nat.mod_lt" }, &[]);
    let proof = mk::apps(st, lemma, [a, m]);
    if div {
        let quotient = k::nat_op(st, "Nat.div", a, m);
        return (k::nat_le(st, quotient, a), proof);
    }
    let positive = mk::c(st, "Nat.pos_of_ne_zero'", &[]);
    let positive = mk::apps(st, positive, [m, nonzero]);
    let rest = k::nat_op(st, "Nat.mod", a, m);
    (k::nat_lt(st, rest, m), mk::app(st, proof, positive))
}

/// What the run-time `a & b` gives: the one fact `a & b <= a && a & b <= b`,
/// as its proposition and proof.
pub(super) fn of_and(st: &mut Store, a: Tm, b: Tm) -> (Tm, Tm) {
    let both = k::nat_op(st, "Nat.land", a, b);
    let [left, right] = [a, b].map(|side| k::nat_le(st, both, side));
    let proof =
        tm!(st, ["And.intro" left right ["Nat.land_le_left" a b] ["Nat.land_le_right" a b]]);
    (tm!(st, ["And" left right]), proof)
}

fn facts(st: &mut Store, a: Tm, m: Tm, positive: bool) -> [(Tm, Tm); 2] {
    let one = c::terms::mk::nat(st, 1);
    let r = tm!(st, ["Nat.mod" a m]);
    let below = tm!(st, ["Nat.le" ["Nat.succ" r] m]);
    let lemma = tm!(st, ["Nat.mod_lt" a m]);
    // For a positive divisor the fact holds outright, its premise `1 <= m`
    // decided by the kernel (`Nat.ble.sound 1 m rfl`).
    let below = if positive {
        let decided = tm!(st, ["Eq.refl" @[1] ["Bool"] ["Bool.true"]]);
        (below, tm!(st, [lemma ["Nat.ble.sound" one m decided]]))
    } else {
        (tm!(st, [pi ["Nat.le" one m] below]), lemma)
    };
    let sum = tm!(st, ["Nat.add" ["Nat.mul" ["Nat.div" a m] m] r]);
    let split = tm!(st, ["Eq" @[1] ["Nat"] a sum]);
    [below, (split, tm!(st, ["Nat.div_mod_eq" a m]))]
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_core::chapter13::terms::mk;

    #[test]
    fn a_quotient_under_a_binder_is_met_where_it_names_no_bound_variable() {
        let st = &mut c::new_store();
        let [a, b] = ["a", "b"].map(|x| mk::var(st, x));
        let ten = mk::nat(st, 10);
        // `a / 10` twice, `b % a`, and a quotient of the bound variable
        let t = tm!(st, [fun ["Nat"] ["Nat.add"
            ["Nat.add" ["Nat.div" a ten] ["Nat.mod" {0} ten]]
            ["Nat.add" ["Nat.mod" b a] ["Nat.div" a ten]]]]);
        assert_eq!(quotients(st, t), [(a, ten), (b, a)]);
        // a `let` is not an operand the facts name
        let bound = mk::let_e(st, a, a, a);
        let t = tm!(st, ["Nat.div" bound ten]);
        assert_eq!(quotients(st, t), []);
    }

    #[test]
    fn only_a_positive_numeral_drops_the_premise() {
        let st = &mut c::new_store();
        let [a, m] = ["a", "m"].map(|x| mk::var(st, x));
        for (divisor, outright) in [("0", false), ("10", true)] {
            let n = mk::nat(st, divisor);
            let [(below, _), _] = gives(st, a, n);
            assert_eq!(matches!(st.tm_view(below), View::App { .. }), outright);
        }
        let [(below, _), _] = gives(st, a, m);
        assert!(matches!(st.tm_view(below), View::Pi { .. }));
    }
}
