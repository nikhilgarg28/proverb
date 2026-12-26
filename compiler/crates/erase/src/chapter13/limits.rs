//! The limits that `needs` puts on a function's integer parameters.

use crate::ir::Limits;
use proverb_core::chapter13::terms::{
    Terms, TmId, View,
    mk::{args_of, as_const},
};
use proverb_core::chapter13::{LogicalTy, NeedsParam};
use proverb_store::terms::{Store, Sym};

/// Each parameter that `needs` compares with a number, and the values that
/// it leaves: `0 < n && n <= 4096` leaves 1 to 4096.
///
/// Only `<`, `<=` and `&&` over unsigned values are read, as written. Any
/// other fact is skipped, so the real values can be fewer, never more.
pub(super) fn limits<'s>(st: &'s Store, needs: &[NeedsParam]) -> Vec<(&'s str, Limits)> {
    let mut found = vec![];
    for need in needs {
        if let LogicalTy::Ty { r#type } = &need.ty {
            read(st, *r#type, &mut found);
        }
    }
    found
        .into_iter()
        .map(|(x, limits)| (st.name(x), limits))
        // A `needs` that takes the name again hides the parameter.
        .filter(|(x, _)| needs.iter().all(|need| need.name != *x))
        .collect()
}

fn read(st: &Store, fact: TmId, found: &mut Vec<(Sym, Limits)>) {
    if let Some(both) = args_of::<2>(st, fact, "And") {
        for part in both {
            read(st, part, found);
        }
        return;
    }
    let Some([low, high]) = args_of(st, fact, "Nat.le") else {
        return;
    };
    let mut narrow = |x, least, most| {
        let i = found.iter().position(|(y, _)| *y == x).unwrap_or_else(|| {
            found.push((x, Limits::ALL));
            found.len() - 1
        });
        let limits = &mut found[i].1;
        limits.least = limits.least.max(least);
        limits.most = limits.most.min(most);
    };
    match (side(st, low), side(st, high)) {
        // x + plus <= n
        (Some((Some(x), plus)), Some((None, n))) => match n.checked_sub(plus) {
            Some(most) => narrow(x, 0, most),
            None => narrow(x, u128::MAX, 0),
        },
        // n <= x + plus
        (Some((None, n)), Some((Some(x), plus))) => narrow(x, n.saturating_sub(plus), u128::MAX),
        _ => {}
    }
}

/// `t` as a number, or as the value of a variable plus a number.
fn side(st: &Store, mut t: TmId) -> Option<(Option<Sym>, u128)> {
    let mut plus = 0u128;
    while let Some([inner]) = args_of(st, t, "Nat.succ") {
        t = inner;
        plus = plus.checked_add(1)?;
    }
    if let View::Nat { n } = st.tm_view(t) {
        let n: u128 = st.digits(n).parse().ok()?;
        return Some((None, n.checked_add(plus)?));
    }
    // An unsigned integer is a `Nat` with the proof that it fits.
    let [number, _, value] = args_of(st, t, "PSigma.fst")?;
    match st.tm_view(value) {
        View::Var { x } if as_const(st, number) == Some("Nat") => Some((Some(x), plus)),
        _ => None,
    }
}
