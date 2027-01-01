/// Gives, for the result `r`:
/// - `r === true ==> key === wanted && start <= u && u < stop`
/// - `r === false ==> !(key === wanted && start <= u && u < stop)`
fn accepts(key: usize, wanted: usize, start: usize, stop: usize, u: usize) -> bool {
    if key != wanted {
        false
    } else if start > u {
        false
    } else {
        u < stop
    }
}

/// Needs:
/// - `starts.len() === decls.len()`
/// - `stops.len() === decls.len()`
/// - `keys.len() === decls.len()`
/// - `forall |k: Nat| k < decls.len() ==> decls[k] === (x.decl)(k) && decls[k] < usize::MAX`
/// - `forall |k: Nat| k < starts.len() ==> starts[k] === (x.start)(k)`
/// - `forall |k: Nat| k < stops.len() ==> stops[k] === (x.stop)(k)`
/// - `forall |k: Nat| k < keys.len() ==> keys[k] === (x.key)(k)`
/// - `key === (x.query)(u)`
/// - `c: @Collected(x, decls.len(), u)`
///
/// Gives, for the result `r`:
/// - `answer(x, u, r)`
fn lookup(
    decls: &[usize],
    starts: &[usize],
    stops: &[usize],
    keys: &[usize],
    u: usize,
    key: usize,
) -> usize {
    let mut p = decls.len();
    while p > 0 {
        let k = p - 1;
        if accepts(keys[k], key, starts[k], stops[k], u) {
            return decls[k] + 1;
        }
        p = k;
    }
    0
}

/// The caller supplies the positions of the uses in this body, in any order.
/// Output slot i answers uses[i], even when that use has no local declaration.
///
/// Needs:
/// - `starts.len() === decls.len()`
/// - `stops.len() === decls.len()`
/// - `keys.len() === decls.len()`
/// - `forall |k: Nat| k < decls.len() ==> decls[k] === (x.decl)(k) && decls[k] < usize::MAX`
/// - `forall |k: Nat| k < starts.len() ==> starts[k] === (x.start)(k)`
/// - `forall |k: Nat| k < stops.len() ==> stops[k] === (x.stop)(k)`
/// - `forall |k: Nat| k < keys.len() ==> keys[k] === (x.key)(k)`
/// - `uses.len() === queries.len()`
/// - `out.len() === uses.len()`
/// - `forall |i: Nat| i < uses.len() ==> uses[i] === pos(i)`
/// - `forall |i: Nat| i < queries.len() ==> queries[i] === (x.query)(pos(i))`
/// - `forall |i: Nat| i < uses.len() ==> Collected(x, decls.len(), pos(i))`
///
/// Gives:
/// - `final!(out).len() === uses.len()`
/// - `forall |i: Nat| i < uses.len() ==> i < final!(out).len() ==> answer(x, pos(i), final!(out)[i])`
fn resolve_all(
    decls: &[usize],
    starts: &[usize],
    stops: &[usize],
    keys: &[usize],
    uses: &[usize],
    queries: &[usize],
    out: &mut [usize],
) {
    let mut i = 0usize;
    while i < uses.len() {
        let a = lookup(decls, starts, stops, keys, uses[i], queries[i]);
        out[i] = a;
        i += 1;
    }
}

fn main() -> i32 {
    0i32
}
