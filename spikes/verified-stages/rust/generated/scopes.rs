// ---- the resolver itself ----

/// how many closed blocks the walk is inside of, after passing a token
///
/// Needs:
/// - `skip < room`
///
/// Gives, for the result `r`:
/// - `r <= skip + 1`
/// - `skip + is(2, kind) <= r + is(1, kind)`
/// - `r > 0 ==> r + is(1, kind) <= skip + is(2, kind)`
fn passed(kind: u32, skip: usize, room: usize) -> usize {
    if kind == 1 {
        if skip == 0 { 0 } else { skip - 1 }
    } else if kind == 2 {
        skip + 1
    } else {
        skip
    }
}

/// is this token the declaration the walk is looking for?
///
/// Gives, for the result `r`:
/// - `r === true ==> kind === 3 && n === name && skip === 0`
/// - `r === false ==> !(kind === 3 && n === name && skip === 0)`
fn hit(kind: u32, n: u32, name: u32, skip: usize) -> bool {
    if kind != 3 {
        false
    } else if n != name {
        false
    } else {
        skip == 0
    }
}

/// Resolves the use of `name` at position `i`: walks backwards to the nearest
/// `let` of that name whose block is still open.
///
/// `ks` and `ns` are the program as logical lists; they are erased. The third
/// and fourth facts say that the slices hold it.
///
/// Needs:
/// - `i <= kinds.len()`
/// - `kinds.len() === names.len()`
/// - `forall |k: Nat| k < kinds.len() ==> kinds[k] === nth(ks, 0, k)`
/// - `forall |k: Nat| k < names.len() ==> names[k] === nth(ns, 0, k)`
///
/// Gives, for the result `r`:
/// - `valid(ks, ns, name, i, r)`
fn resolve(kinds: &[u32], names: &[u32], i: usize, name: u32) -> Option<usize> {
    let mut p = i;
    let mut skip = 0usize;
    while p > 0 {
        let q = p - 1;
        let kind = kinds[q];
        let found_name = names[q];
        let now = passed(kind, skip, i);
        if hit(kind, found_name, name, now) {
            return Some(q);
        }
        p = q;
        skip = now;
    }
    None
}
