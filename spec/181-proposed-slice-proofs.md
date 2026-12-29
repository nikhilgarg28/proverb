# 181. Slice proofs (proposed)

Proposed by [RFC 0181](../design/rfcs/0181-slice-proofs.md). These rules
are inactive until accepted. Signatures assume the [logical list
bounds proposal](https://github.com/nikhilgarg28/proverb/pull/985).

r[logic.snapshot.sequence]
A logical `List<T>` has one set of operations whether written directly
or obtained from a view. In logical code the closed type `Snap<[T]>` has
the single compiler-owned view `snapshots<T>(s): List<Snap<T>>`.
Use the one-step argument and receiver selection of proposed RFC 0186.
The standard projection replaces `Project::projection`, consumes the one
permitted step and is identified by declaration identity. It is the
data component of the snapshot, whose remaining component is a proof.
This does not grant a user implementation on a closed type or a generic
`Project` dictionary for snapshots. A plain `List` cannot be passed back
as a snapshot, even if the same list came from a snapshot.

For `xs: List<U>` use the following operations. Receiver syntax on a
snapshot uses `xs = snapshots(s)`, with `U = Snap<T>`. Evaluate the
receiver once. Direct operations take priority. No second implicit
view is attempted. Existing runtime place capture is unchanged.

| Expression | Meaning |
|---|---|
| `xs.len()`, `xs.is_empty()` | the prelude list length, `xs.len() === 0` respectively |
| `xs[i]` | existing logical list indexing with the obligation `i < xs.len()` |
| `xs.take(n)`, `xs.drop(n)` | `take_list(n, xs)`, `drop_list(n, xs)` |
| `xs.sublist(lo, hi)` | `drop_list(lo, take_list(hi, xs))` |
| `xs.push(x)` | `join_at(xs, x, List::Nil)` |
| `xs.set(i, x)` | `modify(xs, i, \|_old: U\| x)` |
| `xs.modify(i, f)` | `modify(xs, i, f)` |
| `xs.splice(lo, hi, ys)` | `splice_list(xs, lo, hi, ys)` |
| `xs.project(f)` | `project(xs, f)` |

Use `.len()` in contracts. The existing free names `length` and `len`
refer to the same standard declaration. A bound written with any of the
three spellings discharges the same index obligation, including an
argument to `read_at`. The compatibility lemma
`foundation::logical::length_is_len` remains available. The values
returned by `read_at` and brackets are related by
`foundation::logical::read_is_get`. Its two proof parameters can now
take the same bound.

`xs.sublist_eq(lo, hi)` proves
`xs.sublist(lo, hi) === drop_list(lo, take_list(hi, xs))` for any
natural endpoints. Only the implementation needs to unfold the method.
A sublist has type `List<U>` and may itself be selected or indexed.

Reserve the method spelling `.get(i)` for a possible optional result.
The existing free function `get` is unchanged. A sublist uses total
take and drop even for reversed or excessive endpoints. An out-of-range
set leaves the list unchanged.
List transformations produce lists without size certificates. A read
from a snapshot yields an exact `Snap<T>` even if `T` has a lossy model.

r[std.logical.ranges]
The proposed module `std::logical::range_eq` exports one proposition and
three operations and two conversions. `RangeEq(a, u, b, w, n)` says that the half-open
ranges starting at `u` and `w` both fit and agree at all `n` positions.
The constructor and signatures below specify the API. The bodies show
one implementation. They have no special status in the checker.

```proverb-loose
use std::logical::{List, trans};

pub prop RangeEq<X: Logical>(a: List<X>, u: Nat, b: List<X>, w: Nat, n: Nat) {
    ByIndex => {
        u + n <= a.len() && w + n <= b.len()
            && forall |i: Nat|
                i < n ==> a[u + i] === b[w + i]
    }
}

pub logic fn compose<
    X: Logical,
    a: List<X>, u: Nat,
    b: List<X>, w: Nat,
    c: List<X>, z: Nat, n: Nat
>(
    ab: @(RangeEq(a, u, b, w, n)),
    bc: @(RangeEq(b, w, c, z, n)),
) -> @(RangeEq(a, u, c, z, n)) {
    let RangeEq::ByIndex @ (a_fits, _, left) = ab;
    let RangeEq::ByIndex @ (_, c_fits, right) = bc;
    RangeEq::ByIndex @ (a_fits, c_fits, |i: Nat, h: @(i < n)| {
        let ab_i: @(a[u + i] === b[w + i]) = left(i, h);
        let bc_i: @(b[w + i] === c[z + i]) = right(i, h);
        trans(ab_i, bc_i)
    })
}

pub logic fn join<
    X: Logical,
    a: List<X>, u: Nat, b: List<X>, w: Nat, m: Nat, p: Nat, q: Nat, n: Nat
>(
    left: @(RangeEq(a, u, b, w, m)),
    right: @(RangeEq(a, p, b, q, n)),
) -> @(RangeEq(a, u, b, w, m + n)) needs(@(u + m === p), @(w + m === q)) {
    let RangeEq::ByIndex @ (_, _, first) = left;
    let RangeEq::ByIndex @ (_, _, second) = right;
    RangeEq::ByIndex @ (_, _, |i, _p| {
        if decide!(i < m) {
            first(i, _)
        } else {
            let j: Nat = i - m;
            let _ix: @(p + j === u + i) = _;
            let _iy: @(q + j === w + i) = _;
            let _same = second(j, _);
            prove!(_) by |g: std::proof::Goal| g.search(names!())
        }
    })
}

pub logic fn at<
    X: Logical,
    a: List<X>, u: Nat,
    b: List<X>, w: Nat, n: Nat, j: Nat
>(
    same: @(RangeEq(a, u, b, w, n)),
    inside: @(j < n),
) -> @(a[u + j] === b[w + j])
    needs(@(u + j < a.len()), @(w + j < b.len()))
{
    let RangeEq::ByIndex @ (_, _, cells) = same;
    cells(j, inside)
}
```

The lists, offsets, lengths and index are logical generics inferred
from the stated propositions of the two proof arguments under
`logic.call.infer.proposition` (proposed RFC 0088). Normal agreement checks still
apply. In particular, `compose` requires the same middle list, offset
and extent. `join` requires adjacency on both sides. The two equalities
in `needs` allow the second proof to name its starts independently.

For `at`, the second argument supplies the relative bound. The caller
must also discharge the two read bounds, either from context or by
unpacking `RangeEq::ByIndex` and using its first two conjuncts with
the relative bound. Empty ranges at the end are valid. No index is
inside an empty range. These lemmas relate logical values only. They
do not prove that a write occurred.

The two conversions below preserve the exact elements. In the reverse
direction the caller must supply both bounds. A clipped sublist may be
shorter than the requested count. No equality of element models or
user-defined comparison can take the place of structural equality.

```proverb-loose
pub logic fn to_sublist<X: Logical, a: List<X>, u: Nat, b: List<X>, w: Nat, n: Nat>(
    same: @(RangeEq(a, u, b, w, n)),
) -> @(a.sublist(u, u + n) === b.sublist(w, w + n)) { .. }

pub logic fn from_sublist<X: Logical, a: List<X>, u: Nat, b: List<X>, w: Nat, n: Nat>(
    same: @(a.sublist(u, u + n) === b.sublist(w, w + n)),
    left_fits: @(u + n <= a.len()), right_fits: @(w + n <= b.len()),
) -> @(RangeEq(a, u, b, w, n)) { .. }
```

The signatures abbreviate ordinary checked proofs. Neither operation
is a primitive or an axiom.
