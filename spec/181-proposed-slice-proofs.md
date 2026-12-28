# 181. Slice proofs (proposed)

Proposed by [RFC 0181](../design/rfcs/0181-slice-proofs.md). These rules
are inactive until accepted.

r[logic.snapshot.sequence]
In logical code, for `s: Snap<[T]>`, let `xs = snapshots<T>(s)`.
The following are fixed projections. They apply only to a receiver of that
snapshot type. Resolve each target in
`std::logical` by declaration identity. Read the receiver once.
The result type, arguments and proof obligations are those of the
target. These forms introduce no general coercion or implementation on
a snapshot. Existing runtime place capture is unchanged.

| Expression | Meaning |
|---|---|
| `s.len()`, `s.is_empty()` | `length(xs)`, `length(xs) === 0` respectively |
| `s[i]`, `s.get(i)` | `read_at(xs, i, _)` with proof of `i < length(xs)` |
| `s.take(n)`, `s.drop(n)` | `take_list(n, xs)`, `drop_list(n, xs)` |
| `s.subrange(lo, hi)` | `drop_list(lo, take_list(hi, xs))` |
| `s.push(x)` | `join_at(xs, x, List::Nil)` |
| `s.set(i, x)` | `modify(xs, i, \|_old: Snap<T>\| x)` |
| `s.modify(i, f)` | `modify(xs, i, f)` |
| `s.splice(lo, hi, ys)` | `splice_list(xs, lo, hi, ys)` |
| `s.project(f)` | `project(xs, f)` |

The subrange uses the same total take and drop operations even when
the endpoints are reversed or past the end. An out-of-range set leaves
the list unchanged, as for `modify`. Indexing a captured slice returns `Snap<T>`. List
transformations return lists. They do not produce size certificates.
List receivers retain their existing lookup and `logic.index.list`.
In particular, `get` and `len` on lists remain distinct from the
`read_at` and `length` operations on which snapshot indexing is based.

r[std.logical.ranges]
The proposed module `std::logical::range_eq` exports one proposition and
three checked lemmas. `RangeEq(a, u, b, w, n)` says that the half-open
ranges starting at `u` and `w` both fit and agree at all `n` positions.
The constructor and signatures below specify the API. The bodies show
one implementation. They have no special status in the checker.

```proverb-loose
use std::logical::{List, length, read_at, trans};

pub prop RangeEq<X: Logical + Copy>(a: List<X>, u: Nat, b: List<X>, w: Nat, n: Nat) {
    ByIndex => {
        u + n <= length(a) && w + n <= length(b)
            && forall |i: Nat|
                i < n ==> read_at(a, u + i, _) === read_at(b, w + i, _)
    }
}

pub logic fn compose<
    X: Logical + Copy,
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
        let ab_i: @(read_at(a, u + i, _) === read_at(b, w + i, _)) = left(i, h);
        let bc_i: @(read_at(b, w + i, _) === read_at(c, z + i, _)) = right(i, h);
        trans(ab_i, bc_i)
    })
}

pub logic fn join<
    X: Logical + Copy,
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
    X: Logical + Copy,
    a: List<X>, u: Nat,
    b: List<X>, w: Nat, n: Nat, j: Nat
>(
    same: @(RangeEq(a, u, b, w, n)),
    inside: @(j < n),
) -> @(read_at(a, u + j, _) === read_at(b, w + j, _))
    needs(@(u + j < length(a)), @(w + j < length(b)))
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
