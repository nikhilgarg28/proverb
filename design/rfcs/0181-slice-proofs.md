# RFC 0181: Slice snapshots and range proofs

- **Status:** proposed
- **Issue:** issues/slice-proof-api.md
- **Supersedes:** none

## Summary

Give a captured slice the logical operations of its element list. Use one
proposition, `RangeEq`, with three operations on its evidence. A pair of conversions relates that evidence to equality of sublists. A call
like `compose(moved, joined)` infers every list, offset and length.
Both parts are proposals.

## Motivation

A B+ tree copies a suffix out and back. The caller cares about every key
at its original rank. An allocator writes twice and must preserve every
tag outside the same interval. LZ4 needs equality between earlier bytes
to survive a later write. Today each loop rebuilds those proofs from
`kept`, `written`, `congr`, `subst` and `trans`.

## Design

```proverb-loose
logic fn byte<s: Snap<[u8]>, i: Nat>(h: @(i < s.len())) -> Snap<u8> {
    s[i]
}
```

There is one logical list API. Ordinary `List<T>` and the standard
view of a slice snapshot use the same indexing operation and bound.
Write `snap!(dst).len()` for the length and `snap!(dst)[i]` for an
element. The projection to the list is lossless because the other field
is a size proof. A plain list may exceed the machine limit. Recovering
a slice snapshot from it would require evidence.

One length operation matters even to a caller that only reads one byte.
In the [allocator](https://github.com/nikhilgarg28/proverb/blob/codex/crucible/examples/allocators/src/spec.prvb),
a nonempty block must fit before the caller can inspect its head.

```proverb-loose
use std::logical::{List, read_at};

logic fn head(m: List<Snap<u8>>, at: Nat, width: Nat,
    nonempty: @(0 < width), fits: @(at + width <= m.len())) -> Snap<u8> {
    read_at(m, at, _)
}
```

The two premises give `at < m.len()`. A caller can use that bound
with `m[at]` or with the older `read_at` contract. Weakening `fits` to
allow `at + width <= m.len() + 1` makes the read fail.

A separate recursive
definition of `len` forced the allocator to prove that two functions
count the same list before it could state its own invariant. Instead,
`.len()` and both free spellings designate a single operation.

The read of a snapshot still yields the exact element snapshot. For
a byte, `dst[i]` in a proposition already gives its mathematical value.
A custom model can forget fields, so preserving a model alone cannot
establish that a write preserved the stored value. Reserve `.get` for
an optional read. A proved read uses brackets.

### Selecting part of a list

Use `xs.sublist(lo, hi)` for the contents of a half-open interval. Its
type is `List<X>`, so the result already has indexing and every other
list operation. It contains no reference to the original offsets.
A snapshot of bytes selects a `List<Snap<u8>>`. One extra type for each
way to construct a list would require the same operations again.

When callers already know the bounds, ordinary equality suffices.
The following proof uses transitivity directly. No range-specific
transitivity rule is necessary.

```proverb-loose
use std::logical::{List, trans};

logic fn via_page<a: List<Nat>, b: List<Nat>, c: List<Nat>, u: Nat, w: Nat, z: Nat, n: Nat>(
    ab: @(a.sublist(u, u + n) === b.sublist(w, w + n)),
    bc: @(b.sublist(w, w + n) === c.sublist(z, z + n)),
) -> @(a.sublist(u, u + n) === c.sublist(z, z + n)) {
    trans(ab, bc)
}
```

The result is a list, so `congr(ab, |s: List<Nat>| s.sublist(i, j))`
also works for nested selections. To use a range proof this way, call
`to_sublist(ab)` first. It recovers list equality by structural induction
on the two lists using their lengths and the element equalities. This
works without a comparison trait on the elements.

**What equality forgets.** Take two empty lists and select positions
0 through 2 on both. Both selections are empty. Their equality cannot
justify a two-element copy or even a read at position zero. The method
inherits clipping from `take` and `drop`. To recover `RangeEq`, call
`from_sublist(same, left_fits, right_fits)`. Both bounds matter, even
at count zero. The build checks both directions and rejects a destination
that may be short by one. For an API that promises a complete copy,
return `RangeEq` to keep those facts together.

I would give `s[i..j]` the checked version of the same operation in a
separate indexing proposal. It would require `i <= j` and `j <= s.len()`.
This RFC leaves bracket ranges on runtime places alone. The list result
means there is no second sublist receiver to dispatch on.

### A split followed by a merge

The split moved a suffix into a temporary page. The merge copied it
back and preserved the prefix. Each operation has already proved its
own effect. Here is the whole proof that the resulting page agrees
with the original over the combined extent.

```proverb-loose
use std::logical::List;
use std::logical::range_eq::{RangeEq, compose, join};

pub logic fn reassembled<
    before: List<Snap<u32>>, right: List<Snap<u32>>, after: List<Snap<u32>>, cut: Nat
>(
    moved: @(RangeEq(before, cut, right, 0, right.len())),
    kept: @(RangeEq(before, 0, after, 0, cut)),
    joined: @(RangeEq(right, 0, after, cut, right.len())),
) -> @(RangeEq(before, 0, after, 0, cut + right.len())) {
    join(kept, compose(moved, joined))
}
```

Call the result of the inner call `restored`.

* `compose(moved, joined)` follows the same keys through two copies.
  The intermediate list, start and count must agree.
* `join(kept, restored)` puts two adjacent proofs side by side. A gap
  in either page invalidates the proof.
* `at(restored, inside)` proves equality at one rank. If
  `inside: @(j < right.len())`, the call infers `j`. Both reads
  also need physical bounds. These follow from the range limits and
  `inside` once the limits are in scope.

[Chapter 181](../../spec/181-proposed-slice-proofs.md) gives the
signatures and proof bodies. Use `snap!(s)[i]` for an exact element
snapshot and `snap!(s).len()` for its bound. For a page contract
expressed over key models, instantiate the same lemmas with `List<Nat>`. Only the former
proves exact preservation of the stored keys.

### Reuse

A copy loop can construct `RangeEq::ByIndex` directly and grow a prefix
with `join` and a one-element proof. An allocator can keep independent
prefix and suffix proofs and `compose` each across reserve and release.
The fill value inside the allocation is a separate pointwise contract.
For LZ4, use `at` twice on the preserved prefix, then symmetry and
transitivity with the old byte equality. Each client still proves its
own loop invariant. No lemma assumes a copy preserves its source.

## Rules

| Rule | Examples |
|---|---|
| `logic.snapshot.sequence` | `litmus/slice-proof/read.accept.prvb`, `litmus/slice-proof/read.reject.prvb`, `litmus/slice-proof/view.accept.prvb`, `litmus/slice-proof/view.reject.prvb` |
| `std.logical.ranges` | `litmus/slice-proof/compose.accept.prvb`, `litmus/slice-proof/compose.reject.prvb`, `litmus/slice-proof/join.accept.prvb`, `litmus/slice-proof/join.reject.prvb`, `litmus/slice-proof/at.accept.prvb`, `litmus/slice-proof/at.reject.prvb`, `litmus/slice-proof/empty.accept.prvb`, `litmus/slice-proof/empty.reject.prvb`, `litmus/slice-proof/sublist.accept.prvb`, `litmus/slice-proof/sublist.reject.prvb` |

## Interactions

The range proofs use the same `.len()` and `[i]` operations as their
callers. Both accept `X: Logical` on [the polish branch](https://github.com/nikhilgarg28/proverb/pull/973)
with [the list receiver implementation](https://github.com/nikhilgarg28/proverb/pull/993).
[The other list operations](https://github.com/nikhilgarg28/proverb/pull/985)
still need their redundant `Copy` bounds removed. The view uses [proposed RFC 0186](https://github.com/nikhilgarg28/proverb/pull/989).
For a closed snapshot `snapshots(s)` replaces the trait call and consumes
the entire one-step allowance. A function that requires a list cannot take
another step when its argument already projects to a snapshot.

The library API depends on proof argument inference in
[proposed RFC 0088](0088-proof-argument-inference.md). The nested call
uses the stated result of `compose`. No inference from the expected
result or unfolding of `RangeEq` is required. Snapshot projections are
independent of that proposal.

| Area | Effect |
|---|---|
| Types and interfaces | Logical receiver sugar respects closed snapshots and the existing list representation in RFC 0065. No `impl Snap`. |
| Contracts, logic and proofs | Bounds remain proof obligations. Equal models cannot manufacture exact snapshot evidence. |
| Ownership and permissions | No loans, permissions or runtime `T: Copy` bound are introduced by observing a snapshot. |
| Erasure and runtime behavior | Only logical terms are added. Runtime slice methods keep their existing Rust names. |
| Modules, compilation and caching | Record the same dependencies as explicit calls. Check each library proof once and measure the cost to clients. |
| C interoperability | No ABI changes. |
| Diagnostics | Report bounds at the source index and point to the mismatched range endpoint. |
| Trust model and Lean model | Use existing list terms and kernel proofs. No axioms or new trusted reductions. |

## Alternatives

Explicit projection works today. Giving every slice read its element
model would make exact copies harder to specify. A separate snapshot method table
could drift from the list API. Use the single-step lookup of proposed
RFC 0186 with the compiler-owned projection for closed snapshots.
Direct members and ordinary visibility checks still take priority.

A separate logical `Sublist` type could group a list, start and length. Methods on that
value could calculate its end or read an element. A claim that two
ranges agree still needs a relation. Its proof carries exactly the
information needed by `compose`, `join` and `at`.

Keep `s[i]` for reading an element. An equality proof relates two
elements and `at` returns their equality. The runtime `Index` trait
borrows its result and tracks permissions. A logical indexing trait
could be useful across more collections, but these projections need
neither a loan nor general trait search.

### Possible follow-up: methods on evidence

This sketch parses today. Checking the proof receiver is unsupported
(P0300). It is an alternative for a future language change, outside the
two rules proposed here. Write the proof type once in the `impl` header.
The first method delegates to the free lemma above. The second shows
how to write a proof directly.

```proverb-loose
impl<X: Logical, a: List<X>, u: Nat, b: List<X>, w: Nat, n: Nat>
    @(RangeEq(a, u, b, w, n))
{
    pub logic fn compose<c: List<X>, z: Nat>(
        self, next: @(RangeEq(b, w, c, z, n)),
    ) -> @(RangeEq(a, u, c, z, n)) {
        compose(self, next)
    }

    pub logic fn at<j: Nat>(self, inside: @(j < n))
        -> @(a[u + j] === b[w + j])
        needs(@(u + j < a.len()), @(w + j < b.len()))
    {
        let RangeEq::ByIndex @ (_, _, cells) = self;
        cells(j, inside)
    }
}
```

Given `moved: @(RangeEq(before, cut, right, 0, n))`, the receiver
fixes the first two lists, their starts, the count and the element
type. In `moved.compose(joined)`, only the final list and its start
remain to infer from `joined`. A call like `moved.compose(joined).at(inside)`
can use the instantiated result of `compose`. All the same agreement,
adjacency and read obligations apply as for the free lemmas.

I would index methods by the resolved `prop` declaration and method
name. Allow one definition per name in the proposition's defining
crate, with normal visibility. Look at the receiver's stated proposition
before erasing proofs. A client with just `h: @p` for an abstract
`p: Prop` has no such declaration to look up. Do not unfold predicates,
search for an equivalent proposition or dispatch by proof constructor.
The checker can then treat the receiver as the first proof argument
under the existing inference rules. No runtime dispatch is needed.

Allowing a free `logic fn` with `self: @(RangeEq(...))` would instead
require rules for which imported functions count as methods. An
`impl` header keeps method ownership and lookup close to RFC 0006 and
avoids repeating six parameters on every method.

## Prior art

[Verus sequences](https://verus-lang.github.io/verus/verusdoc/vstd/seq/struct.Seq.html)
support logical indexing and subranges. Proverb already has the element
list and keeps a separate size proof in the enclosing snapshot.

## Unresolved questions

[The decision issue](../../issues/slice-proof-api.md) separates receiver
syntax from the library. I recommend both. Prove the lemmas on lists
first, then check elaborated receiver forms against explicit projections.
Compare check time and erased code on the page copy, allocator and LZ4
loops. This proposal changes no existing decision.
