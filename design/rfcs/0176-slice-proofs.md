# RFC 0176: Slice snapshots and range proofs

- **Status:** proposed
- **Issue:** issues/slice-proof-api.md
- **Supersedes:** none

## Summary

Give a captured slice the logical operations of its element list. Use one
proposition, `RangeEq`, and three operations on its evidence. A call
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

The sequence interface uses the `List` already in a slice snapshot.
There is no conversion to a separate `Seq` type. A caller can use
`snap!(dst).len()` or `snap!(dst)[i]` under the same bound.
The latter retains the exact snapshot. For a byte, `dst[i]` in a
proposition already gives its mathematical value. A custom model can
forget fields, so a proof that a write preserves the model alone cannot
establish that it preserved the stored value.

### A split followed by a merge

The split moved a suffix into a temporary page. The merge copied it
back and preserved the prefix. Each operation has already proved its
own effect. Here is the whole proof that the resulting page agrees
with the original over the combined extent.

```proverb-loose
use std::logical::{List, length};
use std::logical::range_eq::{RangeEq, compose, join};

pub logic fn reassembled<
    before: List<Snap<u32>>, right: List<Snap<u32>>, after: List<Snap<u32>>, cut: Nat
>(
    moved: @(RangeEq(before, cut, right, 0, length(right))),
    kept: @(RangeEq(before, 0, after, 0, cut)),
    joined: @(RangeEq(right, 0, after, cut, length(right))),
) -> @(RangeEq(before, 0, after, 0, cut + length(right))) {
    join(kept, compose(moved, joined))
}
```

Call the result of the inner call `restored`.

* `compose(moved, joined)` follows the same keys through two copies.
  The intermediate list, start and count must agree.
* `join(kept, restored)` puts two adjacent proofs side by side. A gap
  in either page invalidates the proof.
* `at(restored, inside)` proves equality at one rank. If
  `inside: @(j < length(right))`, the call infers `j`. Both reads
  also need physical bounds. These follow from the range limits and
  `inside` once the limits are in scope.

[Chapter 176](../../spec/176-proposed-slice-proofs.md) gives the
signatures and checked proof bodies. Use `snapshots(snap!(s))` for
exact element snapshots. For a page contract expressed over key
models, instantiate the same lemmas with `List<Nat>`. Only the former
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
| `logic.snapshot.sequence` | `litmus/slice-proof/read.accept.prvb`, `litmus/slice-proof/read.reject.prvb` |
| `std.logical.ranges` | `litmus/slice-proof/compose.accept.prvb`, `litmus/slice-proof/compose.reject.prvb`, `litmus/slice-proof/join.accept.prvb`, `litmus/slice-proof/join.reject.prvb`, `litmus/slice-proof/at.accept.prvb`, `litmus/slice-proof/at.reject.prvb`, `litmus/slice-proof/empty.accept.prvb`, `litmus/slice-proof/empty.reject.prvb` |

## Interactions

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
model would make exact copies harder to specify. Forwarding arbitrary
methods would make future imports affect snapshot lookup. Use a fixed
logical surface and review additions alongside the list API.

A logical `Range` could group a list, start and length. It would still
need a relation between two such values. The evidence for that relation
is the natural receiver for `moved.compose(joined)`,
`kept.join(restored)` and `restored.at(inside)`. Today a proof type
cannot be an inherent implementation receiver. Start with single-word
functions in `std::logical::range_eq`. A later method lookup rule could
pass the proof as the first argument to exactly these functions. It
would need to specify visibility and ambiguity before adding syntax.

Keep `s[i]` for reading an element. An equality proof relates two
elements and `at` returns their equality. The runtime `Index` trait
borrows its result and tracks permissions. A logical indexing trait
could be useful across more collections, but these projections need
neither a loan nor general trait search.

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
