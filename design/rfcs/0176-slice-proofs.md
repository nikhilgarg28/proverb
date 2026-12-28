# RFC 0176: Slice snapshots and range proofs

- **Status:** proposed
- **Issue:** issues/slice-proof-api.md
- **Supersedes:** none

## Summary

Give a captured slice the logical operations of its element list. Add
checked lemmas in `std::logical` for copying, extending and preserving
ranges. Both parts are proposals. No compiler or library change ships
with this RFC.

## Motivation

A B+ tree copies a suffix out and back. The caller cares about every key
at its original rank. An allocator writes twice and must preserve every
tag outside the same interval. LZ4 needs equality between earlier bytes
to survive a later write. Today each loop rebuilds those proofs from
`kept`, `written`, `congr`, `subst` and `trans`.

## Design

```proverb-loose
logic fn byte(s: Snap<[u8]>, i: Nat, h: @(i < s.len())) -> Snap<u8> {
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

[Chapter 176](../../spec/176-proposed-slice-proofs.md) lists the signatures
and definitions. Here are calls in proof code, with bounds filled by
`_` and named inputs denoting proofs from the preceding operations.
`a`, `b` and `c` below are logical lists, obtainable with
`snapshots(snap!(s))`. Read bounds follow from the unpacked range and frame limits.

```proverb-loose
let ab = copy_range(a, start, b, 0, n, _, _, copied);
let ac = compose_ranges(a, start, b, 0, c, dest, n, ab, bc);
let Run::At @ (left, right, cells) = ac;
let cell = range_at(a, start, c, dest, n, j, ac, _)(_, _);

let f = unchanged_outside(a, i, value, _);
let b1 = modify(a, i, |_old: X| value);
let prefix = preserve_prefix(a, b1, i, 1, k, f, _);
let longer = extend_prefix(a, b, k, prefix_k, _, _, next);
let both = compose_outside(a, b, c, i, n, reserved, released);
let Outside::At @ (size, fits, same) = both;
let old_pair = preserve_relation(a, c, i, n, p, q, both, _, _, _, _, eq)(_, _);
let cleared = fill_range(c, i, n, zero, _, filled);
```

For a split and merge, take `start = dest = cut`. Compose the two
suffix copies, then use `range_at` at the desired relative index.
For allocation, use `both` outside the span and `cleared` inside it.
For a copy loop, use `extend_prefix` after separately proving that earlier
positions survived. No strategy needs to guess which lists to compose.

## Rules

| Rule | Examples |
|---|---|
| `logic.snapshot.sequence` | `litmus/slice-proof/read.accept.prvb`, `litmus/slice-proof/read.reject.prvb` |
| `std.logical.ranges` | `litmus/slice-proof/compose.accept.prvb`, `litmus/slice-proof/compose.reject.prvb` |

## Interactions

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
