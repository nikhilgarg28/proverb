# RFC 0189: Proved half-open ranges on logical lists

- **Status:** draft
- **Issue:** issues/logical-list-ranges.md
- **Supersedes:** none

## Summary

Let callers select a logical sublist with `xs[lo..hi]`. Prove that the
requested interval fits. Return a `List` with the same elements as the
`sublist` method of [RFC 0181](https://github.com/nikhilgarg28/proverb/pull/962).
Use one projection when [RFC 0186](https://github.com/nikhilgarg28/proverb/pull/989)
allows it. Neither dependency is accepted by this RFC. This draft adds
one rule for logical lists. It leaves the array and slice accessors of
RFC 0102, the element read of RFC 0065 and the array receiver decision
[on type-level lengths](../decisions/array-trait-lengths.md) intact.

## Motivation

An allocator returns a proof that its prefix was preserved. A B+ tree
moves a suffix through a temporary page. A client can state the common
observation as equality of the bytes or keys in two intervals.

```proverb-loose
use std::logical::{List, trans};

logic fn through_page<a: List<Nat>, b: List<Nat>, c: List<Nat>, cut: Nat, n: Nat>(
    left: @(cut + n <= a.len()), middle: @(n <= b.len()), right: @(cut + n <= c.len()),
    moved: @(a[cut..cut + n] === b[..n]),
    restored: @(b[..n] === c[cut..cut + n]),
) -> @(a[cut..cut + n] === c[cut..cut + n]) {
    trans(moved, restored)
}
```

The human can read the endpoints on one line. Transitivity follows
from equality. For contracts where the caller lacks the bounds, return
`RangeEq` from RFC 0181. It packages both bounds with the pointwise proof.

On `6537054ed` the parser accepts `xs[lo..hi]` in a logical function
returning `List<X>`, but checking it stops at P0300 even with both
bounds. The existing range lowering reads a runtime place's snapshot.
The list in this example is already a logical value.

## Design

```proverb-loose
use std::logical::List;

logic fn part<X: Logical>(xs: List<X>, lo: Nat, hi: Nat,
    ordered: @(lo <= hi), fits: @(hi <= xs.len()),
) -> List<X> {
    xs[lo..hi]
}
```

Use the [proposed rule](../../spec/189-proposed-logical-ranges.md).
The endpoints are naturals. A missing start means zero. A missing end
means the length of this receiver. Equal endpoints at the end are valid.
One past the end is invalid even for an empty result. Reversing the
endpoints also fails. A nested read has to fit the **selected** list.

`xs.sublist(lo, hi)` is total and clips like `take` followed by `drop`.
Bracket notation demands evidence for the full interval. The result is
the same logical term once the obligations have been checked. This
lets an existing equality lemma consume a bracket selection without a
conversion step. The bracket expression must still fail if a goal is
missing, including in a reflexive equality or an unused binding.

There is no new index parameter type or range object. Direct lists have
priority. With RFC 0186, a selected projection to a list suffices.
For example, `snap!(bytes)[lo..hi]` selects a `List<Snap<u8>>` and
preserves exact stored values even if the user's model loses information.
Applying another selection to the result uses the same list rule. An
ordinary range loan such as `&mut bytes[lo..hi]` retains its existing
permissions and checks. No user implementation of `Index` is selected
for this syntax in logic.

## Rules

| Rule | Examples |
|---|---|
| `logic.index.sublist` | `litmus/logical-ranges/select.accept.prvb`, `litmus/logical-ranges/select.reject.prvb`, `litmus/logical-ranges/ends.accept.prvb`, `litmus/logical-ranges/ends.reject.prvb`, `litmus/logical-ranges/nested.accept.prvb`, `litmus/logical-ranges/nested.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Logical receiver and result are lists with the same element type. No additional `Copy` bound. |
| Contracts, logic and proofs | Produce checked order and upper bound evidence using the ordinary hole mechanism. Never use proof search to select the target. |
| Ownership and permissions | No new move, borrow, loan or runtime accessor. |
| Erasure and runtime behavior | Bounds and list expressions are logical. Erase the whole expression. |
| Modules, compilation and caching | Depend on the selected list operations and any one projection exactly as with explicit calls. |
| C interoperability | No ABI change. |
| Diagnostics | Attach failed bound obligations to the interval, identifying the endpoint and selected receiver. |
| Trust model and Lean model | Use the same checked application and list operations as explicit code. No reduction rule, assumption or new Core syntax. |

### Work and verification

Bind the receiver and written endpoints once. Reuse those references
for the bounds, omitted endpoints and result. Record the selected
declaration in the typed term. Avoid copying the previous expression
into each occurrence of the bound. With a chain of selections, copying
the prior tree into both the length and the list argument would produce
exponential output. In an explicit implementation, use local binders
or shared term identities. Require one target lookup per node, at most
two bound obligations and no recursive attempts to project a target.

First check a reference program with explicit `take_list`, `drop_list`
and `view_length`, including an invalid middle step and invalidation of
a supporting bound. Then compare the real notation with the method
under the same assumptions. Exercise plain and projected lists, chained
calls, half-open and omitted endpoints and downstream clients in the
three example programs. Double selected intervals from 16 to 128. Count
typed nodes, distinct Core nodes and serialized bytes for success and
failure. Measure fresh, unchanged and edited checks with one worker.
Review growing cost per selection before enabling the feature. Preserve
the existing compile-time and incremental gates.

## Alternatives

* Keep the explicit method. A total selection is useful, but a contract
  promising a complete copy must remember the two bounds separately.
* Give `sublist` the same bounds. This makes all requests exact, at the
  cost of a less convenient operation when clipping is intentional.
* Introduce `LogicalIndex<I>` now. It could cover matrices, maps or
  user-defined intervals. It would also require defining result typing,
  missing keys, coherence and endpoint syntax independently of this use
  case. All our current receivers either are lists or have one lossless
  projection to a list. A second kind of collection would be a useful
  test for a general trait.
* A distinct `Sublist` record could retain the original positions and
  fit proofs. Equality of such records would include those positions.
  Clients comparing different pages need equality of contents.

## Prior art

[Rust slice indexing](https://doc.rust-lang.org/std/primitive.slice.html)
uses the same half-open syntax for a borrowed result. Here the result is
a logical value and the bounds are proved at the use.
[Verus sequences](https://verus-lang.github.io/verus/verusdoc/vstd/seq/struct.Seq.html)
offer logical indexing and a subrange operation. This proposal uses the
same list type for both the original sequence and its sublists.

## Unresolved questions

[The decision](../../issues/logical-list-ranges.md) covers strict
brackets versus total selection and whether dispatch requires a new
trait. I recommend proved brackets and a single list target. This
proposal excludes inclusive ranges, projections beyond one step and
any changes to runtime indexing.
