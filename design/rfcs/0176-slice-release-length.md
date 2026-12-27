# RFC 0176: Keep the length of a mutable slice through release

- **Status:** proposed
- **Issue:** issues/slice-release-length.md
- **Supersedes:** none

## Summary

Let an accessor use the [fixed length of a slice](../decisions/slice-length-at-release.md)
when proving what its caller leaves in a loan. Require Core to check
the corresponding equality wherever the slice can change. This
preserves the decisions on [slice lengths](../decisions/slice-lengths-are-usize.md)
and [explicit release proofs](../decisions/accessor-release-proofs.md).

## Motivation

```proverb
fn lend_slice(s: &mut [u32]) -> (r: &mut [u32])
    gives(@(final!(r).len() === r.len()))
{
    &mut s
}
```

Today the compiler reports P0312 at the return. It also reports P0312
if the right side is replaced with zero. Only the first program should
check. Consider a one-element array lent as a slice. Overwriting its
whole range from an empty list would leave the array with one element.
A generic guarantee equating the final array model to the final slice
model therefore needs evidence about length. The borrower never has
the power to shrink that place.

## Design

[Chapter 176](../../spec/176-proposed-slice-release-length.md) gives the
rule. Keep an immutable logical length per loan. At return, a function
with two mutable slice results checks its guarantees with two fresh
snapshots and two corresponding equalities, even if the element types
are the same. A split at `i` yields extents `i` and `n - i`. An accessor
forwarding only the suffix retains the suffix extent. When its caller
releases the suffix the check concerns that extent, before restoration
of the whole slice. Empty ranges work the same way.

A function taking a mutable slice is checked for an arbitrary input
extent. On each normal exit it must restore that extent. If the
function passes on the loan, restoration takes place on release as for
its other final guarantees. Preserve an extent through a join by
parameterizing the join over it, together with the corresponding
length equality. Only compatible holds may join under
`core.check.hold.exit`. Branches returning different places check their
own returns independently. No equality across alternatives is implied.

For `&mut D::Target`, the extent observation travels with the abstract
type until application, where it becomes slice length if the target is
a slice. A generic implementation must preserve the observation even
when it cannot inspect it. An argument position that requires a sized
value excludes slices and its observation is constant. In particular
this places no restriction on overwriting a sized generic value.
Exercise this case with an associated target bound to a slice and to
a sized value before admitting generic callers.

No new syntax is required. A closure that proves a release guarantee
keeps one snapshot binder per mutable result. The equality for each
slice is an ordinary fact available to proof search and to holes in
explicit lemma applications. Proofs of the elements written by a
splice remain the library author's responsibility.

## Rules

| Rule | Examples |
|---|---|
| `core.check.slice-extent` | `litmus/types-slice/release-length.accept.prvb`, `litmus/types-slice/release-length.reject.prvb`, `litmus/types-slice/release-forwarded.accept.prvb`, `litmus/types-slice/release-forwarded.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Every mutable slice argument or result has the same extent obligation, including calls through a trait. |
| Contracts, logic and proofs | Restrict the final snapshot by its own extent. A bound that the length fits usize remains necessary. |
| Ownership and permissions | Check each child before releasing its hold and re-establishing its parent. Origins and disjointness checks remain unchanged. |
| Erasure and runtime behavior | Erase the equality and its proof. The runtime representation and calling convention are unchanged. |
| Modules, compilation and caching | Invalidate checked libraries and stored judgments when the Core check changes. |
| C interoperability | The existing obligation to preserve valid loaned storage includes its extent. No new external entry is needed. |
| Diagnostics | A failed extent obligation is an unproved guarantee, P0312. Identify the loan and the expected length. |
| Trust model and Lean model | Model the premises of return and release together in Lean. Every new fact has a matching obligation. No axiom or trusted list lemma is added. |

## Alternatives

Keep quantifying over all snapshots. This remains conservative but
prevents even the example above. A separate length-indexed slice type
would express the relation with a type parameter at the cost of
changing existing slice APIs. Checking only the accessor definition
would let a bad caller use a guarantee whose premise never held.

## Prior art

Rust's [slice primitives](https://doc.rust-lang.org/std/primitive.slice.html)
allow changing elements through a mutable slice. Reassigning a variable
that holds a reference to a different range changes which place it
names. That operation does not resize the original place.

## Unresolved questions

The [decision issue](../../issues/slice-release-length.md) asks whether
to give proofs this evidence. The recommendation is to check the invariant
at both ends of the loan. First exercise the Lean checker with an empty
range, two different extents, a forwarded subrange, a loop and a
deliberately mismatched release. Compare Core on the same programs.
Then check the two source examples and a whole-array mutable borrow
through a generic call. A proof using another result's extent must fail
unless the two extents are proved equal. The proposed rule has not been
implemented.
