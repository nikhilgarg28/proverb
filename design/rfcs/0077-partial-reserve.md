# RFC 0077: Owning a vector spare-capacity reservation

- **Status:** accepted
- **Issue:** issues/partial-reserve.md
- **Supersedes:** none

## Summary

Reserve permits a mixed spare region until the owner commits it. This operation works with linear elements.

## Motivation

A borrow of a vector must restore empty spare capacity before the caller can use the vector. A read that fills spare slots needs a different owner during construction.

## Design

Move the vector into Reserve. Lend the slots, restore the mixed range, and
commit exactly the known prefix. A short read commits its actual count.
On a failure that wrote nothing commit zero. On a failure that reports a
partial count commit that count or consume the initialized payloads.
Drop of an owning plain reservation cannot repair a moved-out caller.
Deallocation still requires the correct allocator. Validate sparse holes,
abort, early return, destruction and zero-sized elements.

[Chapter 75](../../spec/75-partial.md) gives the precise rules and
ownership conditions. The examples below are requirements. They do not
claim compiler coverage.

## Rules

| Rule | Examples |
|---|---|
| `partial.reserve` | `litmus/partial/reserve.accept.prvb`, `litmus/partial/reserve.reject.prvb`, `litmus/partial/reserve-suffix.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The source type exposes the state a caller can rely on. |
| Contracts, logic and proofs | Snapshot equations preserve order, including the zero-length case. |
| Ownership and permissions | Construction and consumption transfer holdings once. |
| Erasure and runtime behavior | Logical tags and permissions erase. A conversion cannot introduce a payload traversal. |
| Modules, compilation and caching | Track the defining declaration, visibility and referenced contracts as dependencies. |
| C interoperability | No new external ABI eligibility. |
| Diagnostics | Name the missing initialization or outstanding obligation at the use. |
| Trust model and Lean model | See the initialization section of TRUST.md. Compare concrete behavior against recursive semantics. |

## Alternatives

A separate grow_len call cannot justify a previous borrow ending with
a broken invariant. A hidden bitmap would introduce unnecessary stores.

## Prior art

Rust's [MaybeUninit](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html)
and [Vec spare capacity](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.spare_capacity_mut)
expose raw storage. Here the caller discharges initialization obligations
with proofs and retains the consumption obligations of owned payloads.

## Unresolved questions

The owner settled the design on 2026-12-13. Implement in dependency order,
starting with the model and the positive and negative examples. Measure
compile cost and inspect generated writes before making performance claims.
