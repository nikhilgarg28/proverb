# RFC 0075: Slot and structural partial values

- **Status:** accepted
- **Issue:** issues/partial-values.md
- **Supersedes:** none

## Summary

Provide an ordinary whole value for construction across calls. Convert it in place only with a structural witness and a proof of fullness.

## Motivation

An array of Points can have just the x field of its fifth element set. Code may borrow that field without producing a Point or writing any other cell.

## Design

A slot is the all-or-nothing leaf. An array of slots receives whole values.
An array of Partial<Point> receives fields independently. The checked
relation also admits shallow opening of a whole array to slots, enabling a
library map that takes one source, applies the step and writes one destination
in order. The proof tracks the consumed prefix and the relation on outputs.
An ordinary Partible implementation must satisfy the associated bound.
Matching names and machine sizes do not authorize a private constructor.
Inspect both directions in the model, then each backend, including shared
generic bodies. Reject stale tag facts after a take or exclusive write.

[Chapter 75](../../spec/75-partial.md) gives the precise rules and
ownership conditions. The examples below are requirements. They do not
claim compiler coverage.

## Rules

| Rule | Examples |
|---|---|
| `partial.slot` | `litmus/partial/slot.accept.prvb`, `litmus/partial/slot.reject.prvb` |
| `partial.finish` | `litmus/partial/finish.accept.prvb`, `litmus/partial/finish.reject.prvb` |
| `partial.partible` | `litmus/partial/partible.accept.prvb`, `litmus/partial/partible.reject.prvb`, `litmus/partial/private.reject.prvb` |
| `partial.empty` | `litmus/partial/empty.accept.prvb`, `litmus/partial/empty.reject.prvb` |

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

An unchecked layout cast could forge an invariant. An ordinary element loop
can have a real load and store on every iteration. Preserve its recursive
meaning and check the erased representation before eliminating the conversion.

## Prior art

Rust's [MaybeUninit](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html)
and [Vec spare capacity](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.spare_capacity_mut)
expose raw storage. Here the caller discharges initialization obligations
with proofs and retains the consumption obligations of owned payloads.

## Unresolved questions

The owner settled the design on 2026-12-13. Implement in dependency order,
starting with the model and the positive and negative examples. Measure
compile cost and inspect generated writes before making performance claims.
