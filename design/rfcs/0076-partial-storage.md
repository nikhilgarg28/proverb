# RFC 0076: Heap storage as a range of slots

- **Status:** accepted
- **Issue:** issues/partial-storage.md
- **Supersedes:** none

## Summary

Refine the memory vocabulary of chapter 9. The heap charter carries typed slot snapshots. Preserve allocation and logical cell identities.

## Motivation

A buffer with a live prefix and spare capacity must be able to accept a read that initializes only part of the capacity.

## Design

Use Storage and StorageRange behind the public records. Split and append
partition the ordered slot list and the same identity interval. UninitRange
uses repeat(Empty, length) and Range uses map(Full, values). Their wrappers
must reprove the public state equations at restoration. Recheck fungibility
by common-identity agreement rather than assuming a unit snapshot for Uninit.
The charter in the RFC 0061 draft must account for the typed empty state
and the stored holdings. A change of type consumes exclusive authority.
Public init and take use slot access. The allocator still owns its ledger.

[Chapter 75](../../spec/75-partial.md) gives the precise rules and
ownership conditions. The examples below are requirements. They do not
claim compiler coverage.

## Rules

| Rule | Examples |
|---|---|
| `partial.storage` | `litmus/partial/storage.accept.prvb`, `litmus/partial/storage.reject.prvb` |
| `partial.cell` | `litmus/partial/cell.accept.prvb`, `litmus/partial/cell.reject.prvb` |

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

Duplicating the two states as separate primitive families cannot express
a mixed range directly. Using deep companions everywhere couples ordinary
allocation to structural derivation. Fractional retyping conflicts with
agreement on one stored logical type.

## Prior art

Rust's [MaybeUninit](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html)
and [Vec spare capacity](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.spare_capacity_mut)
expose raw storage. Here the caller discharges initialization obligations
with proofs and retains the consumption obligations of owned payloads.

## Unresolved questions

The owner settled the design on 2026-12-13. Implement in dependency order,
starting with the model and the positive and negative examples. Measure
compile cost and inspect generated writes before making performance claims.
