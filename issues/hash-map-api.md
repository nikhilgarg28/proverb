# Finish the Rust HashMap API comparison

- **Kind:** task
- **Status:** open
- **Blocks:** claiming full coverage of the Rust standard HashMap API
- **Rules:** `gen.std.map`, `fn.contract.release`

## Goal

Use the [public comparison](../std/rust-api.md#hash-maps) as the inventory.
Track the remaining stable operations against Rust's standard library.
Each operation needs a proof a caller can consume through the spec module
and a refusal test for an invalid use. Cover move-only values.

## Required behavior

* Borrowed `keys`, `values`, `values_mut` and `iter_mut` must be usable
  without allocation. Tie each yielded place to the original map, keep
  keys immutable and account for every released value. Check the
  corresponding iterator traits and early exit. Existing shared `iter`
  yields an entry slice. The consuming cursors have inherent methods.
* Provide optional shared and mutable results for borrowed queries and
  support `get_disjoint_mut`. Require evidence for distinct keys or
  check them before lending. Repeated keys cannot create two mutable
  aliases. A query at a different type needs the Borrow laws.
* Complete occupied and vacant entry operations, including lazy defaults,
  modification and removal. A stale position cannot be used to prove a
  key still occupies it. Preserve the stored representative of equal keys.
* Implement `retain` and `extract_if` with a predicate contract relating
  the old value, any writes and the selection. An interrupted extraction
  must preserve unvisited entries.
* Implement `shrink_to` and `shrink_to_fit` with the allocator and prove
  exact content preservation and the capacity floor. Test empty maps,
  large user minima, refusal and reuse.
* Add `with_hasher`, `with_capacity_and_hasher` and `hasher` for
  BuildHasher, with exact builder identity and stable equivalence
  semantics across growth. Follow the [entropy decision](hash-map-entropy.md)
  for the default constructor. Do not expose raw key material.
* Check construction, extension, equality, cloning, indexing and collection
  conversion traits separately from inherent methods. Record which
  permission and disposal contracts each needs.

## Verification

Compare the stable inherent methods and trait implementations with
`std::collections::HashMap` and its entry types. Keep the list of any
semantic differences visible, including allocation failure, iteration
order, ownership of drained storage and the existing fallible upsert
named `try_insert`. Exercise successful and failing client proofs on
both pointer widths. Cover an equivalent key with a different stored
representation, a custom allocator and partial iterator consumption.

## Log

### 2026-12-29, public API work

The client now exercises reservation, checked membership, mutation,
default insertion, dense iteration, consuming projections and drain.
The [directory proof](hash-map-directory-proof.md) and
[performance work](hash-map-performance.md) are independent tasks.
