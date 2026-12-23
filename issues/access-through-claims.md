# Access to memory through a claim

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0107 (PR #492)
- **Blocks:** merging the build of the Heap, `Box` and `Vec`
- **Rules:** `corp.claim`, `ptr.borrow`, `ptr.offset`, `heap.grant`

## Question

Accept [RFC 0107](../design/rfcs/0107-access-through-claims.md): a
permission reaches memory through a `Claim`, which pairs a Corp's stake
with a state, and two generic functions lend through one. It replaces RFC
0082's `Place`, `PlaceMut`, `via` and `via_mut`.

## Decisions

| | Question | Answer |
|---|---|---|
| A1 | Keep `Place` and `PlaceMut`, whose stakes and frame the compiler computes, or lend through a claim | **Decided 2026-12-23:** lend through a claim |
| A2 | A returned `&mut T` whose right to write is split over several claims | **Decided 2026-12-23:** given up; join the claims first |

## Log

### 2026-12-23, project thread "Remove Core's path matching for heap laws"
Raised because Core recognized std's `Place` implementations by path and
shape. The owner chose claims (05:44Z), knowing A2. The text of the RFC
awaits acceptance.

### 2026-12-23, PR #492
The owner accepted RFC 0107 (09:14Z).
