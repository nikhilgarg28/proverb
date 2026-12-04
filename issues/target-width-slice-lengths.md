# Full target-width slice extents

- **Kind:** task
- **Status:** open
- **Blocks:** arrays and slices with more than 2^32 - 1 elements on 64-bit targets
- **Rules:** `types.primitive`, `types.slice`, `core.check.len`

## Task

The source length and indices are target-width unsigned integers. Slice
views currently store their length in u32. The runtime verifier rejects
longer arrays, and native layout separately enforces its maximum object
size. Widen the slice descriptor consistently across erasure, verification,
and the three backends. Test the boundary, including zero-sized elements.

## Log

### 2026-12-04, PR #73 review

Recorded the difference between source length and stored slice extent.
