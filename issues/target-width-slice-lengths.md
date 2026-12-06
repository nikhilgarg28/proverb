# Full target-width slice extents

- **Kind:** task
- **Status:** open
- **Blocks:** arrays and slices with more than 2^32 - 1 elements on 64-bit targets; zero-copy `&str`/`&[T]` across the Rust bridge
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

### 2026-12-06, Rust interop spike

The owner confirmed that `str` and slice lengths should be `usize`, as the
source already says. The Rust bridge needs it too: Rust's `&str` and `&[T]`
are `{ptr, usize}`, so with a u32 extent every `&str` crossing the bridge is
range-checked and repacked, and a `Ref<k, str>` stored inside a Rust
container (`Vec<&str>`) cannot share Rust's layout. With a target-width
extent, Proverb's slice descriptor is Rust's, and those crossings are free.

