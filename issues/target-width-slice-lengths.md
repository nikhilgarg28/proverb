# Full target-width slice extents

- **Kind:** task
- **Status:** closed
- **Closed by:** the build pull request described in the last log entry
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

### 2026-12-25, storing the length as a `usize`

The owner asked for it. The C, Cranelift and LLVM backends store, pass and
read a `usize`, and the verifier limits an array's length only where a
`usize` has 32 bits. Erasure already gave `len()` as a `usize`. Slices of
more than 2^32 elements without bytes run on all three backends in the
testkit's `array_slice` tests. Native layout still refuses a value of more
than 2^31 - 1 bytes, so a longer slice of other elements needs memory from
an allocator or from C.

LLVM is told that a slice has at most `isize::MAX` bytes of elements, which
`mach.value.size` gives for every value. Without that a search with a second
counter beside its index ran 18 times slower than with 32-bit lengths.
