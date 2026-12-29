# GCC rejects a zero-capacity buffer growth path under optimization

- **Kind:** task
- **Status:** open
- **Rules:** `mem.containers`

## Reproduction

In `compiler/crates/testkit/tests/source-runs/validated-text.prvb`, replace
the loop building the input vector in `round_trip` with
`buf.extend_from_slice(&input).or_abort();`. Run the `validated_text`
case in the `source_execution` integration test on x86-64 Linux with GCC.

The optimized C build diagnosed `-Wfree-nonheap-object` on the initial
empty buffer sentinel in the inlined growth path. The generated release
function tests for zero capacity before the call to free. The unoptimized
C execution passed. Check why the compiler still sees the sentinel in
this path and verify the optimized output with sanitizers. Keep the
warning active. The text test builds its input with individual pushes,
which also exercises growth across capacity boundaries.

## Log

### 2026-12-29, work on std text
Observed during the optimized C test with the specialized representation.
