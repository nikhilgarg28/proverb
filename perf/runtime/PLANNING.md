# Planning on checked Core

The release driver now plans each statement while the original binders and
proof terms are still available. The [planner](../../compiler/crates/erase/src/chapter13/body/plan.rs)
consumes its decision immediately. This keeps one traversal for planning
and erasure, plus a conservative stability scan for eligible functions.
There is no copied Core program. The packed shared passes and LLVM target
selection still run afterward. The [invariant and policy descriptions](../../compiler/crates/erase/README.md#planning-before-erasure)
apply equally to all backends. The optimization code cannot request new
proofs. It reads checked syntax, compares slot identities and applies a
bounded set of integer implications.

## What changed in each phase?

1. **Guards** uses the checked preconditions before emitting comparisons or
   descending into arms. In [checked_lookup](streams/planning/checked_lookup.prvb),
   `index < count` and `count <= 2097152` rule out the error return.
2. **Semantic** uses scoped facts at branches, calls, local proof bindings
   and loop arrivals. Exact unsigned addition implies the result is at least
   each operand. Wrapping addition lacks this guarantee. A match can select
   its sole possible arm when every other arm begins with checked absurdity.
   Evaluations with observable effects must be preserved.
3. **Compact** drops local order annotations after use while retaining
   parameter facts for the backend. The bounded map goes from seven order
   markers to one and inflate from three to zero. Both keep identical code.
4. **Full** simplifies normalized unsigned coordinates and forwards adjacent
   private array accesses. [normal](streams/planning/normal.prvb) has
   `index < count <= stride`, so the quotient is zero and the remainder
   is the index. [forward](streams/planning/forward.prvb) reads the same
   element it just wrote. This latter rule relies on private storage and
   unchanged slots. LLVM already achieves the same result on this probe.

The reference policy retains the earlier erasure and shared optimizations.
Each column includes the previous one. This isolates the planner from the
existing LLVM and packed rewrites. The driver uses reference erasure for
development and the Lean comparison. Lean agreed on 485 reference programs
under three specialization policies. It does not model these new rewrites.

## Measurements on Linux x86-64 with LLVM 23

| Median per round | Reference | Guards | Semantic | Compact | Full |
|---|---:|---:|---:|---:|---:|
| Erase and link 52 roots, ms | 7.695 | 8.378 | 8.664 | 8.141 | 8.360 |
| LLVM for six programs, ms | 668.733 | 676.747 | 669.437 | 669.291 | 701.283 |
| Prefix scan native, µs/call | 91.558 | 89.335 | 88.255 | 84.738 | 2.764 |
| Prefix scan baseline x86-64, µs/call | 102.058 | 107.307 | 104.708 | 106.188 | 5.213 |

[Erasure](records/planning-erase.csv) uses 25 rotating rounds after one
warmup per checked file. Sum the elapsed times for all roots in each
round, then take the median. The 0.665 ms increase (+8.6%) excludes
elaboration, checking, declaration indexing and serialization. On the scan
alone it was 21.04 to 22.75 µs. The separate medium workspace benchmark
in perf/log.jsonl exercises reference erasure. Its isolated single-thread
before/after pair was 67.85 and 68.50 ms. Parallel times varied from 30.83
to 56.71 ms and the earlier pair overlapped build activity.

[LLVM timings](records/planning-backend.csv) cover the four applications,
normal and padded in fresh processes, with 15 shuffled rounds per case.
Sum lowering (including packing), verification, optimization and object
emission, excluding process startup and frontend work. These populations
differ, so the rows cannot be added to estimate end-to-end compile time.
The backend increase was 4.9% by ratio of medians and 3.6% by median
paired increase. On this shared host even identical input IR showed
variation. Treat the magnitude as uncertain. The scan alone went from
16.15 to 17.47 ms, including vectorization.

### When the contract changes the loop

In [padded](streams/planning/padded.prvb) a circular buffer has room for
the entire prefix. The loop test establishes `i < n`. The checked entry
contract supplies `n <= capacity`, and the stability scan verifies that the
inputs stay unchanged across backedges. Therefore `i % capacity` is `i`
on every executed iteration. A zero capacity implies zero iterations.

LLVM had the parameter assumption and the loop test, yet the reference
loop still used hardware divides. Simplifying the index before erasure
lets LLVM vectorize the contiguous sum. The planner contains no SIMD code.
The [native](records/planning-native.csv) and [baseline](records/planning-x86-64.csv)
objects each matched their own hand-simplified direct-indexing control
byte for byte. Median paired speedups were **29.68×** and **19.29×**
respectively over 21 shuffled rounds of 135 externally supplied calls.
These ratios use paired times, so they differ from ratios of table medians.
Lengths include zero, vector boundaries and 2 MiB, with randomized spare
capacity. The [other input set](records/planning-probes.csv) gave 27.67×
native. In [chunk](streams/planning/chunk.prvb), the loop test alone
sufficed for LLVM to simplify the remainder. Code stayed identical.

### How broadly did that help?

[Object comparisons](records/planning-objects.csv) show identical native
objects across all policies for 43 external kernels and four applications.
Only normal and padded changed out of 52. The [stream](records/planning-streams.csv)
and [JSON](records/planning-json.csv) paired reference/full ratios were
1.004× for the map, 0.994× for DEFLATE, 0.984× for inflate, 1.103× for
structural JSON and 0.972× for decoded JSON. Treat those differences as
noise given the identical code. These tests establish preservation on
the measured set. They provide no evidence of a broad application speedup
or a new advantage over Rust, C or handwritten assembly.

## Reproduce

Use a release toolchain, LLVM 23, an allowed CPU and an unused output
directory. Adjust the example path for a custom Cargo target directory.

```sh
(cd compiler && cargo build --release --locked -p proverb-testkit --example planning)
python3 perf/runtime/streams/planning.py --measure compiler/target/release/examples/planning \
    --cache /tmp/corpora --out /tmp/plan --cpu 2
```

The [runner](streams/planning.py) uses the same [sources](streams/orders.py)
as the scoped order experiment, checks probe outputs against Python,
checks encoder bytes and exercises the existing differential stream and
JSON oracles. The [measurement helper](../../compiler/crates/testkit/examples/planning.rs)
checks each file once. Use `proverb erase --plan reference` or
`--plan facts|guards|semantic|compact|full` to inspect an individual projection.
