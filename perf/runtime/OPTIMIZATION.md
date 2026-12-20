# Planning optimizations before LLVM lowering

The [threshold study](THRESHOLDS.md) implements the first two patterns
below. The [window study](WINDOWS.md) adds peak counting and small filters.
The original census here predates the four new external workloads.

The [shared stage](../../compiler/crates/codegen/README.md#planning-optimizations-on-verified-runtime-ir)
builds one plan per eligible function from verified runtime IR. It describes legal
replacements without editing the original program. The backend decides
whether to use them. This change preserves the previous generated code
on all 34 benchmark programs. Its purpose is to make the next optimizations
cheaper to develop and review.

For example, a dot product can have both an affine fill and a closed
reduction plan. The reduction references the fill by its statement ID.
Both use the same counter, exit, increment and wrapping arithmetic facts.
LLVM can choose the whole reduction at 1,088 elements. At 1,089 it can
accelerate the fill, finish its scalar tail and retain the original
consumer. If the caller reads an array after the sum, full fusion is
also unavailable. These decisions require no proof search.

## What the planner sees

The [census](records/planning-census.csv) examines 34 public kernels and
six private kernels with external inputs. Across 127 selected functions,
40 pass the initial planning filter. Fifteen of 40 programs have at least
one candidate. Candidate counts overlap and precede CPU and size checks.

| Candidate | Count | Programs |
| --- | ---: | --- |
| Affine fill | 9 | blur, buckets, crossings, deviations, dot, matmul, peaks, quicksort, smooth |
| Fused products of two generated streams | 1 | dot |
| Sum of absolute differences | 5 | edges, external adjacent, distance, high and low |
| Unsigned byte products | 1 | external product |

The distinction matters. The quicksort fill has 512 elements, below the
current 1,024-element prefix threshold. The external wide kernel fails the
byte bound. The broad suite's separate wide kernel is a seven-tap filter.

## Cost and validation

The baseline is [8a3ea16ba](https://github.com/nikhilgarg28/proverb/commit/8a3ea16bab5c9620049f83d74a63a5c1923b0379).
These runs used release builds on a shared AMD EPYC 9V74, native CPU,
LLVM 23 from rustc and GCC 14.2. Each source has a separate driver process.

* The [planning probe](proofs/plans.rs) times the selected functions of
  each program in memory. The median across the 40 programs was **1.36 µs**
  when recomputing and **56 ns** with the same verified image. Across the
  15 with candidates it was 1.75 µs and 53 ns. Each row gives the median
  of 21 batches of 512 traversals. The probe checks reuse and includes the
  eligibility scan. It excludes verification, patching, target selection
  and emission. It measures a warm in-process API, so it cannot predict
  an end-to-end edit latency improvement.
* The [34-program build comparison](records/planning-builds.csv) has
  seven alternating pairs per program after warmup. All 238 pairs have
  identical object hashes. The new `runtime-ir-optimize` timer includes
  target selection, lookups and cold allocations. Its median was **5.95 µs**
  per build and its 95th percentile was **11.05 µs**. This is summed worker
  time already counted inside `codegen-llvm`. Vector constant construction
  and IR formatting still count as emission.
* Other builds and tests overlapped this first run. Median paired wall
  and process times rose 5.2% and 5.0%. The [four-kernel runtime run](records/planning-loaded.csv)
  and [external run](records/planning-external.csv) also show substantial
  timing noise. The four generated kernels each passed 83 inputs and the
  six external kernels each passed 78. Disassembly matched the baseline
  for all ten, excluding temporary object paths. The external adapter
  swaps backend sources using the same locked dependencies for both builds.
  The public builds compare two complete drivers.
* In a [repeat with other tests stopped](records/planning-repeat.csv),
  40 alternating pairs across dot, edges, buckets and crossings had
  median paired changes of −1.85% wall time and −0.09% process time.
  Median lowering rose from 0.269 to 0.299 ms including 7.03 µs of
  planning. Lowering was slower in 27 of 40 pairs. Treat this as a
  small possible lowering cost. The four-case repeat does not settle
  the whole-suite compile-time difference. No end-to-end speedup is
  established.

The Lean comparison covered 307 executable programs and 2,082 backend
runs with zero disagreements. It skipped 64 fixtures. The LLVM-specific
tests passed on versions 19 and 23. The reduction tests also exercise
changed shifts, live outputs, mismatched trip counts, partial vectors and
short inputs. Widening the byte bound to 511 and suppressing direct-caller
invalidation in a temporary build each triggered its corresponding test.

## Other backends

The [Cranelift whole-program path](../../compiler/crates/backend_cranelift/src/lib.rs)
and [C emitter](../../compiler/crates/backend_c/src/lib.rs) already accept
`Prepared`. Neither requests plans today. The first experiment for both
is a scalar dot reduction that streams values directly from the recurrence.
It could avoid both 1,024-element temporary arrays and their reads. Keep
the wrapping operations and measure against the current backend. For C,
also compare against an optimizing C compiler's original two-loop output.
Losing vectorization can outweigh the saved memory traffic.

The [Cranelift incremental unit path](../../compiler/crates/codegen/src/unit.rs)
has a different boundary. A unit imports names and signatures, and can
reuse its object when a callee's body changes. Start with facts local to
the unit, computing them after localization. A rule that inspects an
imported wrapper's body would also have to track that dependency in the
object cache key. Reusing a whole-program plan blindly would risk stale
code. Leave the edit path opt-in until both build and execution costs are
measured.

## Next patterns to try

In the [17-round repeat](records/planning-hand.csv), the two largest
remaining gaps to handwritten code were buckets (3,298 vs 980 ns) and
crossings (784 vs 296 ns). Proverb was already faster than both Rust and
GCC on these inputs. The same ranking appears in the
[prior measurements](records/reduction-generated.csv). These gaps set
priorities. They do not predict the speedup of a general implementation.

Start with two reusable descriptions of a consumer. One maps a value
through a pure expression before a reduction. The other reads a fixed
window with explicit offsets and boundary behavior. Both must account for
every use of a producer, preserve checked failure behavior and reject
observable temporary storage. No rule should depend on source names, a
particular generator or the four constants in a benchmark.

| Priority | Family and evidence | Implementation and rejection tests |
| --- | --- | --- |
| 1 | Classify and sum. [Buckets](broad/buckets.prvb) builds a 48 KiB array. Proverb, Rust and GCC all materialize it and use compares and blends. [Assembly](hand/buckets.S) extracts two bits and uses a register permutation. | Fuse an independent map and a modular sum first. For equal power-of-two partitions of a known unsigned range, try a shift and a small constant table. Test unequal cuts, both endpoints of each interval, an escaping array and an effectful branch. Compare with simple vector selects. |
| 2 | Count predicates across adjacent samples. [Crossings](broad/crossings.prvb) materializes 16 KiB in all three compilers. [Assembly](hand/crossings.S) packs predicates, shifts with a carried bit, XORs and counts set bits. [Peaks](broad/peaks.prvb) combines two comparisons. | Represent a mask and the exact valid lanes. Carry the previous predicate for crossings, exclude a synthetic first edge and mask the tail. Keep strict versus non-strict comparisons for peaks. Test plateaus, 0/1 elements and changes exactly at vector boundaries. |
| 3 | Small sliding filters. [Smooth](broad/smooth.prvb), [blur](broad/blur.prvb) and [wide](broad/wide.prvb) use three, five and seven taps. | Reuse a loaded block with a small overlap. Byte samples and positive coefficient sums of 4, 16 and 16 give maxima of 1,020, 4,080 and 4,080 before each shift. Try 16-bit intermediates and preserve per-output truncation. Reject out-of-range taps, unaccounted writes or a larger coefficient sum. [Diffusion](broad/diffusion.prvb) needs a separate pass-dependence check. |
| 4 | Fuse a producer with just its first consumer. [Deviations](broad/deviations.prvb) computes a mean before a second pass. | Accumulate while filling and retain the array or store narrower values when the range permits. Never compute deviations using a partial mean. Check a second reader, a changed divisor, wraparound and an edited helper. |
| 5 | Ordered and collision-prone accumulations. [Histogram](histogram/idiomatic.prvb) updates bins and computes an ordered checksum. [Matmul](matmul/idiomatic.prvb) uses the same checksum form. | Try per-lane bins with an exact final merge only for independent modular additions. For a checksum of the form `h = a*h + x`, combine ordered blocks by affine composition. Test repeated bins, order reversal, even multipliers and a live intermediate checksum. |
| 6 | Segment summaries. [Segments](broad/segments.prvb) computes the longest run above a cutoff. | Combine prefix length, suffix length, best run and block length in order. Test a run spanning several blocks and an all-true tail. Keep [queue](broad/queue.prvb) as a negative control because each admission changes the next decision. |

Before enabling either leading family, compare direct LLVM vectors against
the handwritten kernel and ordinary lowering. Include externally supplied
random, constant, alternating and highly skewed data, nonmultiple lengths
and untouched holdouts. Report object size, compile work and matched input
answers alongside speed. A gain on the generated stream alone is weak
evidence for a default rule.

## Reproduction

Build and save the old release driver before switching revisions. Set
`OLD` and `NEW` to absolute executable paths and `PROVERB_LLVM_LIBRARY`
to the LLVM 23 shared library. From the repository root on an AVX-512
machine, choose available logical CPUs for pinning.

```sh
P=perf/runtime/proofs
taskset -c 2 python3 "$P/plans.py" "$NEW" > census.csv
taskset -c 0 python3 "$P/costs.py" "$OLD" "$NEW" --all --analysis --cpu-time --rounds 7 > builds.csv
python3 "$P/hand.py" "$NEW" --before "$OLD" --cpu 4 --rounds 17 --assembly-dir generated > generated.csv
python3 perf/runtime/external/run.py "$NEW" --before 8a3ea16ba --cpu 4 --rounds 13 --assembly-dir external > external.csv
taskset -c 0 python3 "$P/costs.py" "$OLD" "$NEW" --only edges dot buckets crossings --analysis --cpu-time --rounds 10 > repeat.csv
```
