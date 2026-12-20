# Fusing threshold reductions in LLVM

The two largest assembly gaps in the [planning survey](OPTIMIZATION.md)
were a weighted classification and a count of threshold crossings.
Both now run directly on generated values. The same rules also work
on arrays supplied by a caller, including uneven classes and cutoffs
away from the midpoint. Only the LLVM backend selects these plans.

## Measurements

The baseline is [305faabbd](https://github.com/nikhilgarg28/proverb/commit/305faabbde15541b1eb8db6daaf02a16d8e0b837).
Median nanoseconds per call, rounded, on one pinned logical CPU of a
shared AMD EPYC 9V74. These are 21 shuffled rounds with independent
answer checks. The last column is the median paired ratio of previous
time to new time. Ratios can differ from ratios of the displayed medians.

| Generated stream | Before | Proverb | Rust | GCC | Hand | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| [Weights](broad/buckets.prvb) | 2,529 | 700 | 9,320 | 16,320 | 673 | 3.57× |
| [Crossings](broad/crossings.prvb) | 787 | 205 | 3,189 | 5,541 | 231 | 3.59× |

Both beat the previous compiler, Rust and GCC in 21/21 rounds. The new
compiler beat the handwritten version in 7/21 and 17/21 respectively.
These results support parity on this host. They do not establish a
consistent lead over hand tuning. [Raw samples and code sizes](records/threshold-generated.csv).

A [31-round confirmation](records/threshold-confirm.csv) after other
validation finished found paired speedups of 3.43× and 3.45×. Weights
measured 753 ns for Proverb and 741 ns for assembly. Crossings measured
217 and 261 ns. Both kernels beat Rust and GCC in all 31 rounds.

| Caller-supplied words | Input | Before | Proverb | Rust | GCC | Hand | Speedup |
|---|---|---:|---:|---:|---:|---:|---:|
| [Weights](external/classify.prvb) | Random | 731 | 322 | 728 | 939 | 322 | 2.30× |
| | Constant | 702 | 275 | 696 | 864 | 287 | 2.53× |
| | Alternating | 712 | 307 | 706 | 913 | 301 | 2.35× |
| | Skewed | 661 | 263 | 642 | 808 | 270 | 2.45× |
| [Crossings](external/changes.prvb) | Random | 751 | 407 | 1,007 | 787 | 414 | 2.13× |
| | Constant | 743 | 493 | 973 | 761 | 491 | 1.54× |
| | Alternating | 761 | 397 | 938 | 768 | 398 | 1.95× |
| | Skewed | 658 | 437 | 885 | 719 | 421 | 1.51× |

Each external case uses a warm 8,192-word array. Constant inputs are
zero, alternating inputs switch between zero and the maximum word, and
skewed inputs have one random word every 64 elements. Every median is
within 5% of [hand assembly](external/peer.S). The generated-stream
speedups include eliminating the temporary array. The external cases
have no generator or temporary array to remove. Input setup and validation
are outside the timing loop. These results say little about memory
bandwidth for cold arrays. The [adapter](external/run.py) uses the private
shared-array ABI and compares the old and new backend sources with the
same locked dependencies. [Raw samples](records/threshold-external.csv).

## From source to instructions

* The [recognizer](../../compiler/crates/codegen/src/optimize/reduce/threshold.rs)
  checks the entire function, including the zero accumulator, counter,
  assignments, branch exits, uses and return. It consumes existing proved
  increments, wrapping operations and type information. There is no solver
  call or new proof. [LLVM selection and safety conditions](../../compiler/crates/backend_llvm/README.md#closed-reductions)
  are separate from matching. Unsupported cases keep ordinary lowering.
* For a shifted sample, move the comparison cutoff back to the original
  word when it fits. For example, comparing the high byte with 64, 128
  and 192 only requires the two highest bits. The generated loop uses
  four shifts and four `vpermd` lookups per 64 samples. The uneven
  external case uses three bits and weights `[17, -5, -5, -5, 53, 53, 53, 9]`
  modulo 2³². Rust and GCC kept the 48 KiB temporary and compared and
  blended weights in the generated example.
* The generated crossing loop uses four `vpmovd2m` instructions and packs
  64 predicates. The external case uses unsigned comparisons against
  the off-center cutoff instead. A funnel shift carries the preceding
  block's final predicate into bit zero. XOR and `popcnt` count transitions.
  Seeding with the first bit excludes a fictitious leading edge. In the
  generated example Rust and GCC kept a 16 KiB array.
* The [42-program census](records/threshold-plans.csv) identifies exactly
  four threshold plans. It includes two distinct wide kernels, one from
  the broad suite and one from the external suite.

## More unrolling

The [experiment](proofs/hand.py) runs O3 again on optimized IR, changing
only the loop unroll request. The repeat control retained the original
assembly for all three kernels. Each loop already processes 64 elements.
The table gives entry sizes in bytes and the median paired time relative
to the repeated O3 control. Values below one are faster.

| Kernel | Control | 2× | 4× | 8× |
|---|---:|---:|---:|---:|
| Weights | 346 | 470 / 1.003 | 720 / 1.013 | 1,216 / 0.996 |
| Crossings | 247 | 355 / 0.945 | 566 / 1.020 | 988 / 1.007 |
| Dot | 502 | 702 / 1.036 | 1,104 / 1.046 | 1,904 / 1.051 |

The 2× crossing variant won 13 of 21 rounds. The other kernels got
larger with no reliable speedup. Keep the existing unroll policy.
Dot also illustrates measurement noise. Its old and new objects are
byte-identical yet measured 92 and 102 ns in this run.

## Compile cost

The [eight-pair repeat](records/threshold-repeat.csv) ran after the
other tests stopped. Median worker time for planning and selection rose
from 6.62 to 9.28 µs on weights and from 7.06 to 8.23 µs on crossings.
Generating much smaller IR saved work downstream.

| Kernel | LLVM stages before → after | Text bytes before → after | Read-only data bytes before → after |
|---|---:|---:|---:|
| Weights | 26.24 → 15.40 ms | 1,210 → 346 | 552 → 600 |
| Crossings | 40.04 → 18.38 ms | 1,538 → 247 | 524 → 520 |

LLVM stages sum lowering, verification, LLVM optimization and object
emission per build. Planning is included in lowering. The
[first seven pairs](records/threshold-costs.csv) overlapped other jobs.
Both comparisons favored fusion on these two examples. Dot, edges and
peaks retained byte-identical objects. Their timings varied too, so
these measurements do not establish a general compile-time speedup.

## Verification and reproduction

Each generated kernel checked 83 seeds for all nine builds. Each new
external kernel checked 110 inputs for all five builds, including exact
cutoffs, extreme values and splits at 15, 16, 63, 64 and 65. The
[driver test](../../compiler/crates/driver/tests/build_commands.rs) varies
the multiplier, shift, lengths, thresholds and weights. It checks fallback
for partial vectors, mismatched predicates and live arrays or final state.
The unit tests also reject an out-of-range cutoff and a table needing more
than four index bits. Weakening each limit in a temporary build triggered
the corresponding test.

Use a release driver from each revision, the LLVM 23 shared library
selected via `PROVERB_LLVM_LIBRARY`, and available CPU numbers. The run
used rustc 1.100.1, LLVM 23.1.5 and GCC 14.2 with native optimization.

```sh
P=perf/runtime/proofs
python3 "$P/hand.py" "$NEW" --before "$OLD" --only buckets crossings dot --unroll-fused --rounds 21 --cpu 4 --assembly-dir generated > generated.csv
python3 "$P/hand.py" "$NEW" --before "$OLD" --only buckets crossings --rounds 31 --cpu 4 > confirm.csv
python3 perf/runtime/external/run.py "$NEW" --before 305faabbd --distributions --rounds 21 --cpu 4 --assembly-dir external > external.csv
python3 "$P/plans.py" "$NEW" > plans.csv
taskset -c 0 python3 "$P/costs.py" "$OLD" "$NEW" --only buckets crossings dot edges peaks --analysis --cpu-time --rounds 8 > repeat.csv
```
