# Fusing producers and narrowing reductions

Pass `--only energy correlation contrast --single-pass` for the
[direct comparison with hand-fused Proverb](../streams/JSON.md#would-iterators-make-fusion-redundant).

The [pipeline benchmarks](pipeline.py) exercise eleven borrowed-array
programs and six more workloads covering early exits, multiple results,
state transitions, routing and histograms. Pass `--languages` for C and Rust
peers or `--distributions` for additional stress inputs. See the
[full language comparison](../LANGUAGES.md).
Pass `--holdouts` to compare eleven more against [independent assembly](holdouts.S).
See the [full comparison](../COVERAGE.md) and the [earlier ten cases](../PIPELINE.md).

These measurements compare against [7c6df1402](https://github.com/nikhilgarg28/proverb/commit/7c6df1402f9675c973c67eb788669323d31ff33a).
The [matcher](../../../compiler/crates/codegen/src/optimize/reduce.rs) consumes
erased runtime IR. [Eligibility and arithmetic](../../../compiler/crates/backend_llvm/README.md#closed-reductions)
describe why each rewrite preserves the result. The checks run only in
release lowering on supported CPUs. They use no solver or new proof terms.

The [threshold study](../THRESHOLDS.md) adds two single-array kernels,
[classification](classify.prvb) and [transitions](changes.prvb), to the
original six described below. The runner checks both by default. Pass
`--distributions` to time constant, alternating and skewed inputs as well.

The [window study](../WINDOWS.md) adds [plateau peaks](crest.prvb)
and an [asymmetric four-tap filter](taps.prvb).
The [follow-up study](../STENCILS.md) adds five byte-array programs
with uneven lengths. The runner now checks all fifteen kernels by default.
The independent [byte-array checks](window_tests.py) exercise additional
filter shapes. Pass `--all-tails` to cover all 64 output remainders.

The separate [portable runner](portable.py) adds six caller-supplied
programs and compares ordinary scalar IR across the three backends.
See [measurements and reproduction](../PORTABLE.md).

## External inputs

A C harness calls each implementation on the **same two pre-filled
buffers** (one for adjacent differences). Each array has 8,192 elements.
Setup, allocation, checking and random generation are outside the timed
loop. These are warm, repeatedly scanned inputs. Cache behavior can
dominate when reading two 32 KiB arrays. Measurements on this one shared
EPYC 9V74 VM cannot predict streaming bandwidth on other CPUs.

Median ns per call, 21 rounds. Speedups are the median of previous
time divided by Proverb time in each round. The assembly column uses
the faster of the two hand implementations for the byte dot product.

| External kernel | Previous | Proverb | Rust | GCC | Assembly | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| [Byte absolute differences](distance.prvb) | 491 | 92 | 487 | 829 | 92 | 5.41× |
| [Byte dot product](product.prvb) | 226 | 114 | 226 | 249 | 113 | 1.98× |
| [Adjacent high-byte differences](adjacent.prvb) | 1,823 | 405 | 1,667 | 1,265 | 408 | 4.49× |
| [High-byte pairs](high.prvb) | 735 | 703 | 719 | 723 | 702 | 1.02× |
| [Low-byte pairs](low.prvb) | 717 | 707 | 716 | 703 | 707 | 1.02× |
| [Nine-bit pairs](wide.prvb) | 693 | 696 | 688 | 685 | 706 | 0.99× |

The first three beat Rust, GCC and the previous compiler in all 21 rounds.
Treat the remaining differences as inconclusive. In the same run the
fixed v4 byte product took 190 ns and its word-based assembly peer took
192 ns. These six workloads test two reduction families with several
input layouts. They do not establish a speedup for other reductions.

[Proverb sources](.) · [Rust](peer.rs) · [C](peer.c) · [Hand assembly](peer.S)
· [Samples](../records/reduction-external.csv)

The runner checks every binary against Python on 78 input pairs, including
all zeros, all ones, alternating extremes, impulses on either side of
vector boundaries and 64 random pairs. It also checks for input changes
and validates each timed batch's checksum. An intentionally weakened
matcher allowed nine-bit operands. Both the IR selection check and the
scalar reference caught it. The first all-zero versus all-one pair
returned 2,097,152 instead of 4,186,112.

### What changed in the machine code

* Direct byte distance previously used zero extensions, unsigned
  comparisons and masked subtractions in both LLVM outputs. GCC widened
  to words and then dwords. The new path consumes 64 pairs directly
  per `vpsadbw`. For adjacent differences it also feeds one block into
  the next via `valignd` and eliminates the temporary array.
* High and low byte extraction from pairs of word arrays has a much
  smaller effect. Replacing min/max/subtract with byte differences
  still requires reading 64 KiB. Keep the nine-bit case as a negative
  control. The output instructions there were identical before and after.
* The [first byte product](../records/reduction-serial.csv) widened
  bytes to signed words and accumulated every `vpdpwssd` into one
  register on this CPU. That serialized the loop. It took 275 ns
  versus 240 ns before. [Four independent accumulators](../records/reduction-four.csv)
  brought this down to 179 ns versus 237 ns before, with different
  machine load. These are separate runs. Rust combined word products
  using `vpmaddwd` and adds, and GCC selected `vpdpwssd`.
* The second hand implementation used a byte dot product. Interpreting
  the signed operand after flipping its high bit gives y − 128. Compute
  dot(x, y − 128) and dot(x, −128) in parallel and subtract once. The
  low 32 bits are exact even if accumulators wrap. Only native targets
  with AVX-512 VNNI can request this instruction. Fixed x86-64-v4
  retains the 16-bit multiply-add path.

### What the adapter does

The public C ABI rejects borrowed arrays. [run.py](run.py) calls the
driver's ordinary `elab --core` and `erase` commands and restores the
enum tags required by the binary-style integer deserializer. It compiles
a temporary copy of each revision's LLVM backend with the current locked
dependencies. The default adapters select the private kernel as a
root and expose its lowered symbol before LLVM optimization.
With `--window-controls`, a separate [temporary build](stencil_trials.py)
can also disable an individual optimization.
[adapter.rs](adapter.rs) checks the shared array type, length, arity,
result and exact pointer signature. Both backends receive the same
erased program and run the normal preparation and optimization pipeline.
The adapter is for this benchmark only. It does not enable an interface
in installed compilers. Direct tests of exported programs below require
no adapter.

The low-byte benchmark uses wrapping subtraction on the branches after
comparing the operands. The equivalent ordinary subtraction version
spent over 30 seconds in source elaboration and was stopped. Reproduce
by replacing the two `wrapping_sub` calls in [low.prvb](low.prvb) with
ordinary subtraction. This frontend issue remains open.

## Generated inputs

These four existing programs include generation. Their [21 paired rounds](../records/reduction-generated.csv)
use ordinary release driver builds. Times are median ns per call.
Speedups use the median of within-round ratios, which may differ from
the ratio of the displayed medians.

| Program | Previous | Proverb | Rust | GCC | Assembly | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| Adjacent differences | 1,404 | 465 | 1,394 | 1,063 | 437 | 2.98× |
| Dot product | 411 | 96 | 1,561 | 3,428 | 125 | 3.98× |
| Weighted buckets | 2,719 | 2,797 | 9,245 | 15,503 | 655 | unchanged code |
| Threshold crossings | 909 | 894 | 3,896 | 6,370 | 280 | unchanged code |

Both fused programs beat the previous compiler, Rust and GCC in 21/21
rounds. The dot product beat assembly in 18/21 and adjacent differences
in 3/21. Both arrays disappeared from dot. For adjacent differences,
LLVM originally multiplied every vector of indices by a broadcast stride.
Advancing the vector by addition moved multiplication out of the loop.
Buckets and crossings retained byte-identical disassembly. Their
materialized arrays and conditional reductions are still opportunities.

[Seven paired builds](../records/reduction-costs.csv) measured the median
sum of LLVM lowering, verification, optimization and object emission.
Dot fell from 31.59 to 17.03 ms and its text shrank from 2,632 to 502
bytes. Adjacent differences fell from 27.36 to 14.90 ms and 1,616 to
244 bytes. Buckets, the unchanged control, went from 36.00 to 37.25 ms.
The synthetic [Core control](../../log.jsonl) moved from 187 to 144 ms
on one worker and 119 to 151 ms with default workers. It never runs the
LLVM backend. Wall times varied with load and other validation jobs.

## Reproduce

Run on Linux x86-64 with AVX2, AVX-512F/BW/DQ and POPCNT. Select the
same LLVM 23 library for both drivers. The recorded environment used
Rust 1.100.1 with LLVM 23.1.5, GCC 14.2 and native optimization.
The external runner times repeated calls to separately compiled objects
in shuffled order on one CPU, after warmup and calibration. The CSV
records nanoseconds per call. The generated harness records seconds
per batch and the corresponding call counts.

```sh
python3 perf/runtime/external/run.py "$NEW" --before 7c6df1402 --cpu 4 \
    --rounds 21 --assembly-dir external-asm > external.csv
python3 perf/runtime/proofs/hand.py "$NEW" --before "$OLD" --cpu 4 \
    --rounds 21 --assembly-dir generated-asm > generated.csv
taskset -c 0 python3 perf/runtime/proofs/costs.py "$OLD" "$NEW" \
    --only dot edges buckets --cpu-time --rounds 7 > costs.csv
```

Use available CPU numbers. Use `--validate-only` to execute the checks without timing.
The external runner accepts `--compile-only` to compile the fixed v4 target and check IR selection
without executing unsupported instructions. It also assembles
both hand-written product variants.
