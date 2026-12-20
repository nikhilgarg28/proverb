# Sliding windows, partial blocks and repeated filtering

The [previous study](WINDOWS.md) left four questions. Can we reuse
coefficient sums and simplify boundary masks? Can we handle partial
blocks? Can we shrink repeated filters without changing rounding?
How much works on AVX2? This experiment compares the LLVM path to
[230df0d5f](https://github.com/nikhilgarg28/proverb/commit/230df0d5f77671beacc50ce9790fbefa729c792d).

## Caller-supplied data

The five new programs read one byte array. Their lengths and weights are
fixed in the source. Values come from the caller. The last two controls
project the high byte of each of 8,192 caller-supplied words.

| Program | Samples | Work per call |
|---|---:|---|
| [ridge](external/ridge.prvb) | 8,193 | Count strict rises followed by a fall or tie |
| [mix](external/mix.prvb) | 8,195 | 8,192 windows with weights 1, 2, 3, 2 and a shift of 3 |
| [triad](external/triad.prvb) | 4,114 | 4,112 windows with weights 2, 3, 5 and a shift of 4, including a 16-output tail |
| [spread](external/spread.prvb) | 4,099 | Six rounded passes with weights 1, 2, 1 and one extra interior output |
| [drift](external/drift.prvb) | 3,077 | Four rounded passes with weights 1, 1, 2 and three extra interior outputs |
| [taps](external/taps.prvb) | 8,192 | Same coefficients as mix, with byte extraction |
| [crest](external/crest.prvb) | 8,192 | Same predicate as ridge, with byte extraction |

Times are median ns per call over 21 shuffled rounds on one pinned
logical CPU of a shared EPYC 9V74. Speedup is the median of paired
before/Proverb ratios. It can differ from the ratio of the medians.
Proverb and rustc 1.100.1 used LLVM 23.1.5. GCC was 14.2. Each target
setting applies to all three. Hand uses the faster median where two
assembly implementations exist. The hand loops are attainable baselines
and leave room for further optimization.

### Native, random data

| Case | Before | Proverb | Rust | GCC | Hand | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| ridge | 1,964 | 198 | 953 | 522 | 193 | 9.96× |
| mix | 2,031 | 501 | 969 | 946 | 524 | 4.05× |
| triad | 1,718 | 421 | 675 | 808 | 322 | 3.78× |
| spread | 3,727 | 1,884 | 1,531 | 4,585 | 2,441 | 2.01× |
| drift | 1,829 | 739 | 860 | 1,783 | 787 | 2.46× |
| taps | 855 | 816 | 1,230 | 1,492 | 893 | 1.11× |
| crest | 474 | 453 | 958 | 895 | 428 | 1.01× |

Across random, constant, alternating and sparse inputs, the five new
programs each beat the previous backend in 84 of 84 rounds. Four beat
both peers in at least 74 of 84 rounds apiece. **Spread is the exception.**
It lost 79 rounds to Rust. The [earlier run](records/stencil-native-repeat.csv)
before adding triad went the other way on random input, with Proverb
winning 18 of 21 against Rust. A stable advantage on spread needs tests
on more hosts and with controlled buffer and stack alignment.

Against hand assembly the new compiler won 65/84 on mix, 82/84 on
spread and 71/84 on drift. Ridge and triad still favor hand assembly
(20/84 and 19/84 Proverb wins). Triad illustrates the noise in comparing
separate medians. Its random-input paired hand/Proverb ratio was 0.96,
despite a much larger difference between the medians. The hand tail
uses three memory-source byte extensions to YMM registers. LLVM loaded
three XMM registers and extended them separately into ZMM registers.
A narrower tail is worth testing across several tap counts.

### x86-64-v3, random data

| Case | Before | Proverb | Rust | GCC | Hand | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| ridge | 2,002 | 270 | 2,148 | 8,107 | 313 | 7.85× |
| mix | 2,519 | 709 | 1,780 | 1,438 | 867 | 3.31× |
| triad | 1,048 | 312 | 614 | 474 | 266 | 3.34× |
| spread | 4,854 | 1,885 | 1,994 | 5,876 | 2,037 | 2.21× |
| drift | 2,792 | 885 | 1,046 | 2,838 | 1,061 | 2.60× |

Every row beat the old backend and GCC in 21 of 21 rounds. All five
had lower medians than Rust. Spread and drift had smaller margins
(13 and 15 rounds won respectively). Four medians beat hand assembly,
with triad still trailing. The disassembled Proverb kernels used no
ZMM or mask registers.

These are AVX2 target builds on the same host. A physical AVX2-only
machine can have different load bandwidth and instruction costs.
The [compiler](../../compiler/crates/backend_llvm/src/tuning.rs) enables
only windows and diffusion from this group of rewrites on v3.

[Native samples](records/stencil-native.csv) ·
[AVX2 samples](records/stencil-v3.csv) ·
[Rust](external/stencil.rs) · [C](external/stencil.c) ·
[Assembly](external/stencil.S)

## What the assembly suggested

* **Address the input directly when it already contains bytes.** The
  hand loop compares two loads one byte apart. The new ridge loop uses
  one unsigned vector compare per 64 edges and counts ends of runs of
  rises with a shift, AND-NOT and population count. Rust computed both
  comparisons on groups of eight bytes. GCC generated masked loads on
  native and a data-dependent branch on v3. On v3 LLVM combines two
  32-bit masks for Proverb before counting. For generated or projected
  samples, retain the previous vector to avoid repeating production.
* **Reuse weights.** In mix, replace `a + 2*b + 3*c + 2*d` with
  `(a+c) + 2*(b+c+d)`. The same rule splits 5 into 2 and 3 in triad.
  It requires two smaller distinct coefficients already in use, applies
  in descending order and preserves arithmetic modulo 2³². The shift
  stays after the full numerator. For narrow lanes, the bound on the
  nonnegative numerator also bounds the partial sums.
* **Mask only affected lanes.** In taps, the full-width mask needed
  `kshiftrq` and two masked additions. Splitting the vector before
  the select leaves one masked addition. A separate blend trial emitted
  two masked moves. It stays in the [benchmark controls](external/stencil_trials.py).
* **Keep every rounding step.** The [diffusion path](../../compiler/crates/backend_llvm/src/lower/diffusion.rs)
  alternates two private 16-bit rows. It stores no final row and sums the
  last pass directly in 32-bit lanes. Hand assembly keeps a separate sum.
  The external Rust and C peers already use 16-bit rows. Both maintain
  zero endpoints and perform every shift, as does the original Proverb
  with 32-bit rows. The generated diffusion peers keep their original sources.

### Isolating individual changes

Each [control](external/stencil_trials.py) changes a single decision in a
temporary backend. The table pools four native distributions with equal
weight. A ratio above one favors the new compiler. The last column
counts rounds in which it was faster.

| Case | Control | Median control/Proverb | Wins out of 84 |
|---|---|---:|---:|
| ridge | Carry and shuffle bytes | 2.065× | 84 |
| mix | Carry and shuffle bytes | 1.222× | 79 |
| triad | Carry and shuffle bytes | 1.193× | 67 |
| mix | Only group equal weights | 1.074× | 72 |
| triad | Only group equal weights | 1.063× | 68 |
| taps | Only group equal weights | 1.075× | 56 |
| taps | Full-width mask | 1.041× | 51 |
| taps | Blend masked and original values | 1.084× | 62 |

The clearest change was direct byte access. Factoring helped across
two different coefficient sets. The smaller boundary mask has weaker
evidence and applies only to projected or generated filters.

## Generated samples

These programs include sample generation in the timed loop and cycle
through four inputs. Each binary was checked on 83 inputs.

| Case | Before | Proverb | Rust | GCC | Hand | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| diffusion | 12,371 | 6,415 | 14,519 | 14,132 | 7,455 | 2.16× |
| smooth | 553 | 485 | 3,835 | 7,620 | 479 | 1.09× |
| blur | 1,968 | 1,856 | 12,485 | 22,808 | 1,409 | 1.05× |
| wide | 816 | 769 | 1,998 | 1,750 | 796 | 1.07× |
| peaks | 1,188 | 1,189 | 14,639 | 23,824 | 1,259 | 0.92× |

[Raw results](records/stencil-generated.csv) ·
[Hand diffusion](hand/diffusion.S) · [Source triples](broad/)

Diffusion won all 21 rounds against each of the previous compiler,
Rust and GCC, and 13 against hand assembly. The 16 passes now share
a compact loop. Treat the other before/after differences with caution.
For peaks the loop disassembly was identical and only two zeroing
instructions before the loop exchanged places. For blur the packed
assembly still has the lower median. This machine exhibited substantial
timing variation even between successive batches.

## Correctness and limits

The [matcher](../../compiler/crates/codegen/src/optimize/reduce/window.rs)
uses existing checked loop bounds and the data flow of erased operations.
There is no new proof search or construction of proof terms. Only the
optimized LLVM backend selects the replacement. The cutoff is 1,024
samples. Dynamic slice lengths, escaping rows, changing weights between
passes and arbitrary boundary conditions are outside the optimization.

* The [window emitter](../../compiler/crates/backend_llvm/src/lower/window.rs)
  handles a remainder once with an exact-length load and zero padding
  in registers. This keeps the same arithmetic as the full vector loop
  and needs no caller padding. It carries the rise bit into the tail,
  excludes a fictitious edge at the end and accounts for a final partial
  block in the lane bound. Generated streams can advance unused lanes
  with wrapping arithmetic. Only valid outputs contribute.
* For diffusion the matched pair of loops must write all interior
  elements of separate rows with identical coefficients and fixed
  zero endpoints. For weight sum S and shift k, require 0 < S ≤ 2ᵏ,
  255 S ≤ 65,535 and k < 16. Starting from bytes, every shifted value
  remains at most 255. The last block can overlap a previous store
  because each pass reads a separate, unchanged row. The final reduction
  masks the duplicated outputs. [Detailed conditions](../../compiler/crates/backend_llvm/README.md#closed-reductions).
* The [adapter](external/README.md#what-the-adapter-does) exposes a
  private entry for testing. Both revisions use the same erased input
  and current locked dependencies, swapping the LLVM backend source.
  The generated benchmarks use two complete drivers. There is no public
  ABI change. Each external case checks every binary on 94 arrays against
  Python before timing, checks input contents and verifies timed checksums.
  Timings reuse warm buffers, with allocation and input generation excluded.
* [Additional checks](external/window_tests.py) exercise all 64 output
  remainders, two through seven taps, zero coefficients, large shifts,
  wrapping and lane overflow. Across 75 filter shapes and five peak
  lengths the scalar comparisons covered 6,320 input cases. The 16,451-byte input yields 16,449 outputs
  with weights 1, 2, 1 and shift 2. On all 255s one lane would sum
  258 × 255. Changing ceiling division to floor division failed the lane
  bound unit test. In a separate temporary build, suppressing one more
  overlapping lane failed spread on all 255s. The driver tests also
  reject changed endpoints, aliased rows and mismatched passes.

## Compile cost

[Planning measurements](records/stencil-plans.csv) across 49 programs
found nine windows and three diffusion reductions. Across all programs
the median fresh analysis took 1.62 µs and a repeated lookup in the
same verified image took 51 ns. The maximum fresh time was 4.85 µs.
These isolated measurements exclude parsing, checking and LLVM.

[Five alternating build pairs](records/stencil-costs.csv) per program
after warm-up. Medians include driver instrumentation. LLVM sums lowering,
verification, optimization and object generation. CPU time covers the
whole driver process.

| Program | Planning µs | LLVM ms | Text bytes | Process CPU ms |
|---|---:|---:|---:|---:|
| diffusion | 6.48 → 15.93 | 152.44 → 47.38 | 15,694 → 882 | 737 → 800 |
| smooth | 14.03 → 15.83 | 22.01 → 21.23 | 471 → 465 | 332 → 360 |
| blur | 15.99 → 15.47 | 31.81 → 20.91 | 537 → 531 | 828 → 695 |
| edges | 10.93 → 11.22 | 14.26 → 14.73 | 244 → 244 | 254 → 260 |

Diffusion's LLVM work and code size fell substantially. Whole-process
timings went both ways. The edges control produced an identical object.
These samples do not establish a faster edit/build cycle.

The [small checker log](../log.jsonl) recorded 170.28/125.39 ms before,
189.61/224.88 ms after during other validation, and 139.21/137.07 ms
after it finished (one thread/default). The checker precedes this rewrite
and its source was unchanged in this comparison.

## Reproduce

Use release builds of the previous and current drivers as `OLD` and
`NEW`, set `PROVERB_LLVM_LIBRARY` to the LLVM 23 shared library and
select an available logical CPU. Run at the repository root.

```sh
E=perf/runtime/external
P=perf/runtime/proofs
python3 "$E/run.py" "$NEW" --only ridge mix triad spread drift taps crest \
  --before 230df0d5f --cpu 4 --rounds 21 --window-controls --distributions --assembly-dir /tmp/native
python3 "$E/run.py" "$NEW" --only ridge mix triad spread drift --target-cpu x86-64-v3 \
  --before 230df0d5f --cpu 4 --rounds 21 --window-controls --assembly-dir /tmp/v3
python3 "$E/window_tests.py" "$NEW" --all-tails
python3 "$P/hand.py" "$NEW" --before "$OLD" --only diffusion smooth blur wide peaks \
  --window-widths --cpu 4 --rounds 21 --assembly-dir /tmp/generated
taskset -c 1 python3 "$P/plans.py" "$NEW"
taskset -c 1 python3 "$P/costs.py" "$OLD" "$NEW" --only diffusion smooth blur edges \
  --analysis --cpu-time --rounds 5
```
