# Sliding windows in LLVM

The [follow-up study](STENCILS.md) extends these results to partial blocks,
AVX2, direct byte loads and repeated filter passes.

Can the compiler reuse adjacent samples without storing a whole array?
The [four generated programs](broad/) already expressed the window
calculation as two loops. Their sources are unchanged. Two new programs
take caller-supplied data. [Crest](external/crest.prvb) counts local
peaks, including the first point of a flat top. [Taps](external/taps.prvb)
uses asymmetric weights (1, 2, 3, 2) to catch reversed or shifted windows.

## Measurements

The baseline is [e38a4f83c](https://github.com/nikhilgarg28/proverb/commit/e38a4f83cbd07acc8f49126364ecdd9e09a0ed9a).
Times are median nanoseconds per call across 21 shuffled rounds on one
pinned logical CPU of a shared AMD EPYC 9V74. The last column uses the
median of the paired before/after ratios, which can differ from a ratio
of rounded medians. Proverb and rustc 1.100.1 used the same LLVM 23.1.5
library. C used GCC 14.2. All three targeted the host CPU.

| Program | Before | Proverb | Rust | GCC | Hand | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| [Peaks](broad/peaks.prvb) | 4,186 | 1,274 | 16,100 | 25,672 | 1,442 | 3.18× |
| [Smooth](broad/smooth.prvb) | 1,229 | 524 | 3,740 | 9,003 | 598 | 2.41× |
| [Blur](broad/blur.prvb) | 2,890 | 1,359 | 8,569 | 15,196 | 1,219 | 2.16× |
| [Wide](broad/wide.prvb) | 2,884 | 1,269 | 2,506 | 2,524 | 1,240 | 2.07× |
| [Crest](external/crest.prvb) | 1,838 | 409 | 923 | 839 | 400 | 4.65× |
| [Taps](external/taps.prvb) | 2,580 | 1,005 | 1,349 | 1,615 | 919 | 2.72× |

[Generated samples](records/window-generated.csv) ·
[Caller-supplied samples](records/window-external.csv)

The hand column uses the faster median of the [word](hand/filter.inc)
and [packed](hand/packed.inc) implementations for filters, including
[the external filter](external/window.inc). The first four include
sample generation. The last two scan one warm,
pre-filled 8,192-word buffer. The private test adapter exposes the array
entry without changing the public ABI. For this comparison the baseline
adapter uses the old LLVM backend with current compiler dependencies.
The [Rust](external/peer.rs) and [C](external/peer.c) peers read the input
directly. Generation and validation of the caller's data are outside
the timed loop. These are two selected patterns on one machine. The
assembly implementations are attainable comparisons, with no claim of
optimality.

Proverb beat both Rust and GCC on the median of every row. It won
at least 20 of 21 rounds against each on these inputs. Comparing
against assembly is less decisive. Proverb won 12 rounds on peaks
and 14 on crest. Across all four external input distributions the
packed four-tap assembly won 57 of 84 rounds. It combines terms as
`(a + c) + 2 * (b + c + d)`, saving an addition per half block
compared with LLVM's separate doublings of `c` and `b + d`.

| External distribution | Crest (ns) | Crest speedup | Taps (ns) | Taps speedup |
|---|---:|---:|---:|---:|
| Constant | 424 | 5.04× | 959 | 2.88× |
| Alternating | 406 | 4.65× | 876 | 2.85× |
| One random word per 64 | 464 | 4.39× | 957 | 2.65× |


## What changed in the loop

The original generated programs reserve 16–64 KiB for the array in all
three compilers. For instance, Rust uses vector alignment instructions in
the second loop of [smooth](broad/smooth.rs), after filling a 16 KiB buffer.
In Proverb the [recognizer](../../compiler/crates/codegen/src/optimize/reduce/window.rs)
accounts for every read, write, branch and return. Existing checked
counter bounds, constant offsets, an unobserved intermediate buffer and
wrapping arithmetic make it possible to compute each sample once.
No new proof terms or proof search are permitted during planning or lowering.

The [LLVM emitter](../../compiler/crates/backend_llvm/src/lower/window.rs)
carries a previous vector through the loop. Shuffles supply adjacent
samples even when the window crosses a block boundary. In
[peaks](hand/peaks.S), each strict rise sets one bit. A carried shift,
AND-NOT and population count find the ends of those rises. There is no
artificial edge at either endpoint. In the filters, equal coefficients
share a multiply. Each output shifts separately before accumulation.
See the [legality checks](../../compiler/crates/backend_llvm/README.md#closed-reductions)
for lane bounds and first-block masks. The release path requires AVX-512F
and whole 64-sample blocks of at least 1,024 samples in total. Narrowing
also requires AVX-512BW. Other targets keep their existing lowering.

### Choosing the lane width

The [control builds](proofs/window_width.py) change only a temporary
backend copy. The first retains 32-bit lanes after fusion. The second
shifts each word before truncating to 16 bits. LLVM emitted four
`vpmovdw` and two `vinserti64x4` instructions per block in the latter.
The packed assembly suggested a different order. On little-endian x86,
select halfwords 1, 3, …, 127 and shift them by eight for a 24-bit
projection. LLVM 23 emitted two `vpermt2w` instructions and two word
shifts. The compiler also handles source shifts 25–31 by adjusting the
remaining shift.

| Program | Fused 32-bit (ns) | Shift then truncate (ns) | Pack then shift (ns) | Paired gain over 32-bit | Paired gain over late truncation |
|---|---:|---:|---:|---:|---:|
| Smooth | 723 | 663 | 524 | 1.32× | 1.09× |
| Blur | 1,949 | 1,515 | 1,359 | 1.44× | 1.20× |
| Wide | 1,869 | 1,395 | 1,269 | 1.52× | 1.15× |

Packing early won 17, 20 and 20 rounds against the 32-bit version
and 14, 13 and 14 against late truncation. This is stronger evidence
for narrowing than for the exact packing sequence. Against the fastest
hand code, Proverb won 12, 8 and 11 rounds. Blur still trails by about
7% in the paired comparison. Its loop uses a second masked addition
where the hand loop masks only its first accumulator. Making that
distinction explicit is worth testing before adding another unroll hint.

### Unrolling

The [unrolling experiment](records/window-unroll.csv) repeats O3 on
the same vector loop with unrolling disabled or requested at factors
2, 4 and 8. The control also runs the second O3 pass. Each cell gives
symbol bytes, median paired control/variant time and wins out of 15.
Ratios above one favor unrolling.

| Program | Control | 2× | 4× | 8× |
|---|---:|---:|---:|---:|
| Peaks | 316 | 472 / 1.011× (8) | 799 / 1.033× (9) | 1,451 / 1.047× (9) |
| Smooth | 471 | 643 / 0.864× (5) | 1,001 / 0.973× (6) | 1,713 / 0.962× (7) |
| Blur | 537 | 775 / 1.123× (11) | 1,271 / 0.917× (5) | 2,247 / 0.966× (5) |
| Wide | 553 | 843 / 0.983× (7) | 1,453 / 1.063× (8) | 2,653 / 1.043× (8) |

The strongest initial result was 2× unrolling on blur. In a separate
[31-round repeat](records/window-repeat.csv), the paired gain fell
to 1.043× with 18 wins and a 44% increase in code size. The repeat's
4× and 8× variants each won 16 times. Keep the existing unroll policy.
These trials repeat optimization on already optimized IR and do not
predict a first-pass unroll hint exactly.

## Compile cost

The [census](records/window-plans.csv) found exactly six window plans in
44 programs. Across the six, recomputing all selected plans took a median
2.41 µs per program. A lookup on the same verified image took 35 ns.
The medians across all 44 programs were 1.08 µs and 36 ns. These measurements
cover the in-memory planning API, excluding verification, selection and emission.

The [driver experiment](records/window-costs.csv) used five alternating
pairs per case after warmup. Planning includes selection and is already
inside the LLVM time. LLVM time sums lowering, verification, optimization
and object emission per invocation. Values below are medians.

| Program | Planning (µs) | LLVM stages (ms) | Text bytes | Process CPU (ms) |
|---|---:|---:|---:|---:|
| Peaks | 8.26 → 10.68 | 37.79 → 18.41 | 1,605 → 316 | 289 → 298 |
| Smooth | 7.07 → 12.02 | 44.45 → 36.11 | 1,652 → 471 | 456 → 589 |
| Blur | 7.73 → 11.90 | 37.15 → 27.35 | 1,554 → 537 | 817 → 667 |
| Wide | 6.31 → 11.61 | 29.34 → 17.52 | 2,129 → 553 | 2,205 → 2,255 |
| Edges | 8.49 → 8.92 | 19.63 → 20.14 | 244 → 244 | 276 → 299 |
| Buckets | 9.64 → 12.16 | 16.94 → 17.04 | 346 → 346 | 231 → 295 |

All four window bodies got smaller and the LLVM stages took less time.
Whole-process results are mixed. Even the byte-identical controls
(edges and buckets) had different process times. The standalone small
checker also varied from 156 to 146 to 204 ms on one worker across
the baseline, intermediate and final runs. It never invokes this pass.
These data do not establish a faster edit cycle.

## Verification and reproduction

Each generated binary ran on 83 seeds. Each external binary ran on 94
inputs, including impulses, flat tops across register boundaries and
64 pseudorandom arrays. A separate [differential check](external/window_tests.py)
ran ten further filters on 78 byte arrays each. These include sparse
weights, large shifts, products that wrap before shifting and sums that
would overflow a narrow accumulator. The driver tests also change the
predicate, producer length, reset index and uses of the final state or
buffer. Removing the accumulator limit in a temporary backend made the
lane-bound unit test fail. Replacing the odd halfword indices with
even ones failed the external four-tap check on input 28.

The next useful extension is a scalar remainder for arbitrary lengths.
It needs to carry the last `k-1` samples or the final rise across the
boundary. [Diffusion](broad/diffusion.prvb) requires separate treatment.
Each pass reads the previous pass, rounds every output and leaves two
fixed zero endpoints. A single convolution would lose the rounding at
intermediate steps.

Set `OLD` and `NEW` to the two release driver paths and
`PROVERB_LLVM_LIBRARY` to LLVM 23. Use available CPU numbers.

```sh
P=perf/runtime/proofs
python3 "$P/hand.py" "$NEW" --before "$OLD" --only peaks smooth blur wide --window-widths --cpu 4 --rounds 21 --assembly-dir generated > generated.csv
python3 perf/runtime/external/run.py "$NEW" --before e38a4f83c --only crest taps --distributions --cpu 4 --rounds 21 --assembly-dir external > external.csv
python3 perf/runtime/external/window_tests.py "$NEW"
python3 "$P/hand.py" "$NEW" --unroll-fused --only peaks smooth blur wide --cpu 4 --rounds 15 > unroll.csv
python3 "$P/hand.py" "$NEW" --unroll-fused --only blur --cpu 4 --rounds 31 > repeat.csv
taskset -c 0 python3 "$P/plans.py" "$NEW" > plans.csv
taskset -c 0 python3 "$P/costs.py" "$OLD" "$NEW" --only peaks smooth blur wide edges buckets --analysis --cpu-time --rounds 5 > costs.csv
```
