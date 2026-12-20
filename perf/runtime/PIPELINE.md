# Shared array pipelines and the gap to handwritten code

This is the historical comparison at `dd3acb092`. Use that revision
to reproduce the original inventory and threshold. See the
[full comparison](COVERAGE.md) for the expanded suite.

The target for this experiment is **at most 1.15 times handwritten time
on every case with an assembly peer**. Each case gets a separate result.
The threshold is a working definition of close. It carries no statistical guarantee.
The scope is 9 generated-input cases, 15 existing external-input cases
and 10 new ones. Other programs in the runtime suite have no comparable
handwritten implementation. The comparisons measure steady-state calls
on one machine. They say little about other CPUs or cold memory.

## What changed

[Shared planning](../../compiler/crates/codegen/README.md#portable-array-fusion)
runs after verification. It checks existing erased operations, modes and
ownership restrictions. It performs no proof search and generates no proofs.

* A complete overwrite can omit the original repeat. Substitute its
  literal for the displaced element so there is no uninitialized load.
  Partial writes and reads from the old array still need the repeat.
* Move total, invariant definitions before the consumer. The sources
  must be immutable and nonempty producers must have evaluated them.
* Keep small, private products in scalar form when all uses are fixed
  projections. A projected value can itself depend on the current index.
* Compose up to three complete producers with a scalar consumer.
  Earlier values can feed multiple later stages at the same index.
  For a gather, use the exact subscript at the original read site.
  Keep the condition guarding it and any other shared input reads.

These are deliberately bounded rewrites. Hoisting and scalar replacement
currently operate inside matched producers. A backend can still use
the original closed reduction summary. There is no x86 instruction
selection in the shared pass.

### What the machine code suggested

The two-stage chain initially spent about 2.3 times handwritten time.
The hand peer multiplied the final sum. LLVM kept a multiplication in
the vector body. For a terminal wrapping product consumed only by a
wrapping sum, distribute the factor over the sum modulo 2^32. Start the
inner accumulator at zero and restore the seed **after** the multiplication.
The final native chain uses two LEAs after the horizontal sum. The
weighted holdout changes the length, projection, multiplier and seed.
Proved or checked arithmetic stays in its original order.

For the masked gather, deleting just the initializer left the table
on the stack. Allowing shared reads in the consumer lets it compute
the subscript in place and forward the producer at that subscript.
The second gather uses upper bits and twice as many elements. The
table case uses an input-dependent seed and keeps the array, isolating
initialization removal.

### Two cost decisions

* An early version removed a 4 KiB memset from binary search. That also
  changed stack layout, register assignment and branch addresses. On a
  second run it took 1.029 times the original time, then
  [1.042 times over 51 pairs](records/pipeline-search-trial.csv).
  A first run under CPU contention was much noisier. The measurements
  do not isolate which layout change mattered. The standalone rewrite
  now declines functions with nested loops.
* Byte peak counting was the one existing external case clearly outside
  the target in the [initial run](records/pipeline-external-start.csv).
  Only LLVM chooses the unroll factor. For direct AVX-512BW byte peaks
  with a multiple of eight complete blocks, request eight-way unrolling.
  Tail handling stays separate. In a [sweep](records/pipeline-unroll.csv)
  over four distributions and 31 rounds each, the paired time ratios
  against disabled unrolling were 0.936, 0.973, 0.911 and 0.905 for
  2, 4, 8 and 16. The last two used 379 and 716 bytes of text. The small
  timing difference did not justify nearly doubling the code size.
  The sweep used a four-way prototype as the row named `proverb`.
  The current runner uses eight as production and labels four explicitly.

## Results

The median of the 34 paired ratios was **0.979×**. Across 24 cases
Proverb had the lower paired time. The largest ratio was **1.076×**.
Small differences around one are within the variation on this VM.

Two cases exceeded the target on the first pass of this comparison.
Ridge took 1.182× over 31 pairs and edges took 1.166× over 21 pairs.
For each, I added 101 pairs without changing the code, measuring
0.980× and 0.970× respectively in those repeats. The table pools
all rounds in each comparison, including the original slow samples.
This variation means a single short run can still exceed 1.15×.
The linked disassembly matched between drivers on all nine generated
cases, including edges.

| Inputs | Case | Proverb ns | Assembly ns | Proverb / assembly | Proverb / control |
| --- | --- | ---: | ---: | ---: | ---: |
| generated | diffusion | 4209.6 | 4854.7 | 0.919 | same object |
| generated | peaks | 1222.6 | 1154.4 | 1.025 | same object |
| generated | smooth (packed) | 420.4 | 430.7 | 0.938 | same object |
| generated | blur (packed) | 1227.4 | 1246.5 | 1.048 | same object |
| generated | wide (packed) | 1013.0 | 1117.8 | 0.981 | same object |
| generated | edges | 658.8 | 658.8 | 1.004 | same object |
| generated | buckets | 998.0 | 911.0 | 0.960 | same object |
| generated | crossings | 257.9 | 313.6 | 0.845 | same object |
| generated | dot | 124.1 | 188.5 | 0.845 | same object |
| external | distance | 114.2 | 115.0 | 0.995 | same object |
| external | product (vnni) | 134.2 | 133.9 | 1.002 | same object |
| external | high | 704.9 | 707.8 | 0.998 | same object |
| external | low | 779.1 | 719.2 | 1.011 | same object |
| external | adjacent | 406.9 | 413.2 | 0.991 | same object |
| external | wide | 720.8 | 725.5 | 0.990 | same object |
| external | changes | 574.6 | 569.5 | 0.999 | same object |
| external | classify | 344.1 | 341.6 | 1.016 | same object |
| external | crest | 549.7 | 583.5 | 0.960 | same object |
| external | taps (packed) | 684.3 | 718.0 | 0.977 | same object |
| external | ridge | 205.4 | 205.4 | 0.996 | 0.931 |
| external | mix | 474.5 | 505.4 | 0.961 | same object |
| external | triad | 246.8 | 238.1 | 1.051 | same object |
| external | spread | 1492.0 | 1600.4 | 0.931 | same object |
| external | drift | 767.1 | 820.7 | 0.932 | same object |
| pipeline | chain | 136.3 | 140.7 | 0.971 | 0.116 |
| pipeline | fields | 164.3 | 194.8 | 0.838 | 0.245 |
| pipeline | small | 175.8 | 204.9 | 0.851 | 0.308 |
| pipeline | bias | 136.8 | 141.1 | 0.969 | 0.205 |
| pipeline | filled | 2227.1 | 2127.8 | 1.059 | 0.842 |
| pipeline | layers | 313.8 | 388.1 | 0.857 | 0.078 |
| pipeline | combination | 209.5 | 206.5 | 1.021 | 0.164 |
| pipeline | weighted | 204.9 | 213.6 | 0.971 | 0.161 |
| pipeline | lookup | 4312.1 | 4533.1 | 0.960 | 0.714 |
| pipeline | table | 2107.0 | 2015.2 | 1.076 | 0.886 |

The full release objects match the previous driver for all 34 original
programs on both native and baseline x86-64. Of the 15 native external
objects, 14 match the LLVM-only control. Only ridge changes. All five
AVX2 external comparisons match. For the pipeline rows the control is
the same compiler with shared rewriting off.

For 70 programs, the median cost of fresh planning across emitted
functions was 2922.5 ns per program, with a maximum of 15315 ns.
The median on a same-image cache hit was 62.5 ns. These isolate the
[planning API](proofs/plans.rs) from verification and code emission.

[Paired summary](records/pipeline-summary.csv) ·
[generated inputs](records/pipeline-generated.csv) ·
[external inputs](records/pipeline-external.csv) ·
[additional peak samples](records/pipeline-repeat.csv) ·
[additional edge samples](records/pipeline-edges-repeat.csv) ·
[new inputs](records/pipeline-cases.csv) ·
[object hashes](records/pipeline-objects.csv) ·
[planning times](records/pipeline-plans.csv)

## Next measurements

The table and masked gather still trail assembly. The table starts its
sum from a shared element. The current fusion matcher requires a literal
seed. Extending it to unchanged by-value and shared seeds would allow
removing this temporary too. Preserve the seed evaluation point and
first check the cases where it also reads the producer array. For the
masked gather, compare scaled addressing and folding the multiplier
through a guarded update. The accumulator must never influence which
indices are read. Both experiments need additional independent shapes.

## How to repeat

Use Linux x86-64 with AVX-512F/BW, LLVM 23.1.5, Rust 1.100.1 and
GCC 14.2. These data are from an AMD EPYC 9V74 with VNNI. Use the same
library, target and sysroot for both compilers. From the repository
root set `PB` to the current release driver, `OLD` to a saved release
driver from [53ad9fd2a](https://github.com/nikhilgarg28/proverb/commit/53ad9fd2a353cb36036e4aa5263cba3803673c0d)
and `PROVERB_LLVM_LIBRARY` to the absolute library path. Choose an available
CPU. The runs here used CPU 4 for the older suites and CPU 1 for the new cases.

```sh
cd perf/runtime
python3 proofs/objects.py "$OLD" "$PB" > objects.csv
python3 proofs/plans.py "$PB" > plans.csv
python3 proofs/hand.py "$PB" --before "$OLD" --cpu 4 --rounds 21 --window-widths > generated.csv
python3 proofs/hand.py "$PB" --before "$OLD" --cpu 4 --rounds 101 --only edges > edges.csv
python3 external/run.py "$PB" --before 53ad9fd2a --cpu 4 --rounds 31 > external.csv
python3 external/run.py "$PB" --before 53ad9fd2a --cpu 4 --rounds 101 --only ridge > repeat.csv
python3 external/pipeline.py "$PB" --cpu 1 --rounds 51 > cases.csv
python3 proofs/hand_report.py generated.csv external.csv cases.csv --repeat-external repeat.csv --repeat-generated edges.csv > summary.csv
python3 external/run.py "$PB" --only ridge --window-controls --distributions --rounds 31 --cpu 4
python3 external/run.py "$PB" --before 53ad9fd2a --require-identical --target-cpu x86-64-v3 --only ridge mix triad spread drift --validate-only
```

The generated runner compares two drivers. The older external runner
compares the current pipeline with the historical LLVM backend and shared
rewrites disabled, using today's shared dependencies. The ten new programs
compare the same release lowering with the shared rewrite disabled and
enabled. The adapter exposes a single private function to the timing
harness. It checks selection, stage counts, promotions and invariant
counts and reruns structural verification on each rewritten image.
Each new program checks 94 external arrays, including extremes and random
values, against a Python reference and checks that inputs remain unchanged.
Timing uses the last random array. The hand peers use four independent
accumulators and masked tails where needed. All implementations are
checked before timing and checksums are checked during timing.

The [report](proofs/hand_report.py) chooses the fastest assembly variant
by median per-call time, then takes the median of per-round Proverb time
divided by that peer's time. The independently reported median times
need not divide to that ratio. A missing pair or a case over the limit
fails the report. Pass `--assembly-dir DIR` to the timing runners to
inspect the code. Prefer repeated paired runs to interpreting small
differences on a shared machine.
