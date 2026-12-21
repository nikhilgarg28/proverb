# How close is Proverb to handwritten assembly?

For the original inventory and commands use `5eb5dcb70`. The
[expanded comparison](LANGUAGES.md) includes six further workloads.

The target is **Proverb time ≤ handwritten time on each input distribution**.
There are 71 canonical programs and 83 timed cases. This includes all 34
idiomatic and broad programs, 37 external kernels, and every distribution
in the generated-input screen. The 25 previously unpaired generated programs
and 11 external holdouts now have independent assembly. A new masked gather
adds a genuinely skipped branch. Alternative source spellings, unroll
experiments, CPU variants and extra diagnostic distributions are controls,
not separate programs.

**46 of 83 cases met the strict target.** 64 were within the earlier
1.15× budget or faster. Counting a program only when every distribution
qualifies gives 39 of 71 at parity or faster and 55 of 71 within the
earlier budget. The median ratio was 0.981×. All 34 cases in the
[previous comparison](PIPELINE.md) stayed within the earlier budget.
The largest misses involve different algorithms or data structures.

The comparison uses warm, single-threaded calls on one shared AMD EPYC 9V74
with AVX-512F/BW and VNNI, LLVM 23.1.5, GCC 14.2 and Rust 1.100.1.
The harness checks generated programs on independent reference inputs
(956 checks per implementation across the 25 new peers). It validates
all four arguments of each timed batch. The external harness also checks
that the inputs remain unchanged. The 11 pipeline and 11 holdout programs
each use 94 arrays per implementation, timing the last random one. All
126 configurations in the ordinary runtime suite passed validation.

The main runs used CPU 4, 21 rounds for generated inputs and 31 for external
inputs. In each round the order of implementations is shuffled. Choose the
hand variant with lowest median time where there are several. The ratio is
the median of the per-round Proverb/hand ratios. **Lower is better.** Separate
medians in nanoseconds need not divide to that ratio. Some identical objects
show different timings, and harness overhead matters at a few nanoseconds.
Treat small differences as unresolved, even when the strict count assigns
a winner. No timing threshold is a correctness requirement.

## What changed in the compiler

* [Shared fusion](../../compiler/crates/codegen/src/optimize/pipeline.rs)
  accepts a seed from an immutable argument or a fixed element of a shared
  input. Save that value once. For a guarded sum of wrapping products,
  retain the original guard and subscript, multiply the final sum once and
  add the seed. The guard and index cannot observe a partial sum. A
  feedback test exercises the rejection. The sparse case skips indices
  3072 through 4095. Disassembly shows a masked gather and a final shift
  and subtract for multiplication by 127.
* [Shared search](https://github.com/nikhilgarg28/proverb/blob/17965453e/compiler/crates/codegen/src/optimize/progression.rs)
  replaces an entire binary search over a private positive arithmetic
  progression with the clamped rank. Guard the full span and midpoint,
  avoid overflow before division and use a reciprocal only within its
  exact range. This works for lower and upper bounds and preserves the query
  stream. Zero stride, possible wrap, external mutation and unrecognized
  control flow disqualify it.
* [Small scalar tables](https://github.com/nikhilgarg28/proverb/blob/17965453e/compiler/crates/codegen/src/optimize/bounded.rs)
  enumerate every legal argument under a small upper guard, including
  unmeasured ones. The planner interprets a restricted subset of the erased
  body with finite fuel, tracks transitive dependencies, and abandons the
  entire result on an unsupported path, trap or budget miss. The only new
  LLVM emission is a constant array and a clamped load with a fallback
  slot. Other backends may decline this summary. Eligibility and computation
  are shared. No optimization calls the prover or generates a new proof.

The [planning probe](records/coverage-plans.csv) checks each rewritten image
and measures planning separately from verification and emission. Across
71 programs, median fresh planning took 4.12 µs, with a maximum of 814 µs
on coupons. Median reuse took 35 ns. These timings cover the selected
functions of a program, excluding the rest of compilation. Mutation checks
caught treating overflowing checked arithmetic as wrapping and retaining a
plan after a transitive callee edit. The [small compile-time records](../log.jsonl)
show Core checker wall time moving from 263.68 to 139.87 ms on one thread
and 185.75 to 134.90 ms at default parallelism. These rewrites run after
Core, so the movement is a reminder of host variability. The planning
measurements are more relevant to their cost.

### Before and after

The [paired driver run](records/coverage-paired.csv) uses the prior PR
head `dd3acb092` on CPU 1 with 21 rounds. The speedup is the median
per-round old time divided by new time. Changes of algorithm account
for the large factors. In particular, a complete compile-time table
eliminates the recursive work on every call.

| Program and input | Old ns | New ns | Speedup |
|---|---:|---:|---:|
| binarysearch | 13,503.30 | 1,095.87 | 12.84× |
| lookup-7292011 | 735,407.33 | 17,515.62 | 52.05× |
| lookup-16777222 | 564,855.61 | 877.39 | 634.45× |
| lookup-33554439 | 144,774.90 | 25.19 | 5,664.58× |
| ceiling-7292011 | 490,191.72 | 12,018.32 | 40.85× |
| ceiling-16777222 | 226,922.08 | 532.62 | 417.02× |
| ceiling-33554439 | 79,873.63 | 13.78 | 4,812.71× |
| charges | 224,882.71 | 1.84 | 119,635.16× |
| paths | 53.53 | 2.12 | 25.08× |
| coupons | 343,325.46 | 3.55 | 96,759.92× |
| fibonacci | 1,450,469.92 | 2.41 | 471,625.34× |

The [object comparison](records/coverage-objects.csv) found 54 of 68
release objects byte-identical on native and baseline x86-64, including
all nine generated programs from the previous assembly comparison. The
other 14 are the seven programs above on both targets. All 15 existing
external kernels also matched the previous LLVM backend byte for byte
on native, as did five window kernels on x86-64-v3. The external check
uses today's shared dependencies with shared rewrites disabled in the
historical backend. The driver comparison uses two actual driver binaries.

In the [pipeline run](records/coverage-pipeline.csv), the seeded table,
filled gather and sparse gather took 0.823×, 0.759× and 0.800× as long
with shared rewrites enabled as with them disabled. That switch controls
the whole shared rewrite. It does not isolate factoring alone. LLVM still
shifts the indices and uses a scale of one. An [addressing control](records/coverage-address.csv)
on CPU 0 alternated the same hand loop with and without an explicit
shift, using the corresponding gather scale. Across 41 rounds the
byte-offset form took 1.035×, 1.046×, 1.071× and 1.031× the scaled time
for filled, lookup, table and sparse respectively. This isolates the
addressing choice in assembly. The gain available to LLVM depends on
scheduling and register pressure.

## Where time remains

1. Ackermann and layers still execute recursive calls. The hand implementations
   use exact closed forms. Increasing compiler fuel would impose a compile-time
   cost on unrelated recurrences. Investigate composing repeated affine
   transformations with explicit overflow and saturation checks.
2. Collatz, runs and halves traverse the same prefixes repeatedly.
   The assembly caches prior lengths in roughly 400 KB and skips consecutive
   even steps. A general solution needs a bounded storage policy and must
   preserve overflow exits. The sorted partition peer uses a sum of squares.
   Random and duplicate-heavy inputs still do real work.
3. Random search retains scalar multiplications along the generator chain.
   The assembly advances independent lanes by composing affine steps.
   Reuse the existing affine stream analysis across the rank reduction.
   Ordered queries already vectorize. The repeated-query path has very
   little work left beyond a single rank calculation.
4. The sieve peer represents only odd candidates, the sorting peer uses
   two radix passes on 16-bit keys, and matrix multiplication reuses a
   block of rows. These comparisons include algorithm and storage choices.
   For ordinary mapped loops, investigate reuse of overlapping loads in
   contrast and masked tails in gate before adding more target rules.

## All timed cases

The [machine-readable summary](records/coverage-summary.csv) includes
the winning peer and the number of rounds. The suite column distinguishes
programs that share a name. Numeric suffixes are the first input in a
four-call batch.

| Suite | Case | Proverb ns | Hand ns | Ratio |
|---|---|---:|---:|---:|
| generated | diffusion | 3,477.52 | 3,694.32 | 0.9326× |
| generated | peaks | 1,229.98 | 1,082.47 | 1.0640× |
| generated | smooth | 415.40 | 411.05 | 0.9821× |
| generated | blur | 1,129.11 | 1,109.13 | 0.9929× |
| generated | wide | 1,009.28 | 1,015.05 | 0.9108× |
| generated | edges | 607.03 | 594.41 | 0.8906× |
| generated | buckets | 845.36 | 824.24 | 1.0157× |
| generated | crossings | 258.39 | 298.73 | 0.8463× |
| generated | dot | 104.89 | 127.63 | 0.8049× |
| external | distance | 113.98 | 103.00 | 0.9411× |
| external | product | 124.59 | 123.44 | 0.9811× |
| external | high | 759.07 | 776.74 | 1.0017× |
| external | low | 828.85 | 853.97 | 0.9808× |
| external | adjacent | 517.52 | 545.62 | 1.0158× |
| external | wide | 803.49 | 744.28 | 1.0244× |
| external | changes | 430.31 | 438.60 | 0.9841× |
| external | classify | 283.75 | 289.80 | 0.9815× |
| external | crest | 484.31 | 521.03 | 0.9592× |
| external | taps | 784.52 | 835.02 | 0.8968× |
| external | ridge | 152.22 | 133.93 | 1.0972× |
| external | mix | 580.87 | 648.32 | 0.9354× |
| external | triad | 310.26 | 279.43 | 1.1107× |
| external | spread | 1,410.05 | 1,703.73 | 0.9020× |
| external | drift | 794.31 | 808.69 | 0.9305× |
| pipeline | chain | 93.79 | 124.77 | 0.7767× |
| pipeline | fields | 145.75 | 169.64 | 0.8580× |
| pipeline | small | 127.72 | 161.97 | 0.7862× |
| pipeline | bias | 134.44 | 137.87 | 0.9752× |
| pipeline | filled | 1,937.12 | 2,036.30 | 0.9426× |
| pipeline | layers | 279.46 | 307.32 | 0.8983× |
| pipeline | combination | 201.28 | 197.29 | 1.0119× |
| pipeline | weighted | 142.62 | 152.66 | 0.9357× |
| pipeline | lookup | 4,347.15 | 4,503.82 | 0.9708× |
| pipeline | table | 1,020.34 | 1,070.38 | 0.9495× |
| pipeline | sparse | 1,466.13 | 1,634.87 | 0.8946× |
| remaining | fibonacci | 1.89 | 1.77 | 0.9798× |
| remaining | ackermann | 2,179,355.38 | 1.99 | 1,029,254.3926× |
| remaining | collatz | 16,658,597.25 | 378,718.18 | 43.7038× |
| remaining | sieve | 65,500.60 | 12,007.11 | 5.5582× |
| remaining | matmul | 2,273.60 | 1,076.59 | 2.1011× |
| remaining | quicksort | 8,368.61 | 2,216.70 | 3.7786× |
| remaining | binarysearch | 1,223.15 | 114.94 | 10.3092× |
| remaining | fnv1a | 114,759.69 | 135,639.69 | 0.9210× |
| remaining | histogram | 6,964.95 | 8,262.54 | 0.8615× |
| remaining | charges | 2.56 | 2.57 | 1.1126× |
| remaining | paths | 1.85 | 2.06 | 0.9530× |
| remaining | runs | 20,482,589.75 | 382,408.56 | 45.9132× |
| remaining | halves | 17,078,057.75 | 460,602.43 | 34.4588× |
| remaining | periods-3 | 37,688.10 | 61,608.12 | 0.6112× |
| remaining | periods-60 | 8,647.48 | 11,245.40 | 0.8505× |
| remaining | periods-200 | 4,659.61 | 4,978.35 | 0.9439× |
| remaining | periods-1024 | 2,246.27 | 1,384.36 | 1.6818× |
| remaining | periods-8192 | 1,611.02 | 504.33 | 3.2049× |
| remaining | gcd | 20,496.39 | 16,668.30 | 1.1437× |
| remaining | coupons | 3.87 | 3.47 | 1.0496× |
| remaining | layers | 11,497.97 | 2.00 | 6,806.3601× |
| remaining | decimal | 15,614.54 | 13,593.34 | 1.0744× |
| remaining | queue | 10,000.72 | 15,533.24 | 0.6597× |
| remaining | grid | 27,528.66 | 34,901.48 | 1.0078× |
| remaining | lookup-7292011 | 11,023.32 | 786.96 | 12.7857× |
| remaining | lookup-16777222 | 808.40 | 767.16 | 1.0143× |
| remaining | lookup-33554439 | 12.37 | 5.25 | 2.6265× |
| remaining | ceiling-7292011 | 8,692.38 | 638.58 | 13.9136× |
| remaining | ceiling-16777222 | 334.43 | 344.49 | 1.0303× |
| remaining | ceiling-33554439 | 7.99 | 5.69 | 1.6035× |
| remaining | partition-7292011 | 14,968.04 | 17,038.41 | 0.9016× |
| remaining | partition-16777222 | 8,630.34 | 3.27 | 2,606.4862× |
| remaining | partition-33554439 | 16,528.97 | 17,774.95 | 0.7980× |
| remaining | segments-134217747 | 37,539.65 | 56,717.22 | 0.6814× |
| remaining | segments-2130706451 | 42,676.26 | 64,679.12 | 0.6598× |
| remaining | segments-4009754643 | 43,522.80 | 68,365.72 | 0.5712× |
| remaining | deviations | 675.64 | 281.59 | 2.1716× |
| holdouts | energy | 133.46 | 191.08 | 0.7361× |
| holdouts | lag | 232.18 | 242.77 | 1.0291× |
| holdouts | feedback | 1,847.25 | 2,422.19 | 0.7668× |
| holdouts | contrast | 2,031.47 | 1,263.31 | 1.4883× |
| holdouts | correlation | 306.55 | 317.20 | 0.9408× |
| holdouts | gate | 88.86 | 72.15 | 1.2198× |
| holdouts | scale | 431.10 | 416.39 | 1.0170× |
| holdouts | slope | 2,236.75 | 2,397.49 | 0.9198× |
| holdouts | delta | 310.38 | 326.55 | 0.9497× |
| holdouts | echo | 1,849.15 | 2,197.08 | 0.8038× |
| holdouts | calibration | 270.25 | 294.37 | 1.0201× |

## Reproduction

Set `PB` and `OLD` to absolute paths to the release drivers for this
revision and `dd3acb092`. Set `PROVERB_LLVM_LIBRARY` to the same LLVM 23
library and use the same sysroot for both. Use Linux x86-64 with AVX-512F/BW,
BMI1/2 and POPCNT. Change the CPU numbers to available cores. The object
comparison exits nonzero on any difference. The report checks the on-disk
inventory, requires all pairs and exits nonzero for **any** ratio over
one, after printing the table. Both nonzero results are expected here.

```sh
cd perf/runtime
python3 proofs/objects.py "$OLD" "$PB" > objects.csv
python3 proofs/plans.py "$PB" > plans.csv
python3 proofs/remaining.py "$PB" --cpu 4 --rounds 21 > remaining.csv
python3 proofs/remaining.py "$PB" --before "$OLD" --cpu 1 --rounds 21 --only binarysearch lookup ceiling charges paths coupons fibonacci > paired.csv
python3 external/pipeline.py "$PB" --cpu 4 --rounds 31 > pipeline.csv
python3 external/pipeline.py "$PB" --holdouts --cpu 4 --rounds 31 > holdouts.csv
python3 external/pipeline.py "$PB" --address-control --only filled lookup table sparse --cpu 0 --rounds 41 > address.csv
python3 external/run.py "$PB" --before dd3acb092 --require-identical --cpu 4 --rounds 31 > external.csv
python3 external/run.py "$PB" --before dd3acb092 --require-identical --target-cpu x86-64-v3 --only ridge mix triad spread drift --validate-only
python3 proofs/hand.py "$PB" --before "$OLD" --window-widths --cpu 4 --rounds 21 > generated.csv
python3 proofs/hand_report.py generated.csv external.csv pipeline.csv --remaining remaining.csv --holdouts holdouts.csv > summary.csv
```

Pass `--assembly-dir DIR` to a timing runner to save disassembly.
Raw samples are in [records](records/) under `coverage-*.csv`.
