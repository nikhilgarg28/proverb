# Proverb against Rust and C across 77 programs

Proverb matched or beat both peers in **55 of 89 timed cases** on this
machine. The fairest signal for processing data supplied by a caller is the
external subset. There, the median was within 3% of Rust. GCC took 1.35×
as long. The suite has many more regular integer loops than a typical application.

[Per-case medians and paired ratios](records/languages-summary.csv) ·
[Planning census](records/languages-plans.csv) ·
[Additional input distributions](records/languages-stress.csv)

## Results

Each ratio divides peer time by Proverb time in the same round.
**Above 1 favors Proverb.** Take the median of the paired ratios for
one case, then the median over cases. Counts use a strict 1.0 cutoff.
Giving each program one vote first takes the median across its distributions
separately for each peer.

| Sample | Count | Rust / Proverb | GCC / Proverb | Matched or beat Rust | Matched or beat GCC | Both |
|---|---:|---:|---:|---:|---:|---:|
| Generated inputs | 46 | 2.155× | 2.144× | 33 | 37 | 28 |
| External inputs | 43 | 1.029× | 1.346× | 29 | 38 | 27 |
| All cases | 89 | 1.163× | 1.548× | 62 | 75 | 55 |
| Equal program weight | 77 | 1.080× | 1.538× | 54 | 65 | 49 |

On a shared machine small differences can change sign. Counting a result
as close whenever the slower time is at most 1.05× the faster time gives
51 ahead, 26 close and 12 behind Rust. Against GCC the counts are 69,
11 and 9. Proverb was ahead of both by that margin in 45 cases.

### How far can this generalize?

* The shared planner selected scalar fusion on 26 programs. Eligibility
  depends on shapes such as a complete, pure fixed-array map followed by
  a scalar consumer. Some eligible functions have faster target-specific
  lowering. Selection counts alone cannot establish speedup.
* The four bounded tables and three progression searches affect eleven
  cases. Excluding those seven programs gives median ratios of 1.059×
  against Rust and 1.397× against GCC on the remaining 78 cases. The
  large recursive improvements come from changing when work is done.
  The search rewrite requires a known positive, nonwrapping progression.
  Neither predicts the performance of general recursion or arbitrary searches.
* These are warm, single-threaded kernels. The suite still needs end-to-end
  programs. Prioritize a streaming parser with malformed records and variable
  lengths, a resizing map with skewed keys, a graph traversal larger than the
  last-level cache, and a small multi-module application with allocation,
  error handling and callbacks. Track startup, allocation volume, code size,
  and incremental build latency separately. Keep a prespecified set of
  applications out of optimization tuning.

## New workloads

The new [Rust](external/pipeline.rs) and [C](external/pipeline.c) peers
cover the 22 existing unpaired external programs and six additions. They
compute the same results directly, generally in one pass. Proverb retains
explicit intermediate arrays where they express the source algorithm.
Each addition also has an [independent assembly peer](external/workloads.S).
The control disables shared rewrites in the same LLVM release pipeline.
The last three columns use paired time ratios.

| Program | Proverb ns | Rust ns | GCC ns | Control / Proverb | Hand / Proverb | Rust / Proverb |
|---|---:|---:|---:|---:|---:|---:|
| [Sensor moments](external/moments.prvb) | 151 | 145 | 230 | 4.01× | 1.34× | 0.92× |
| [First reserved tag](external/framing.prvb) | 296 | 239 | 1934 | 2.99× | 1.00× | 0.91× |
| [Word boundaries](external/words.prvb) | 545 | 567 | 629 | 2.99× | 1.21× | 1.04× |
| [Peak drawdown](external/drawdown.prvb) | 3418 | 3397 | 2532 | 1.05× | 1.35× | 1.00× |
| [Dependent routing](external/routes.prvb) | 29332 | 29375 | 29295 | 1.01× | 1.02× | 1.01× |
| [Event frequencies](external/frequency.prvb) | 1962 | 1987 | 2766 | 1.02× | 0.94× | 1.03× |

The [shared rewrite](../../compiler/crates/codegen/src/optimize/fuse.rs)
now handles multiple scalar accumulators, scalar finalization and early
returns. It preserves branches, checked operations and each read's original
index. Only the producers must traverse the whole array. A consumer with
an early return supplies no trip-count fact. The more restrictive rules
for rolling reuse and multiplication after a sum still apply. Nested loops
are excluded. An early experiment allowed those and displaced the faster
binary search plan. The routing and frequency programs are negative controls
with no eligible producer. Neither showed a meaningful improvement.

### Why the tag scan vectorized

The first fused version discarded the temporary but lost the information
that the original producer had read every word of a contiguous input prefix.
Rust compared sixteen tags per iteration. Proverb performed a series of
scalar comparisons. A pre-optimization IR trial found that alignment alone
left the scalar loop intact.

The shared plan now records only an input prefix read at the induction
variable on every iteration of a complete, total producer. The LLVM adapter
emits a `dereferenceable` operand bundle on `llvm.assume` for exactly that
prefix, without making alias or alignment promises. LLVM 23 then selected
vector comparisons and mask tests. The [IR checks](external/prefix_checks.py)
include a 193-element producer over a 4097-element input. It establishes
772 readable bytes. Fixed-index reads and partial fills supply no hint.
No proof search or proof generation runs during this stage.

In a separate [41-round control](records/languages-prefix.csv) we removed
only the operand bundle in the temporary benchmark adapter. Both arms still
fuse the scan. Long scans benefited, while testing just the first word
favored the scalar path.

| Match | Without hint ns | With hint ns | Paired speedup |
|---|---:|---:|---:|
| First | 3.77 | 6.59 | 0.54× |
| Middle | 1238 | 178 | 5.77× |
| Last | 2210 | 415 | 5.82× |
| Absent | 2315 | 387 | 6.08× |

### Remaining gaps

Prioritize the multi-read contrast filter, the branch-heavy grid recurrence,
and drawdown. Contrast still materializes an array where the new direct
peers reevaluate several neighboring samples. In grid, both LLVM builds
unrolled a branchy minimum while GCC used a conditional move. A
[separate repeat](records/languages-repeat.csv) of grid, quicksort and
Collatz confirmed the direction of those losses but changed their sizes.
For example the Rust/grid ratio moved from 0.43 to 0.76. Run repeated
trials on isolated hardware before adjusting target policy.

## Method and reproduction

Linux x86-64, AMD EPYC 9V74, native CPU, LLVM 23.1.5, Rust 1.100.1 and GCC
14.2. Each implementation was compiled separately at release settings.
C used `-O3 -march=native`, Rust used optimization level 3 and native CPU
with overflow checks off. Timed calls use the same C harness for each peer.
Order is randomized by round. There is no cross-harness LTO. Per-call
medians can differ from ratios of paired samples. The generated benchmarks
include their input generation and cycle through four arguments. External
measurements use the last random array after correctness checks. Thirteen
extra distributions and the repeats do not enter the headline counts.

The generated timing run used the saved release driver at `5eb5dcb70`.
[All 68 release objects](records/languages-objects.csv) matched the final
driver byte for byte on native and baseline x86-64. The 15 original
external kernels were timed during development and checked against that
same prior LLVM backend then and again with the final compiler. All 15
matched on native. The external historical control uses current shared
dependencies with scalar rewriting disabled. The other 28 programs were
timed with the final compiler. The planning probe structurally checked
the replacement bodies. Across 77 programs median fresh planning took
5.75 µs, median cached planning 52 ns and the worst fresh plan 1.51 ms.
This excludes verification and emission.

Set `PB` to the absolute release driver path and `PROVERB_LLVM_LIBRARY` to
the selected LLVM library. Choose available cores with AVX-512F/BW, BMI1/2
and POPCNT. From the repository root run the following.

```sh
cd perf/runtime
python3 proofs/broad.py "$PB" --cpu 4 --rounds 21 > generated.csv
python3 external/run.py "$PB" --before 5eb5dcb70 --require-identical --cpu 4 --rounds 31 > external.csv
python3 external/pipeline.py "$PB" --languages --cpu 4 --rounds 31 > pipeline.csv
python3 external/pipeline.py "$PB" --languages --holdouts --cpu 4 --rounds 31 > holdouts.csv
python3 proofs/language_report.py generated.csv external.csv pipeline.csv holdouts.csv > summary.csv
python3 external/prefix_checks.py "$PB"
python3 external/pipeline.py "$PB" --only framing --languages --distributions --read-control --cpu 3 --rounds 41 > prefix.csv
python3 external/pipeline.py "$PB" --only moments words framing drawdown routes frequency --languages --distributions --cpu 4 --rounds 31 > stress.csv
python3 proofs/broad.py "$PB" --only grid quicksort collatz --cpu 4 --rounds 31 > repeat.csv
python3 proofs/plans.py "$PB" > plans.csv
```

The archived pipeline, holdout and stress rows were collected together
and split by case. Pass `--assembly-dir DIR` to a timing runner to inspect
code. To regenerate the main table without timing, pass the four
`records/languages-*.csv` files named generated, external, pipeline and
holdouts to [language_report.py](proofs/language_report.py).
