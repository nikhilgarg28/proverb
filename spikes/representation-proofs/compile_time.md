# By-value coercion pilot, 2026-12-29

**Initial finding before optimization.** A thousand coercions with
distinct array lengths took 2.93 times as much process CPU on the pilot.
A repeat measured 2.91 times. Both were slower in all nine pairs. A run
using only one source and target type would have missed the regression.

## Scope

The baseline is the release driver on #914 at `5a13be68c7`. The pilot
uses the implementation at `05f6e4ecdc` on #994, built before a whitespace
cleanup of the embedded Foundation source. A public library body calls the
original private consuming operation. Foundation computes a proposed route
from visible shapes and facts. Core replays it and still runs RFC 0111's
comparison as an independent control. Core owns goal construction, the
exact-fact shortcut, postconditions and erasure. The measurements include
both matchers. They cannot predict the cost of a later implementation
that constructs ordinary proofs and retires the original matcher.

## Release measurements

Each number is the median of one column of the [paired samples](compile_time_samples.jsonl).
The samples are in milliseconds in execution-pair order. CPU includes
the whole driver process. The Core column measures elapsed time in
`chapter13-check` in separate instrumented runs. Ratios divide the two
medians. Host load varied, especially on the cold std runs. There is no
claim of a speedup on those workloads.

| Workload | CPU pairs | #914 CPU | Pilot CPU | Ratio | Core pairs | #914 Core | Pilot Core |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1,000 scalar coercions | 50 | 359.03 | 352.74 | 0.982× | 31 | 45.32 | 60.55 |
| 1,000 ordinary constructors | 50 | 269.27 | 269.68 | 1.002× | 31 | 12.21 | 12.03 |
| Cold std plus an empty main | 5 | 14,416 | 12,906 | 0.895× | – | – | – |
| 1,000 arrays, all length 7 | 9 | 434.36 | 449.14 | 1.034× | 9 | 82.24 | 98.58 |
| 1,000 arrays, lengths 1 through 1,000 | 9 | 434.93 | 1,273.12 | 2.927× | 9 | 150.33 | 957.34 |

For arrays, CPU and Core come from the same instrumented runs. On the
distinct-length case even the smallest paired CPU ratio was 2.60.
Core also exceeded a 5% increase on 29 of 31 scalar pairs, despite
similar whole-process time. The nine-pair repeat using the checked-in
JSON timer measured 475.93 and 1,382.89 ms CPU for distinct lengths,
166.18 and 1,112.86 ms in Core. The scalar Core increase repeated
on all nine pairs. The repository's separate instruction gate and
incremental suite have not been run for this pilot.

## Reproduce

Build each checkout in its own target directory with
`cargo build --release -p proverb-driver` from `compiler/`. Set OLD and NEW
to absolute paths to the respective `proverb` executables. From the root
of this branch, use an available CPU in place of 3 if needed.

```sh
bench=spikes/representation-proofs/compile_time.py
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 50 --std-samples 5
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 31 --cases coerce ordinary --timings
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 9 --cases varied fixed --timings
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 9 --cases coerce ordinary varied fixed --timings
```

The first run used CPU 4, the two original instrumented runs used CPU 0
and the repeat used CPU 3. All used one thread, offline checking, fresh
item caches and alternating order within each workload. Each driver had
its own warmed sysroot except for std, which rebuilt it on every sample.
The original instrumented runs read the human-readable `--timings` report.
The script now reads the same stage through `--timings-json`. The raw
file labels these sets `cpu`, `stages` and `repeat`, respectively.

## What varies inside the matcher

A fixed array carries both a key for length equality and an optional
numeric length. In the two flat array programs, the equality pattern
is identical for every call. Supplying each different literal nevertheless
creates a different term for Foundation to evaluate. The numbers matter
when deciding whether a grouping is possible.

A temporary Rust harness isolated just the quote, proposal and replay.
It compared `[bool; n]` to an array of a transparent bool wrapper for
each n from 1 through 1,000 with a stored library and a fresh process
per sample. It checked every result against the original comparison
and separately checked 1,000 mismatched lengths. The only change in a
copy of [the quoting code](../../compiler/crates/core/src/chapter13/coerce/route.rs)
was to pass zero (unknown) for the optional literal while retaining the
length key. Five pairs gave the following times in milliseconds.

| Quote | Samples | Median |
|---|---|---:|
| Literal | 1073.077, 747.871, 1005.893, 921.951, 840.052 | 921.951 |
| Equality key only | 5.798, 6.184, 6.671, 6.310, 7.184 | 6.310 |

That experiment changes no release driver. Applying it everywhere loses
valid derivations. For example, grouping three pairs into five elements
is impossible. With the counts hidden, a proposed join displaces a given
fact and then fails replay. A zero inner stride has the same problem.
The [stored library regression](../../compiler/crates/sysroot/tests/coerce_policy.rs)
checks both directions and failed with the blanket change.

The proposed experiment was to retain exact length keys and omit only numeric
values proven irrelevant to grouping on **both** sides. Keep the full
literal path for nested shapes and recheck every proposal with the
original facts, caller access and types. Measure repeated scalar costs
separately. Any reuse should apply only to the proposed route. Rerun the
release matrix before considering another public operation.

## Reusing proposals under the 5% budget

At the owner's request the budget remains 5%. The first optimization
(`52eb91a4`, labeled `reuse` in the samples) keeps a successful suggestion
with its program, store, scope and caller module. It bypasses the cache
when a relevant type equality or structural fact is available. For two
arrays with equal lengths, only a successful element comparison can
be reused across lengths. Both element types, including all their inner
lengths, remain part of the key. Grouping, mismatches and caller facts
retain the original numeric information.

Each use still compares the proposed derivation against the original
comparison in the current context. The cache contains no proofs, field
values, permissions or postconditions. The stored-library test checks
the selected derivation for 1,587 inputs and four fallback cases. It
also checks that 1,000 fresh lengths after the first successful element
comparison add no terms and that zero counts, caller visibility and
local type equalities still affect the answer.

The first repeat overlapped a compiler build on other CPUs. Use these
results to locate potential regressions. They are too variable to
establish the budget on their own.

| Workload | #914 CPU (ms) | First fix CPU (ms) | Change | Core wall change |
|---|---:|---:|---:|---:|
| Scalar | 458.49 | 445.01 | −2.94% | −0.20% |
| Ordinary | 368.00 | 348.64 | −5.26% | +10.22% |
| Fixed | 529.54 | 637.50 | +20.39% | +12.19% |
| Varied | 603.94 | 610.94 | +1.16% | −5.12% |
| Cold std | 22,246.75 | 23,485.87 | +5.57% | – |

These are ratios of medians over 31 pairs per workload and five pairs
for std. On the fixed case the median of the individual paired CPU
ratios gave +2.07%, a sign of sensitivity to the distribution. Use
the same ratio of medians as before for the decision.

### Separate stores

The parallel checker supplies a fresh local store to each body. A test
that forks sibling stores after the first successful proposal measured
362 additional terms in the first sibling on the first fix. The second
optimization (`4c5a4e90`) retains a proposal across those stores only
within a worker for one immutable program and only when the entire key
is free of term IDs and parameters. That condition also applies inside
type arguments. Two stores can assign the same ID to different terms.
The new test observes zero additional terms in both sibling stores and
checks each answer against the independent comparison. It covers sharing
between two bodies on the same worker. Separate workers share no cache.

To reproduce the `reuse` samples, set NEW to the first fix and run

```sh
taskset -c 4 python3 "$bench" "$OLD" "$NEW" --samples 31 --std-samples 5 --cases coerce ordinary fixed varied std --timings
```

### Release with reuse across bodies

These are paired runs of #914 and `4c5a4e90` after both release builds
finished, with other test and profiling jobs paused. The second column
pair is process CPU, including startup. The last pair is elapsed time
in `chapter13-check` in the same runs. Times are milliseconds.

| Workload | #914 CPU | New CPU | Change | #914 Core | New Core | Change |
|---|---:|---:|---:|---:|---:|---:|
| Scalar | 297.36 | 280.72 | −5.59% | 40.34 | 40.21 | −0.33% |
| Ordinary | 240.25 | 229.57 | −4.44% | 11.06 | 11.22 | +1.45% |
| Fixed | 316.57 | 295.91 | −6.53% | 53.38 | 52.66 | −1.34% |
| Varied | 403.25 | 401.07 | −0.54% | 133.91 | 124.85 | −6.77% |
| Cold std | 13,878.91 | 16,351.78 | +17.82% | – | – | – |

The scalar and varying-length regressions disappeared. On cold std
only two pairs exceeded 5%, but the ratio of the medians was over
budget. The median paired increase was 4.77%. Repeat cold std on
a second CPU with 11 pairs to check that result.

An additional stress test uses two workers. The variation was again
large. On the fixed workload the median pair showed a 4.25% decrease
despite the larger median in the new column. Repeat with 31 pairs.

| Two workers | #914 CPU | New CPU | Change | #914 Core | New Core | Change |
|---|---:|---:|---:|---:|---:|---:|
| Scalar | 400.54 | 418.13 | +4.39% | 50.89 | 55.47 | +8.99% |
| Ordinary | 310.38 | 297.51 | −4.15% | 17.65 | 16.13 | −8.59% |
| Fixed | 666.79 | 728.68 | +9.28% | 124.70 | 142.49 | +14.26% |
| Varied | 700.84 | 817.89 | +16.70% | 143.40 | 153.35 | +6.94% |

Set NEW to the worker-local fix. The raw samples label these two runs
`parallel` and `parallel-2` respectively. The suffix indicates a run with
two workers.

```sh
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 31 --std-samples 5 --cases coerce ordinary fixed varied std --timings
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 11 --cases coerce ordinary fixed varied --timings --threads 2
```

### Repeats

On CPU 2 the cold std repeat measured **16,623.60 ms** on #914 and
**16,305.37 ms** on the pilot (−1.91%). Two of 11 pairs exceeded 5%.
Pooling the five original pairs on CPU 3 and the 11 repeat pairs yields
a 0.77% increase in the ratio of medians, and a 1.65% increase in the
median paired ratio. The cold std slowdown did not reproduce. Keep both
runs because their spread is large.

The labels are `cold-repeat` and `parallel-2-repeat`, respectively.

```sh
taskset -c 2 python3 "$bench" "$OLD" "$NEW" --samples 11 --cases std
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 31 --cases coerce ordinary fixed varied --timings --threads 2
```

| Two workers, 31 pairs | #914 CPU | New CPU | Change | #914 Core | New Core | Change |
|---|---:|---:|---:|---:|---:|---:|
| Scalar | 455.35 | 418.87 | −8.01% | 60.70 | 61.74 | +1.71% |
| Ordinary | 310.45 | 285.70 | −7.97% | 17.79 | 15.92 | −10.48% |
| Fixed | 486.48 | 489.04 | +0.53% | 96.84 | 97.56 | +0.74% |
| Varied | 485.18 | 524.79 | +8.16% | 92.86 | 98.43 | +5.99% |

The varied workload with two workers exceeded 5% in 22 of 31 CPU pairs,
so the wider migration remains on hold at this revision. A further 31
pairs on that workload measured medians of 632.00 and 691.85 ms CPU.
Here are the stage samples retained from the JSON reports (`stages-2`).
The same input and flags apply. This profile reuses a separate checked
sysroot for each driver. Each invocation uses its own item cache.

| Stage | #914 wall (ms) | New wall (ms) |
|---|---:|---:|
| Generic growth | 3.73 | 5.97 |
| Core | 123.94 | 130.96 |
| Erase | 44.61 | 75.75 |
| Backend preparation | 2.09 | 4.90 |

### Instruction cross-check

For each row, the same script input was checked once per release with
a warm sysroot and a fresh item cache. Cachegrind 3.27.1 counts the whole
process (`--tool=cachegrind --cache-sim=no --branch-sim=no`). This host
needed the profiled child to use the fallback read of `/proc/self/auxv`
for Valgrind to supply guest addresses. Native timings have no such
setting. Two-worker instruction counts include scheduling and can vary.
This experiment and the repository's per-stage CI instruction gate
measure different things.

| Workload | Workers | #914 instructions | Worker reuse | Change |
|---|---:|---:|---:|---:|
| Scalar | 1 | 1,296,396,798 | 1,294,370,840 | −0.16% |
| Ordinary | 1 | 1,081,708,472 | 1,083,340,686 | +0.15% |
| Fixed | 1 | 1,415,251,699 | 1,417,838,975 | +0.18% |
| Varied | 1 | 1,772,649,958 | 1,796,470,771 | +1.34% |
| Fixed | 2 | 1,762,799,160 | 1,768,082,666 | +0.30% |
| Varied | 2 | 1,774,768,130 | 1,898,651,884 | +6.98% |

The two-worker instruction difference between fixed and varying lengths
suggests repeated work per type. On a small three-element conversion
the C backend emitted five function bodies instead of two. The extra
functions pass arguments and type records to a shared conversion.
The next optimization can avoid generating those calls after checking
the entire library body.

## Erasing the checked forwarder

Release `8908b9c9` keeps the same ordinary method, strategy and independent
comparison. After checking it can lower a call directly to the inner
move. Inspect the whole runtime body, type parameter order, argument
and return temporary. Only use declarations and bodies from the immutable
prefix of the current program. Standalone erasure and editable client
functions keep the ordinary path. Never infer permission to do a move
from the optimization. [The regression](../../compiler/crates/driver/tests/coerce.rs)
counts function definitions before C optimization. It failed on
`4c5a4e90` with five instead of two.

The first 31-pair profile of the two-worker varied workload after this
change (`fold-stages-2`) measured 518.73 and 485.51 ms of process CPU.
These are medians of separate runs from the earlier profile. Compare the
columns within each run.

| Stage | #914 wall (ms) | Folded wall (ms) | Change in ms |
|---|---:|---:|---:|
| Generic growth | 3.31 | 4.22 | +0.91 |
| Core | 102.56 | 94.03 | −8.54 |
| Erase | 37.05 | 35.87 | −1.18 |
| Backend preparation | 1.44 | 1.80 | +0.36 |

The largest regression was in erasure. The generic growth and backend
preparation timers in this run remain higher in percentage terms. The
method still forwards to another generic function in checked Core.
These are wall-clock observations in a stress program. The pilot budget
uses whole-driver CPU and investigates the stage measurements alongside
it. The CI instruction gate must still be checked independently.

Reproduce the stage profile and the two-worker repeat (`fold-2`) with

```sh
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 31 --cases varied --threads 2 --timings --stage generic-growth --stage erase --stage backend-prepare
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 31 --cases coerce ordinary fixed varied --threads 2 --timings
```

| Two workers, 31 pairs | #914 CPU | Folded CPU | Change | #914 Core | Folded Core | Change |
|---|---:|---:|---:|---:|---:|---:|
| Scalar | 462.85 | 450.18 | −2.74% | 65.43 | 67.86 | +3.72% |
| Ordinary | 273.63 | 265.87 | −2.84% | 14.40 | 14.22 | −1.27% |
| Fixed | 465.34 | 465.05 | −0.06% | 99.28 | 90.28 | −9.07% |
| Varied | 510.52 | 476.39 | −6.68% | 97.50 | 95.61 | −1.93% |

The one-worker rerun (`fold`) used the same release at `8908b9c9`.
Times in both tables are milliseconds. The paired raw samples include
the Core wall timer even when it is close to the limit.

```sh
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 31 --std-samples 7 --cases coerce ordinary fixed varied std --timings
```

| One worker, 31 pairs | #914 CPU | Folded CPU | Change | #914 Core | Folded Core | Change |
|---|---:|---:|---:|---:|---:|---:|
| Scalar | 260.81 | 250.07 | −4.12% | 34.67 | 36.38 | +4.93% |
| Ordinary | 261.40 | 230.19 | −11.94% | 12.17 | 11.76 | −3.40% |
| Fixed | 312.33 | 292.70 | −6.28% | 51.49 | 52.80 | +2.53% |
| Varied | 370.73 | 350.11 | −5.56% | 119.48 | 111.77 | −6.45% |

The fresh std check took 13.826 s and 12.280 s over seven pairs
(−11.18%). Two control samples took more than 22 s. Retain both and
avoid inferring a speedup from this noisy run. The largest positive
Core delta in the two release comparisons was +4.93%. No measured
whole-driver workload needed an exception to the 5% budget.

The pre-optimization C output for the array example is byte-for-byte
identical to the #914 output (399 lines). Cachegrind instruction counts
for the folded driver on the same inputs confirm the erasure result.

| Input | Workers | #914 instructions | Folded instructions |
|---|---:|---:|---:|
| Scalar | 1 | 1,296,396,798 | 1,303,094,887 |
| Ordinary | 1 | 1,081,708,472 | 1,083,324,829 |
| Fixed | 1 | 1,415,251,699 | 1,427,097,644 |
| Varied | 1 | 1,772,649,958 | 1,700,228,653 |
| Fixed | 2 | 1,762,799,160 | 1,776,832,377 |
| Varied | 2 | 1,774,768,130 | 1,791,732,168 |

Cold std instruction counts of 51,597,594,754 and 51,695,896,082
compare the control and **4c5a4e90** only. Both the release timing
table and the warm instruction counts above use the final pilot.

## Expanded build, 2026-12-30

At `114a8acb`, the expanded implementation checks the actual proof
arguments, derives the reader laws and uses bounded stores for large
non-incremental checks. The pilot above measured a different program.
The control here remains #914 at `5a13be68`. The new `reader` case
derives `TryFromBytes` for a C-layout header with eight byte fields.

Each row uses the ratio of column medians. CPU is process time in
milliseconds. Core is the change in elapsed time in `chapter13-check`.
The last digit in the run label gives the worker count. The repeat used
101 alternating pairs per warm case and 11 pairs for cold std. Keep
both runs because the machine was also compiling and testing other
targets. Scheduling makes the elapsed times particularly noisy.

```sh
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 31 --std-samples 7 --cases varied fixed coerce ordinary reader std --timings
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 31 --cases varied fixed coerce ordinary reader --timings --threads 2
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 101 --cases varied fixed coerce ordinary reader --timings --threads 1
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 101 --cases varied fixed coerce ordinary reader --timings --threads 2
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 11 --cases std --threads 1
```

| Run | Case | Pairs | #914 CPU | #994 CPU | CPU change | Core change |
|---|---|---:|---:|---:|---:|---:|
| `bounded-1` | varied | 31 | 516.77 | 550.15 | +6.46% | +12.31% |
| `bounded-1` | fixed | 31 | 403.71 | 374.94 | -7.13% | -21.05% |
| `bounded-1` | coerce | 31 | 355.99 | 360.62 | +1.30% | -1.37% |
| `bounded-1` | ordinary | 31 | 300.21 | 299.79 | -0.14% | -1.43% |
| `bounded-1` | reader | 31 | 485.46 | 511.46 | +5.36% | -16.66% |
| `bounded-1` | std | 7 | 19,062.24 | 19,001.99 | -0.32% | – |
| `bounded-2` | varied | 31 | 487.03 | 533.20 | +9.48% | +19.22% |
| `bounded-2` | fixed | 31 | 504.19 | 403.03 | -20.06% | -54.50% |
| `bounded-2` | coerce | 31 | 399.33 | 368.46 | -7.73% | -36.21% |
| `bounded-2` | ordinary | 31 | 316.50 | 297.06 | -6.14% | -23.01% |
| `bounded-2` | reader | 31 | 411.98 | 413.67 | +0.41% | -16.58% |
| `repeat-bounded-1` | varied | 101 | 371.34 | 396.72 | +6.83% | +14.08% |
| `repeat-bounded-1` | fixed | 101 | 298.38 | 297.76 | -0.21% | -11.56% |
| `repeat-bounded-1` | coerce | 101 | 275.87 | 288.57 | +4.61% | -3.06% |
| `repeat-bounded-1` | ordinary | 101 | 228.22 | 236.96 | +3.83% | +5.75% |
| `repeat-bounded-1` | reader | 101 | 354.25 | 359.03 | +1.35% | -23.39% |
| `repeat-bounded-2` | varied | 101 | 472.27 | 524.22 | +11.00% | +23.67% |
| `repeat-bounded-2` | fixed | 101 | 476.91 | 392.41 | -17.72% | -54.56% |
| `repeat-bounded-2` | coerce | 101 | 405.53 | 384.01 | -5.31% | -32.54% |
| `repeat-bounded-2` | ordinary | 101 | 270.87 | 279.12 | +3.05% | -6.80% |
| `repeat-bounded-2` | reader | 101 | 386.07 | 400.13 | +3.64% | -21.17% |
| `repeat-bounded-1` | std | 11 | 18,965.99 | 19,195.83 | +1.21% | – |

The varied case still exceeds 5% in both runs and at both worker
counts. In the repeat, 52 of 101 one-worker pairs and 80 of 101
two-worker pairs exceeded 5% CPU. The one-worker ordinary case
also exceeded 5% in the repeat's elapsed Core timer. For the reader,
the first one-worker result was +5.36% CPU and the repeat was +1.35%.

The single-worker instruction counts are closer. On varied lengths
the control used 1,772,649,958 and this release 1,813,981,515
(+2.33%). These are counts on the same generated input, separate
from the repository's instruction check against the merge base.

## Validating stored terms once, 2026-12-30

At `cce03e3c` the kernel still validates the function and every argument
of an incoming application, including variables, reservations and
noncanonical numerals. It reuses the application when the components
are unchanged. A rewritten component still forces reconstruction.
At `7c9ad17f` the search defers a scan for a missing snapshot until
a goal fails, when a candidate is found in the original scope. The
checker still checks that candidate in the kernel. A filtered scope
or a result projection can change the context, so those retain the
separate check.

Both runs compare the release at `7c9ad17f` with the same #914 release
and use the commands and units in the preceding section. The five warm
inputs exported identical Core programs and proof terms to `114a8acb`
after removing the library identity. The paired samples are in
[the same file](compile_time_samples.jsonl), with `pilot` denoting #994.

| Run | Case | Pairs | #914 CPU | #994 CPU | CPU change | Core change |
|---|---|---:|---:|---:|---:|---:|
| `defer-1` | varied | 31 | 589.63 | 596.26 | +1.12% | +7.58% |
| `defer-1` | fixed | 31 | 450.23 | 397.30 | -11.76% | -27.49% |
| `defer-1` | coerce | 31 | 393.12 | 387.71 | -1.38% | -10.28% |
| `defer-1` | ordinary | 31 | 332.80 | 328.84 | -1.19% | -1.55% |
| `defer-1` | reader | 31 | 534.15 | 563.41 | +5.48% | -18.19% |
| `defer-1` | std | 7 | 22,185.24 | 21,969.93 | -0.97% | – |
| `defer-2` | varied | 31 | 1,762.80 | 1,831.01 | +3.87% | +12.61% |
| `defer-2` | fixed | 31 | 1,269.45 | 762.49 | -39.94% | -71.79% |
| `defer-2` | coerce | 31 | 946.50 | 1,022.36 | +8.01% | -12.36% |
| `defer-2` | ordinary | 31 | 871.36 | 839.02 | -3.71% | -20.76% |
| `defer-2` | reader | 31 | 819.93 | 775.21 | -5.45% | +3.34% |
| `repeat-defer-1` | varied | 101 | 548.93 | 559.15 | +1.86% | +2.78% |
| `repeat-defer-1` | fixed | 101 | 386.54 | 377.83 | -2.25% | -24.31% |
| `repeat-defer-1` | coerce | 101 | 378.32 | 369.60 | -2.31% | -9.30% |
| `repeat-defer-1` | ordinary | 101 | 300.19 | 301.40 | +0.40% | -1.96% |
| `repeat-defer-1` | reader | 101 | 502.13 | 504.66 | +0.50% | -20.36% |
| `repeat-defer-2` | varied | 101 | 482.69 | 506.50 | +4.93% | +14.91% |
| `repeat-defer-2` | fixed | 101 | 531.75 | 413.99 | -22.15% | -57.88% |
| `repeat-defer-2` | coerce | 101 | 446.43 | 405.00 | -9.28% | -30.34% |
| `repeat-defer-2` | ordinary | 101 | 316.21 | 307.65 | -2.71% | +22.95% |
| `repeat-defer-2` | reader | 101 | 418.01 | 429.88 | +2.84% | -21.08% |
| `repeat-defer-1` | std | 11 | 20,000.21 | 19,863.76 | -0.68% | – |

The first run was noisy. The reader with one worker and the scalar
conversion with two exceeded 5% process CPU. In the larger repeat,
all ratios of median process CPU times came within 5%. The closest
was varied lengths with two workers, 482.69 to 506.50 ms (+4.93%).
The median of its individual pair ratios was +5.97%, and 58 of 101
pairs exceeded 5%. Treat it as marginal. The single-worker instruction
count on this workload fell to 1,764,249,894 (−0.47% against #914).

The Core wall timer for varied lengths with two workers rose 12.61%
in the first run and 14.91% in the repeat. This stage remains slower.
The two-worker ordinary case moved from −20.76% to +22.95% on this
timer. Its median paired change on the repeat was −0.18%. The CPU
budget uses the entire process, and the repository separately checks
per-stage instructions against the merge base. Neither establishes
an elapsed-time bound for a particular stage.

## Short serial tails, 2026-12-30

At `7c9ad17f`, switching stores after 8,192 term slots brought the
long-function instruction check to 888,106,547 instructions, 14.92%
above the merge base. There are only 20 long functions. Setting up
a worker discards useful caches, and a short tail gives it little
opportunity to reuse the replacements. At `b40568d1` the serial
checker keeps its store if less than one full batch of 64 jobs remains.
The same workload took 685,131,624 instructions, 11.34% below the
merge base. The parallel path is unchanged.

These [samples](compile_time_samples.jsonl) use the same release flags
and #914 control. As above, CPU is process time in milliseconds, Core
is elapsed time in the checking stage and the change compares column
medians. The new build exported the same five programs and proof
terms after excluding the library identity.

```sh
taskset -c 3 python3 "$bench" "$OLD" "$NEW" --samples 101 --std-samples 11 --cases varied fixed coerce ordinary reader std --timings
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 101 --threads 2 --cases varied fixed coerce ordinary reader --timings
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --samples 201 --threads 2 --cases varied --timings
```

| Run | Case | Pairs | #914 CPU | #994 CPU | CPU change | Core change |
|---|---|---:|---:|---:|---:|---:|
| `tail-1` | varied | 101 | 692.54 | 702.83 | +1.49% | +7.08% |
| `tail-1` | fixed | 101 | 484.46 | 461.10 | -4.82% | -23.69% |
| `tail-1` | coerce | 101 | 466.30 | 480.21 | +2.98% | -6.50% |
| `tail-1` | ordinary | 101 | 380.15 | 383.22 | +0.81% | -5.93% |
| `tail-1` | reader | 101 | 572.56 | 588.36 | +2.76% | -22.62% |
| `tail-1` | std | 11 | 15,871.16 | 15,750.19 | -0.76% | – |
| `tail-2` | varied | 101 | 544.37 | 577.18 | +6.03% | +14.07% |
| `tail-2` | fixed | 101 | 532.70 | 400.24 | -24.86% | -58.68% |
| `tail-2` | coerce | 101 | 423.17 | 380.42 | -10.10% | -28.51% |
| `tail-2` | ordinary | 101 | 298.58 | 297.63 | -0.32% | -25.14% |
| `tail-2` | reader | 101 | 392.81 | 405.43 | +3.21% | -20.05% |
| `repeat-tail-2` | varied | 201 | 475.68 | 508.92 | +6.99% | +10.49% |

**The 5% CPU budget remains open.** Ten of eleven comparisons are
within budget. Varied lengths with two workers exceeded it in both
runs. The 201-pair repeat used 33.24 ms more CPU per 1,000 functions.
131 of those pairs exceeded 5%. The corresponding elapsed Core timer
rose 10.49%. The 4.93% result on the previous release was marginal
and did not hold up on repetition.

### Instruction counts

These are the repository's Callgrind workloads. The local
`xtask bench-gate-run --base origin/main` run at `43aa345f` supplied
the base counts at the common ancestor `6537054e`. Reused the exact
generated files in `compiler/target/bench` and the same `bench-one`
commands, counting the measured function and dividing by the reported
`per` as `xtask` does. The #994 column uses `b40568d1` for Core,
elaboration, filling and std. The source, resolution and type-checking
rows are from `7c9ad17f`, before the change confined to Core body
scheduling. Rebuilt #914 at `5a13be68` for the two front-end rows.
The package consists of twenty copies of the same litmus files.

| Case | Merge base | #914 | #994 | #994 vs base |
|---|---:|---:|---:|---:|
| small | 232,700,964 | – | 149,077,972 | -35.94% |
| long | 772,799,270 | – | 685,131,624 | -11.34% |
| source | 385,969,747 | – | 347,561,984 | -9.95% |
| package | 7,765,950,991 | 9,917,401,980 | 10,297,187,743 | +32.59% |
| types | 39,717,058,998 | 46,244,404,783 | 47,338,938,074 | +19.19% |
| elab | 1,105,737,667 | – | 1,113,416,468 | +0.69% |
| fill | 177,955,724 | – | 94,238,963 | -47.04% |
| std/line | 537,480 | – | 540,525 | +0.57% |

The instruction check against the merge base still fails on name
resolution and type checking. The same inputs show that #994 adds
3.83% and 2.37% respectively on top of #914. The older exception on
#914 does not apply here. The one-copy profiles spent 106,892,980
of 1,080,272,282 resolution instructions in derive expansion. Name
lookup, path handling and walking the generated syntax also cost
time. In the type checker, looking up resolved uses and finding syntax
children accounted for 4.35% and 4.15% of 4,421,733,552 instructions.
Those profiles include the embedded library. Multiplying their
numbers by twenty would count the library twenty times.

## Local field proofs, 2026-12-30

The release binaries are #914 at `5a13be68` and #994 at `521d656f`.
The later edits at `fe03b9b0` add a client and a test. The new compiler
can use an independent child image proof inside a record. Foundation
compares ordered field descriptions, including visible, reversible
projections. The compiler still proposes shapes, checks the route and
generates proof conditions. This measures the cost of that implementation.

The new `distinct` workload uses 1,000 `u32` conversions into 1,000
different transparent types. The `coerce` case repeats a single pair.
The `varied` case changes array lengths. The small
`reader` control derives a reader for eight fields. The `std` case
rebuilds the standard library from scratch.

The [samples](compile_time_samples.jsonl) include both sweeps. The first
(`pieces-load`) used 15 pairs per warm comparison and three cold pairs
alongside builds, tests and instruction counting. Treat it as exploratory.
The repeat used two CPUs for the benchmarks. During the first serial
`distinct` case I finished pinning the background jobs to other CPUs.
I repeated that case with per-stage timing as `pieces-profile-1`.
There was still shared host and memory traffic.

To repeat, use the release binaries above as OLD and NEW. Each warm
test here reused the corresponding binary's own prebuilt sysroot and
called `compile_time.run` with a fresh item cache, alternating which
binary ran first. The equivalent CLI builds fresh sysroots once before
starting its warm samples. Adjust the CPU numbers for the host.

```sh
bench=spikes/representation-proofs/compile_time.py
for n in 1 2
do
  taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --threads "$n" --samples 31 \
    --cases distinct varied fixed coerce ordinary reader --timings
done
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --threads 1 --samples 31 \
  --cases distinct --timings --stage typecheck --stage std-load \
  --stage chapter13-frontend --stage erase
taskset -c 2,3 python3 "$bench" "$OLD" "$NEW" --threads 1 --samples 5 --cases std
```

The number after the run name is the worker count. CPU is total process
time in ms. Change compares the column medians. Paired is the median of
the ratios within each pair. Over counts pairs that used over 5% more
CPU. Core compares medians of elapsed time in `chapter13-check`.

| Run | Case | Pairs | #914 CPU | #994 CPU | Change | Paired | Over | Core |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| pieces-1 | distinct | 31 | 773.13 | 886.85 | +14.71% | +11.29% | 18 | +38.57% |
| pieces-1 | varied | 31 | 472.23 | 450.16 | -4.67% | -7.99% | 7 | -2.02% |
| pieces-1 | fixed | 31 | 327.29 | 315.14 | -3.71% | -5.39% | 2 | -30.64% |
| pieces-1 | coerce | 31 | 304.49 | 296.20 | -2.72% | -4.88% | 7 | -10.92% |
| pieces-1 | ordinary | 31 | 256.71 | 247.87 | -3.45% | -3.90% | 6 | -9.38% |
| pieces-1 | reader | 31 | 426.72 | 433.01 | +1.47% | -0.59% | 10 | -20.17% |
| pieces-2 | distinct | 31 | 631.69 | 710.95 | +12.55% | +11.81% | 28 | +33.88% |
| pieces-2 | varied | 31 | 529.72 | 553.75 | +4.54% | +4.27% | 14 | +11.60% |
| pieces-2 | fixed | 31 | 548.61 | 420.45 | -23.36% | -20.69% | 2 | -59.36% |
| pieces-2 | coerce | 31 | 444.53 | 406.31 | -8.60% | -8.46% | 1 | -35.15% |
| pieces-2 | ordinary | 31 | 297.92 | 308.34 | +3.50% | +1.94% | 13 | +8.15% |
| pieces-2 | reader | 31 | 433.61 | 440.34 | +1.55% | +0.90% | 13 | -21.22% |
| pieces-profile-1 | distinct | 31 | 1,006.48 | 1,065.11 | +5.82% | +5.34% | 16 | +34.97% |
| pieces-1 | std | 5 | 19,810.36 | 19,431.31 | -1.91% | -2.81% | 0 | – |

**The 5% gate remains open.** The cost hidden by repeating one type
pair shows up when the target types differ. In the two-worker run,
28 of the 31 pairs of `distinct` exceeded the limit. Switching to one
worker did not eliminate the regression. The first serial comparison
included concurrent activity on the same CPUs. The additional
`pieces-profile-1` run on separate CPUs still measured +5.82% CPU
(16 of 31 pairs over budget). The size of the slowdown varies between
runs. A pass on `varied` in this sample does not erase previous misses.

| Elapsed stage in pieces-profile-1 | #914 ms | #994 ms | Change |
|---|---:|---:|---:|
| typecheck | 94.89 | 95.65 | +0.80% |
| std-load | 121.25 | 126.32 | +4.18% |
| chapter13-frontend | 217.47 | 204.87 | -5.80% |
| chapter13-check | 277.51 | 374.57 | +34.97% |
| erase | 62.74 | 57.24 | -8.77% |

Core is the largest measured stage increase. Stage medians are elapsed
times and cannot be added to obtain the change in process CPU.
The existing proposal cache uses exact type pairs for these inputs.
A thousand different nominal wrappers cannot reuse one pair's entry.
The measurements do not attribute the whole increase to the cache.
A replacement should compare proof construction and proof checking
separately on both workloads. Even if the construction can be shared,
the evidence must still refer to each actual type, visible constructor
and payload.

### Local pilot instruction counts

I repeated the five Core, elaboration and standard library Callgrind
cases using the same generated files, `bench-one` invocations and
per-unit division as in the earlier instruction comparison.

| Case | Merge base `6537054e` | Pilot `521d656f` | Change |
|---|---:|---:|---:|
| small | 232,700,964 | 149,015,025 | −35.96% |
| long | 772,799,270 | 685,094,628 | −11.35% |
| elab | 1,105,737,667 | 1,113,090,517 | +0.66% |
| fill | 177,955,724 | 93,963,983 | −47.20% |
| std/line | 537,480 | 540,446 | +0.55% |

These five counts stay within budget. This was a partial run.
It did not repeat the source, package or types cases. The prior
resolution and type-checking failures against the merge base remain
open in addition to the release-driver regression against #914.

## Reversible keys and directional slices, 2026-12-30

The comparator remains #914 at `5a13be68`. The Foundation build
(`3232b639`) shares evaluations of the library's closed route function.
Replay checks each result at its actual types. The bindings build (`81871a7a`) adds
reuse of interned formal parameters and the closed portion of opaque
storage. Both include the new Foundation proofs. Both still check
structural implications supplied by the existing Core matcher.

The [raw samples](compile_time_samples.jsonl) include all completed
rows, including an initial run under load and the completed row of an
interrupted repeat. Those two runs overlapped other tests or benchmarks.
The three-driver sweep alternated forward and reverse order on CPUs 1
and 2 with a separate warmed sysroot per driver. The first row briefly
overlapped another timing run. The two-driver repeat used the same CPUs
and fresh item caches. Background jobs on the shared host contribute
noise. The cold std check rebuilt the sysroot on every invocation.
For example, the warm runs used the following flags with the per-stage
timers enabled.

```sh
bench=spikes/representation-proofs/compile_time.py
for threads in 1 2
do
    taskset -c 1,2 python3 "$bench" "$OLD" "$FOUNDATION" "$BINDINGS" \
        --cases distinct varied fixed coerce ordinary reader --samples 15 --threads "$threads" \
        --stage typecheck --stage std-load --stage chapter13-frontend --stage chapter13-check --stage erase
    taskset -c 1,2 python3 "$bench" "$OLD" "$BINDINGS" \
        --cases distinct --samples 31 --threads "$threads" \
        --stage typecheck --stage std-load --stage chapter13-frontend --stage chapter13-check --stage erase
done
taskset -c 1,2 python3 "$bench" "$OLD" "$BINDINGS" --cases std --samples 5 --threads 1
```

The suffix gives the worker count. CPU change compares column medians.
Paired change is the median of per-pair ratios. The next column counts
individual pairs over the 5% limit. The last column reports elapsed
time in `chapter13-check`.

| Build | Workload | Pairs | #914 CPU ms | #994 CPU ms | CPU change | Paired | Over | Core |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| foundation-load-1 | distinct | 11 | 682.20 | 784.93 | +15.06% | +17.81% | 8 | +34.31% |
| foundation-rerun-1 | distinct | 15 | 620.66 | 609.50 | -1.80% | -1.72% | 5 | +43.39% |
| foundation-sweep-1 | distinct | 15 | 714.42 | 752.09 | +5.27% | +9.95% | 9 | +25.10% |
| bindings-sweep-1 | distinct | 15 | 714.42 | 699.57 | -2.08% | +1.38% | 7 | +18.51% |
| foundation-sweep-2 | distinct | 15 | 800.87 | 840.21 | +4.91% | +2.12% | 6 | +12.21% |
| bindings-sweep-2 | distinct | 15 | 800.87 | 832.02 | +3.89% | +6.10% | 8 | +6.70% |
| foundation-sweep-1 | varied | 15 | 540.20 | 543.58 | +0.63% | +4.54% | 7 | +3.66% |
| bindings-sweep-1 | varied | 15 | 540.20 | 527.91 | -2.28% | -0.02% | 4 | -9.53% |
| foundation-sweep-2 | varied | 15 | 579.53 | 593.67 | +2.44% | +0.35% | 6 | +4.12% |
| bindings-sweep-2 | varied | 15 | 579.53 | 577.86 | -0.29% | -0.55% | 5 | +2.71% |
| foundation-sweep-1 | fixed | 15 | 394.12 | 358.82 | -8.96% | -7.00% | 2 | -32.50% |
| bindings-sweep-1 | fixed | 15 | 394.12 | 363.37 | -7.80% | -8.45% | 0 | -39.02% |
| foundation-sweep-2 | fixed | 15 | 607.91 | 454.78 | -25.19% | -23.95% | 0 | -65.87% |
| bindings-sweep-2 | fixed | 15 | 607.91 | 438.84 | -27.81% | -25.97% | 0 | -68.52% |
| foundation-sweep-1 | coerce | 15 | 379.62 | 382.91 | +0.86% | -2.15% | 7 | -9.84% |
| bindings-sweep-1 | coerce | 15 | 379.62 | 379.14 | -0.13% | -0.28% | 7 | -12.56% |
| foundation-sweep-2 | coerce | 15 | 495.62 | 436.53 | -11.92% | -11.93% | 2 | -50.70% |
| bindings-sweep-2 | coerce | 15 | 495.62 | 427.07 | -13.83% | -17.05% | 1 | -46.26% |
| foundation-sweep-1 | ordinary | 15 | 342.42 | 359.29 | +4.93% | +0.49% | 5 | +10.55% |
| bindings-sweep-1 | ordinary | 15 | 342.42 | 329.33 | -3.82% | -2.26% | 5 | -3.12% |
| foundation-sweep-2 | ordinary | 15 | 384.09 | 385.12 | +0.27% | -2.42% | 3 | -0.98% |
| bindings-sweep-2 | ordinary | 15 | 384.09 | 377.39 | -1.75% | -3.70% | 3 | -17.88% |
| foundation-sweep-1 | reader | 15 | 502.80 | 518.79 | +3.18% | +0.63% | 6 | -20.85% |
| bindings-sweep-1 | reader | 15 | 502.80 | 523.73 | +4.16% | +2.66% | 7 | -22.75% |
| foundation-sweep-2 | reader | 15 | 549.61 | 577.00 | +4.98% | +2.40% | 5 | -26.43% |
| bindings-sweep-2 | reader | 15 | 549.61 | 546.43 | -0.58% | +1.14% | 2 | -30.16% |
| bindings-repeat-1 | distinct | 31 | 703.65 | 744.14 | +5.75% | +3.32% | 15 | +34.36% |
| bindings-repeat-2 | distinct | 31 | 811.94 | 887.98 | +9.36% | +5.54% | 16 | +12.92% |
| bindings-1 | std | 5 | 21,635.26 | 20,101.89 | -7.09% | -6.18% | 0 | – |

The 15-sample bindings sweep stayed inside the 5% CPU budget on all
twelve warm comparisons. The 31-pair repeat missed it on distinct
nominal wrappers with both worker counts. With one worker, the two
summaries even fall on opposite sides of the limit. Every measured
distinct run spent more elapsed time checking Core. The short sweep
alone is insufficient to clear the gate.

Callgrind on one complete driver invocation for the same 1,000 distinct
wrappers, with one worker, a warm sysroot, a fresh cache and the JSON
timing flag, counted 2,211,348,780 instructions for #914 and 2,328,245,981
for the bindings build (+5.29%). This compares the full process. The
separate per-stage CI counter measures selected functions in `xtask`.

The ordinary `bench-run --record` attempted on the earlier pilot
(`521d656f`) also reported 1,069 errors on `imports-qualified`. Checking
the 200-copy package exceeded the host's memory limit. No performance
record was produced. The twenty-copy Callgrind package is independent
of that failed run.

## Checking snapshot equations in one store, 2026-12-30

The candidate at `a3e1adb6` lowers the expected constructor and field
getter types into the current store. Core compares both the getter type
and its body. It still checks the number, names, order and types of the
constructors, recursion, uniqueness and opacity. A hand-written tree
still compares structurally. Elaboration can construct the definitions
without packing a second copy of the inductive type.

This saved 47,651,793 instructions on the one-worker distinct driver
invocation above. The new count of 2,280,594,188 is 3.13% above #914.
The [process CPU samples](compile_time_samples.jsonl) use the same
flags and two-CPU affinity as the bindings runs, passing only the
baseline and candidate. The first sweep used 61 pairs for distinct
wrappers, 21 per other warm case and five cold pairs. The two-worker
confirmation used 101 pairs each on distinct wrappers and varied
lengths. The host was shared. Other verification ran on separate CPUs,
subject to the same host resource limit. Neither this measurement nor
the earlier ones sets a bound on a single call.

| Build | Workload | Pairs | #914 CPU ms | #994 CPU ms | CPU change | Paired | Over | Core |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| snapshots-1 | distinct | 61 | 684.29 | 709.82 | +3.73% | +2.42% | 24 | +22.21% |
| snapshots-1 | varied | 21 | 529.90 | 519.84 | -1.90% | -3.77% | 5 | -3.05% |
| snapshots-1 | coerce | 21 | 335.60 | 323.18 | -3.70% | -9.27% | 6 | -18.26% |
| snapshots-1 | fixed | 21 | 341.88 | 314.97 | -7.87% | -7.16% | 2 | -42.07% |
| snapshots-1 | ordinary | 21 | 272.84 | 268.48 | -1.60% | +1.33% | 7 | +2.16% |
| snapshots-1 | reader | 21 | 487.70 | 492.14 | +0.91% | +2.26% | 9 | -20.84% |
| snapshots-2 | distinct | 61 | 750.64 | 784.13 | +4.46% | +4.86% | 30 | +12.56% |
| snapshots-2 | varied | 21 | 579.58 | 574.96 | -0.80% | +2.90% | 8 | -5.33% |
| snapshots-2 | coerce | 21 | 466.06 | 419.42 | -10.01% | -4.97% | 6 | -9.72% |
| snapshots-2 | fixed | 21 | 499.77 | 402.94 | -19.38% | -23.65% | 3 | -58.66% |
| snapshots-2 | ordinary | 21 | 302.54 | 310.95 | +2.78% | +3.10% | 9 | +9.04% |
| snapshots-2 | reader | 21 | 445.96 | 433.60 | -2.77% | -0.81% | 5 | -16.80% |
| snapshots-1 | std | 5 | 15,637.78 | 15,100.56 | -3.44% | -5.96% | 1 | – |
| snapshots-confirm-2 | distinct | 101 | 682.01 | 723.01 | +6.01% | +5.30% | 53 | +12.23% |
| snapshots-confirm-2 | varied | 101 | 575.64 | 588.06 | +2.16% | +1.68% | 32 | +7.43% |

The two-worker confirmation of distinct wrappers missed the 5% gate
under both summaries. Its stage timers give the following medians.

| Elapsed stage | #914 ms | #994 ms | Change |
|---|---:|---:|---:|
| typecheck | 57.16 | 56.54 | -1.08% |
| std-load | 77.48 | 76.07 | -1.82% |
| chapter13-frontend | 140.93 | 136.12 | -3.41% |
| chapter13-check | 163.55 | 183.54 | +12.23% |
| erase | 43.19 | 50.14 | +16.09% |

### Repository instruction gate

I repeated the two failing Callgrind comparisons on `81871a7a`. The
subsequent snapshot patch affects Core and elaboration. Resolution and
type checking precede those stages. The release `xtask bench-one` runs
used the same twenty logical copies of 2,784 inputs, sorted module list
and measured functions as before. Each directory pointed to the same
unchanged source tree. Counts for the two controls come from the
[earlier comparison](#short-serial-tails-2026-12-30).

| Case | Merge base | #914 | #994 | Change vs #914 | Change vs base |
|---|---:|---:|---:|---:|---:|
| package | 7,765,950,991 | 9,917,401,980 | 10,299,858,811 | +3.86% | +32.63% |
| types | 39,717,058,998 | 46,244,404,783 | 47,389,657,240 | +2.48% | +19.32% |

The #914 build already exceeds the common base on both stages. No
waiver applies here. In the twenty-copy profile, derive expansion
including parsing generated tokens used 2,000,297,351 instructions,
19.42% of resolution. Even subtracting that entire cost in isolation
would leave 8,299,561,460 instructions, above the 8,154,248,541 budget.
Resolution of the generated declarations and checking their proof
bodies also matter. These measurements cover all derives and do not
assign the entire regression to byte derives.

### Removing the record step, 2026-12-31

Compare the release driver at `fe0d2e35` to #914 at `5a13be68`.
Both checkers dropped the record step. Foundation checks both builders
and images for an implicit record conversion. Scalar wrappers and
arrays of scalar wrappers in this comparison still use the structural
contract. The new direct record cases are absent on #914 and have
no pairwise timing here.

Run `compile_time.py BASE PILOT --cases coerce ordinary fixed varied distinct reader std --std-samples 5 --threads 2 --samples 21 --timings`
on CPUs 2 and 3 with the concurrent builds and checks restricted to
CPUs 0 and 1. The drivers alternate order. The item caches are fresh.
Only the last row includes rebuilding the standard library. The
[raw timings](compile_time_samples.jsonl) have run name
`records-fe0d2e35`. The change column uses the median of the paired
CPU ratios. The individual medians and count of pairs exceeding 5%
show the noise, particularly for the distinct lengths.

| Input | #914 median ms | #994 median ms | Paired change | Over 5% |
|---|---:|---:|---:|---:|
| 1,000 calls, one transparent pair | 407.5 | 389.1 | −9.81% | 7/21 |
| Ordinary constructors | 282.6 | 283.0 | +1.71% | 7/21 |
| Fixed array length | 507.1 | 363.9 | −24.62% | 2/21 |
| Varying array lengths | 519.7 | 538.6 | −0.60% | 9/21 |
| Distinct wrappers | 671.9 | 655.6 | −2.63% | 8/21 |
| Reader derive | 412.2 | 423.1 | −2.45% | 7/21 |
| Cold standard library | 19,894.1 | 19,469.7 | +1.43% | 2/5 |

All seven paired medians were within the target for this comparison.
The repository instruction counts against the merge base are a
separate gate, as described above.

### Transparent moves, 2026-12-31

Applying the two builders and their image proofs at every wrapper
call was too expensive. Under the same protocol as `records-fe0d2e35`,
the paired median CPU ratios for `wrappers-total` against #914 were
1.905 for one repeated pair, 2.406 for distinct wrappers, 5.840 for
a fixed array and 9.611 for distinct array lengths. That trial also
lost an indexed equation on a slice result. It was discarded.

For a move between a visible, single-field transparent wrapper and its
exact field type, an ordinary checked constructor or field access is
enough. There is no representation proof to replay on that path. The
new replay test checks the actual body of both functions. Loans still
need the image and restoration proofs. Sequences of wrappers were
left on the original path in this run.

With the same protocol restricted to the two affected scalar cases
and the constructor control, the [samples](compile_time_samples.jsonl)
for `wrappers-direct` gave the following results.

| Input | #914 median ms | #994 median ms | Paired change | Over 5% |
|---|---:|---:|---:|---:|
| 1,000 calls, one transparent pair | 387.1 | 293.3 | −23.44% | 0/21 |
| Distinct wrappers | 585.1 | 467.1 | −21.26% | 0/21 |
| Ordinary constructors | 282.0 | 290.9 | +1.65% | 8/21 |

## Against main and PR 914, 2026-12-31

This compares three release drivers: main at `29e9cc3810`, #994 at
`ff001a3ab4`, which has that main merged in, and #914. Every run used one
thread on one pinned processor. The compiler now does its work in a daemon,
which isn't a child of the command, so the script measures elapsed time and
ends the daemon with each command. Earlier sections measured processor time,
so the two can't be compared.

| Workload | Baseline | Before | After |
|---|---|---:|---:|
| Empty `main`, new daemon | main | 114.5 ms | 127.6 ms |
| 1,000 ordinary functions, new daemon | main | 184 ms | 197 ms |
| 8,000 ordinary functions, new daemon | main | 1,324 ms | 1,357 ms |
| 1,000 ordinary functions, later check in a live daemon | main | 6.5 ms | 6.7 ms |
| Cold std | main | 6.43 s | 7.14 s |
| `chapter13-check`, 1,000 arrays of length 7 | #914 | 34 ms | 55 ms |
| `chapter13-check`, arrays of lengths 1 through 1,000 | #914 | 81 ms | 136 ms |

Main has no `coerce`, so the array rows use #914. That build is on an older
main without the daemon, so its whole-command times include main's own
changes. Only the stage that checks proofs is listed for it.

A sampled profile of the varied lengths puts 23% of the whole command in
checking the arguments of the calls. Substitution (11% of the command), type
inference (12%) and the check of universe levels (6%) overlap with that, and
no single function stands out. The profile didn't go further down, so which
part of the goals grew since #914 isn't known.

`ff001a3ab4` still asked Foundation which fields of a padded record to keep.
Removing that step came after these measurements.
