# By-value coercion pilot, 2026-12-29

**Hold the wider migration for owner review.** A thousand coercions with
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

The next experiment should retain exact length keys and omit only numeric
values proven irrelevant to grouping on **both** sides. Keep the full
literal path for nested shapes and recheck every proposal with the
original facts, caller access and types. Measure repeated scalar costs
separately. Any reuse should apply only to the proposed route. Rerun the
release matrix before considering another public operation.
