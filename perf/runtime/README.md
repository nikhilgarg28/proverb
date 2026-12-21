# Runtime comparison

[Iterator workloads with LLVM hints alone and the full pipeline](iterators/README.md)

[Compiler cleanup and checker costs](streams/apps/COST.md)

[Historical byte scans and LLVM mask reductions](streams/SCANS.md)

[Ten handwritten kernels and replay on real inputs](streams/LANES.md)

[Planning before proof erasure, compile costs and runtime controls](PLANNING.md)

[Scoped Core facts and Rust pointer attributes](ORDERS.md)

[Checked guard folding and LLVM borrow attributes](GUARDS.md)

[Matched JSON parsers, single-pass loops and DEFLATE bounds](streams/JSON.md)

[Packed codegen costs and rewrite coverage in larger programs](PACKED.md)

[Proof transfer, map compile time and paired runtime measurements](TRANSFER.md)

Reproducible single-threaded integer benchmarks. See the
[DEFLATE algorithms and matched Rust controls](streams/CODECS.md),
[whole-buffer DEFLATE, zlib, JSON and resizing map study](streams/README.md),
[77-program comparison against Rust and GCC](LANGUAGES.md),
[full handwritten comparison and remaining gaps](COVERAGE.md),
[shared pipeline rewrites and per-case assembly comparisons](PIPELINE.md),
[rolling reuse and LLVM object comparisons](ROLLING.md),
[portable scalar rewrites across C, Cranelift and LLVM](PORTABLE.md),
[uneven lengths, multipass diffusion and AVX2](STENCILS.md),
[sliding windows, lane widths and assembly comparisons](WINDOWS.md),
[threshold reductions and unrolling experiments](THRESHOLDS.md),
[shared optimization stage, planning cost and next patterns](OPTIMIZATION.md),
[external arrays, fused loops and narrowed reductions](external/README.md),
[hand-written assembly comparison and LLVM vector lowering](hand/README.md),
[34-program comparison, search alternatives and frontend latency](STREAMING.md),
[expanded suite, holdouts and release build times](BROAD.md),
[assembly comparison](ASSEMBLY.md),
[idiomatic comparison and optimization decisions](OPPORTUNITIES.md),
[inlining and loop unrolling milestone](INLINING.md),
[range and enum experiments](RANGES.md),
[proof-directed code generation](PROOFS.md), [the CPU and LLVM
comparison](TARGETS.md), [the fixed-array and
proved arithmetic results](ARRAYS.md), [the comparison after
integer operations](INTEGER-OPERATIONS.md) for the earlier kernels and
[the original comparison](REPORT.md) for the compiler at PR #62.
All Proverb kernels are source programs passed through the normal frontend,
core checking, erasure and native code generation. No handwritten core or C
implementation is substituted for Proverb work.

The [broader suite](proofs/broad.py) runs the ten original idiomatic
programs plus 24 [matched source triples](broad/). It reuses the
same harness and adds independent checks and a split between tuning
examples and holdouts. Run it with LLVM 23 selected.

```sh
python3 perf/runtime/proofs/broad.py compiler/target/release/proverb --validate-only
python3 perf/runtime/proofs/broad.py compiler/target/release/proverb --target native > broad.csv
```

The optional `--experiments` flag includes adaptive loop, arithmetic and
search controls. Use `--streaming` to select only the 12 new nonrecursive
programs and `python3 perf/runtime/proofs/score.py broad.csv` to summarize
paired ratios across input distributions. These comparisons have their own
CSV so that expanding coverage
leaves the historical series and its workload definitions intact.

The original workloads are Fibonacci, Ackermann with first argument 3, and the sum of
Collatz stopping times for starts 1 through N. Fibonacci and Ackermann are
listed by https://github.com/trizen/language-benchmarks. Collatz is included in
https://github.com/CanuteTheGreat/language-benchmarks. These are original
implementations of those mathematical problems, not copied website entries
or reproductions of the websites' published scores.

`idiomatic` means a straightforward implementation of the benchmark recurrence
(or stopping-time loop), written using each language's ordinary constructs.
The original optimized variants came from screening. The refreshed Collatz comparison fixes the table layout across languages.

| Workload | C | Rust | Proverb |
|---|---|---|---|
| Fibonacci | Fast doubling | Two steps per iteration | Two steps per iteration |
| Ackermann A(3,n) | Closed form with a shift | Closed form with a shift | Closed form with a shift |
| Collatz total stopping times | Fixed-array memoization | Fixed-array memoization | Fixed-array memoization |

The additional Fibonacci `proved` variant uses the same paired loop in all
three languages. It bounds both incoming values by u32::MAX / 3, enough for
both additions since the larger result is a + 2b. The input limit guarantees
at most 23 iterations. At the start of the last iteration the two values are
at most F(44) and F(45), both within this bound. The Proverb checker can
use the local guard to prove both additions. The original optimized
Proverb variant requests overflow flags explicitly.

All three optimized Collatz implementations walk until the first smaller
start, then add its cached stopping time. They combine each odd step with the
following even step and use a zero-initialized local array of 100,001 u32s.
Setup is inside each call. Allow at least 400,004 bytes plus stack overhead.
Proverb checks overflow and proves the table indices in range. The
`legacy` row reproduces the previous comparison exactly. C and Rust
allocate a dynamic table and Proverb walks the fused trajectory without
memoization. Compare Proverb legacy to optimized to measure the algorithm
change. Use optimized across languages to compare the same work.

The optimized variants solve the same problem with different amounts of work.
Compare languages within a row. Changing the algorithm can account for a
large part of an idiomatic-to-optimized speedup. No fixed answer tables are used.

The original input domains use u32 throughout: Fibonacci 0..46, Ackermann
n=0..12, and Collatz N=0..100000. Only those domains are benchmarked. On this
Collatz domain all trajectory values fit u32 (validated independently using
Python integers). These kernels do not cover general allocation, floating point or application
throughput. An optimized variant tests a specific hypothesis. Either variant
can win.

## Matched workloads

These additional rows use the same algorithm in all languages. The first
six workloads adapt the benchmark sources and Python references from
[PR #226](https://github.com/nikhilgarg28/proverb/pull/226) at
[`b5b0fe7e3`](https://github.com/nikhilgarg28/proverb/commit/b5b0fe7e3dd8950d9e12dfce788bbab303848431).
They run on main without that branch’s compiler changes.

| Workload | Timed input | Idiomatic | Optimized | Additional control |
|---|---|---|---|---|
| sieve | 32,768 | Eratosthenes | Skip even candidates and multiples | `odd` stores one byte per odd number and separates counting. `usize` uses pointer-width indices in all three languages |
| matmul | seed | 32 × 32, i-j-k | i-k-j for contiguous updates | `pairs` updates two rows per pass |
| dot | seed | 1,024 products | Two accumulators | |
| quicksort | seed | 512 keys, last pivot | Insertion sort for up to 12 keys | |
| binarysearch | seed | 512 lower bounds in 1,024 keys | Descending powers of two | |
| fnv1a | 65,536 bytes | Repeating bytes 0 through 255 | Four bytes per iteration and a tail | |
| histogram | seed | Count all bytes in 4,096 words | Separate 256-bin tables for each byte position and combine | |

The seed is 123456789. Each call starts from its input and includes all setup.
Successive words use `seed * 1664525 + 1013904223` modulo 2^32. Dot and
matrix inputs alternate draws of the high 16 bits. Sorting uses the high
16 bits and lower bound uses the high 12 against multiples of three.
The histogram exercises `u8::truncate` and data-dependent writes. Matrix,
sort and histogram fold every output in order with multiplier 31, starting
at zero. Arithmetic on accumulated results wraps modulo 2^32. Indices
are checked or proved in range. The checked Rust build still wraps when
the source explicitly requests wrapping.

Seed workloads accept every u32. Sieve and FNV-1a return u32::MAX above
their listed limits in all three languages. The independent Python oracles
use trial division, arbitrary-precision sums, sorting, rank arithmetic,
a bytewise hash and counting bytes from the packed words.

The common C harness obtains input from argv, calls separately compiled
kernels without LTO, checks every result against expected values, and times
only the call loop. Inputs cycle over four neighboring values. Compilation,
process startup, validation and output are excluded. A uint64 checksum makes
all results observable. A separately compiled identity kernel measures the
harness/call overhead; this cost is reported and never subtracted.

`run.py` compiles C at GCC O3, Rust at rustc O3, Proverb dev at Cranelift none,
and Proverb release at LLVM O3. A Rust O3 build with overflow checks enabled
is an additional control. The original three Proverb workloads retain
explicit overflow handling in both profiles. Their valid inputs are
overflow-free. The new workloads include intentional modular arithmetic. Compiler versions and exact commands
are recorded. Release targets default to baseline x86-64. Add `--target-cpu native` to
compile all the release kernels for the build host, including both Rust
controls. The common harness stays portable and Cranelift always selects
host features. There is no LTO, PGO or parallel execution.

Exported Proverb kernels cannot request the root permission to abort.
The three original workloads reserve `4294967295` for out-of-domain inputs and arithmetic failure.
No valid result collides with it. The largest results are Fibonacci(46)
= 1,836,311,903, Ackermann(3, 12) = 32,765 and the total stopping time
through 100,000 = 10,753,840. The suite oracle checks the recorded
results independently. For these three workloads the runner checks
each Proverb export at its first invalid input and at the maximum u32
outside the timed loop. C and Rust retain their original abort behavior
except on the new Fibonacci `proved` row, where all three return and test
the same sentinel.
The earliest timings predate the explicit overflow checks in these
Proverb sources. Rebenchmark before drawing conclusions about their cost.

Measurements pin child processes to one allowed CPU, warm each configuration,
calibrate to at least 150 ms, then execute nine shuffled rounds. Raw samples,
checksums, build logs, source hashes, host data and compilation commands are
retained. Results report median time per kernel call and interquartile range.
Very small optimized kernels can be dominated by call/harness overhead.

Run from the repository root (requires Python 3, cc, rustc and [LLVM 23 or an explicit LLVM 19 library](../../compiler/crates/backend_llvm/README.md)):

```sh
source /workspace/proverb-env.sh  # only in the managed development workspace
python3 perf/runtime/run.py --proverb /path/to/proverb --compiler-revision <git-sha>
```

The runner's generated `build/` directory is ignored. The checked-in `results.json` and
`REPORT.md` contain the original recorded run and correctness results. New runs
write unique raw files; they do not replace that historical comparison.

`candidates/` retains the alternatives screened by `tune.py`: simple iteration,
paired iteration and fast doubling for Fibonacci; repeated versus decomposed
multiplication for Proverb Ackermann; trailing-zero skipping versus memoization
for Collatz. [`tuning.json`](tuning.json) records the original five-round screening samples.
The [integer operation screening](records/integer-operations-screening.json)
compares the updated Proverb candidates. Run
`python3 perf/runtime/tune.py /path/to/proverb` after the main runner to screen
again. The script overwrites `tuning.json`, so use a scratch checkout to preserve
the historical data. The final comparison is a separate nine-round run after selecting the
implementations, not a selection of the lowest individual samples.

## Historical observations

`suite.json` lists stable workload IDs, the four timed inputs (`input`, then
`input-1` through `input-3`), expected answers, and small correctness cases.
To add a workload, add its `idiomatic` and `optimized` sources in C, Rust and
Proverb under its ID, then add an independently checked answer set to the
manifest and its oracle test to `test_history.py`. The current harness accepts
`u32 -> u32` kernels. Inputs or source changes start a new report series. List any additional same-input
controls in `extra_variants`. They also run the optimized checks.

Record a run, like the compile-time log:

```sh
python3 perf/runtime/run.py --proverb compiler/target/release/proverb \
  --compiler-revision <compiler-git-sha> --record \
  --runner-id my-benchmark-machine --note "describe the change" --counters all
```

`--record` appends one schema-2 JSON line to `perf/runtime/log.jsonl`. It requires
an explicit stable runner ID (or `PROVERB_BENCH_RUNNER_ID`) and compiler revision.
Reuse that ID only for the same machine; it is an operator-supplied identity,
not a CPU-model hash. Give replacement machines different IDs. Hosted CI
machines get distinct per-job IDs because their physical identity is unknown.
The measured compiler executable hash is also recorded; the supplied revision
is provenance supplied by the caller, not inferred from the benchmark checkout.

Full raw samples and exact commands go to a unique `build/runs/<run-id>.json`;
`--output` can choose another destination. Existing output files are refused.
The historical `results.json` and `REPORT.md` from PR #63 are never overwritten.
Keep the raw artifact alongside a recorded observation: the compact log points
to it and includes its SHA-256. Local appends are locked, reject duplicate IDs
and incomplete trailing records, and preserve all earlier bytes. Git merges
and distributed writers still require coordination. Commit intentional local
measurements to the log through a PR; do not rewrite old observations.

Each record contains:

- Repository and compiler revisions, dirty-tree status, compiler binary hash,
  workload/source/harness hashes, toolchain versions, compilation target and
  CPU settings, optimization/overflow settings, and correctness results.
- Raw-run artifact identity; median and IQR of nanoseconds per call; a C-relative
  ratio for each matching workload and variant. Ratios are calculated per
  shuffled round, then summarized: C is 1 and smaller is better. Round pairing
  reduces time drift but is not simultaneous execution. No overhead is subtracted.
- Compile and link wall times, object/executable sizes, and the Proverb driver's
  stage timings (including erasure and code generation). Each kernel is built
  once into a fresh object. OS caches are not flushed; these are neither a cold
  cache measurement nor an incremental-build benchmark. Compilation timing does
  not include building the compiler itself. The harness checks a small
  standalone program first so a missing host standard library is built
  outside the first kernel's time limit. The command log records this
  separately as `prepare-std`.
- Optional separate process profiles, including unavailable status/reasons.

The ratio labels distinguish matched algorithms, the original workloads
with different overflow policies, tuned Fibonacci implementations and the
historical Collatz comparison. Each ratio uses C for the same variant. C
compiler changes can change the denominator. A C ratio reduces some machine
variation; it is not a machine-independent language score.

## Machine metadata

`machine.runner_id` identifies the machine; `configuration_fingerprint` identifies
its exposed configuration. Records include distribution and kernel, CPU
vendor/model/architecture and ISA features, sockets/physical cores/logical CPUs,
selected-CPU cache sizes and sharing, memory, virtualization/container detection,
allowed CPUs, pinned CPU and the strictest visible cgroup-v2 CPU quota.
Topology and RAM describe what the guest exposes, not necessarily the physical
host. Hidden host quotas and cgroup-v1 quotas cannot currently be discovered.
An unlimited visible v2 quota has `effective_cores: null` with `cpu_max: "max …"`;
an unavailable quota has no visible limits. Affinity is recorded separately.

Clock metadata distinguishes advertised base/min/max frequencies, configured
frequency bounds, governor and boost status from observed MHz at collection
start. Unavailable data is `null`; observed MHz is a snapshot, not an average of
the timed interval. Observed frequency, runner identity and job-specific cgroup directory names
are excluded from the configuration fingerprint. Kernel, affinity, quotas and other recorded
configuration changes alter it. Compilation target features are separate from
host-supported ISA features; the runner supports portable and native x86-64 Linux.

## Counters

`--counters perf` attempts hardware cycles and retired instructions using
`perf stat`; `--counters cachegrind` records simulated instruction counts;
`--counters all` attempts both. Neither is a mandatory dependency. Missing tools,
permissions, unsupported events and profiling failures are recorded, never
converted into zero counts. Tool versions and perf event-running percentages
are retained. Multiplexed hardware counts can be scaled by perf.

Profiles run **after all wall-time measurements**, in separate pinned processes.
They cover the **whole process**, including startup, four validation calls, the
harness loop and output. `--counter-calls` defaults to four additional kernel
calls and must be a positive multiple of four. This fixed workload allows
instruction-count comparisons independent of wall-time calibration. It also
means tiny kernels are dominated by startup/harness work, especially when
linking different runtime libraries. Counts are not presented as kernel-only
counts or divided into a misleading per-call value. There is no regression gate.
Cycles and instructions are not portable units of elapsed work across CPUs;
Cachegrind is repeatable only with comparable binaries, toolchain and environment.

## Reports and automation

```sh
python3 perf/runtime/report.py --runner-id my-benchmark-machine \
  --metric ratio --output perf/runtime/build/ratios.html
python3 perf/runtime/report.py --machine <configuration-fingerprint> \
  --program fibonacci --metric time --output perf/runtime/build/fibonacci.html
```

Reports are standalone HTML with charts and tables. Metrics are `time`, `ratio`
and `compile`. Series separate machine identity/configuration, workload and
source hashes, harness, target/build settings and C/Rust toolchain versions.
Compiler revisions vary within a series. The release CPU selection and
Proverb LLVM version separate series. A single observation produces one point,
not an invented trend. Report files can be generated from any saved log.

`.github/workflows/runtime.yml` validates all configurations on pull requests.
After a successful main-branch run (or manual dispatch on main), it measures
nine rounds and publishes the compact log, full raw records and HTML reports
on the **`runtime-results` branch**. That branch is the durable automated log;
main's log contains reviewed local observations. CI artifacts provide a second,
90-day copy. Publication never pushes to main and uses a normal, non-force push;
a racing update fails rather than overwrites history. Workflow concurrency
serializes writers; GitHub may replace pending runs during bursts of pushes.
The workflow needs repository Actions tokens with contents-write permission.
If branch policy blocks publication, the uploaded artifact remains available.

The default hosted runner provides exploratory data, not a performance gate.
To use a dedicated machine, set repository variables `RUNTIME_BENCH_RUNNER` to
a JSON runner label/list, for example `["self-hosted","linux","x64","proverb-bench"]`,
and `RUNTIME_BENCH_RUNNER_ID` to its stable name. Provision Python 3.10+, a C
compiler, Rust with rustup and optional perf/Valgrind there. CI selects LLVM 23 from Rust. PR code always runs
on a hosted runner; only trusted main-branch measurements use that setting.
No dedicated runner or repository settings are provisioned by this PR.

Validation without collecting a history point:

```sh
python3 -m unittest discover -s perf/runtime -p 'test_*.py'
python3 perf/runtime/run.py --proverb /path/to/proverb --validate-only
```
