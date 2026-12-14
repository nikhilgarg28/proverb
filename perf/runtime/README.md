# Runtime comparison

See [the matrix and sieve controls](KERNELS.md) for five extra matched variants and the assembly comparison.
See [release measurements on main](RELEASE.md) for the CPU and initialization comparisons.

Reproducible single-threaded integer benchmarks. See [the expanded suite and backend experiments](OPTIMIZATIONS.md),
[the Chapter 13 comparison](CHAPTER13.md) for the initial three workloads, [the integer operations
comparison](INTEGER-OPERATIONS.md) for PR #67 and [the original comparison](REPORT.md)
for PR #62.
All Proverb kernels are source programs passed through the normal frontend,
core checking, erasure and native code generation. No handwritten core or C
implementation is substituted for Proverb work.

The original workloads are Fibonacci, Ackermann with first argument 3, and the sum of
Collatz stopping times for starts 1 through N. Fibonacci and Ackermann are
listed by https://github.com/trizen/language-benchmarks. Collatz is included in
https://github.com/CanuteTheGreat/language-benchmarks. These are original
implementations of those mathematical problems, not copied website entries
or reproductions of the websites' published scores.

`idiomatic` means a straightforward implementation of the benchmark recurrence
(or stopping-time loop), written using each language's ordinary constructs.
The original optimized variants were selected by measurements:

| Workload | C | Rust | Proverb |
|---|---|---|---|
| Fibonacci | Fast doubling | Two steps per iteration | Two steps per iteration |
| Ackermann A(3,n) | Closed form with a shift | Closed form with a shift | Closed form with a shift |
| Collatz total stopping times | Memoization within each call | Memoization within each call | Memoization within each call |

All three optimized Collatz kernels stop at the first smaller start and
combine an odd step with the following even step. C and Rust allocate and
free a dynamic table. Proverb uses a local `[u32; 100001]` since this
revision has no usable `std::vec::Vec`. All table setup is timed.

These optimized variants solve the same problem but deliberately do less work. Compare languages within a row; an idiomatic/optimized speedup is
not solely a compiler optimization. No fixed answer tables are used.

The original input domains use u32 throughout, with Fibonacci 0..46, Ackermann
n=0..12, and Collatz N=0..100000. Only those domains are benchmarked. On this
Collatz domain all trajectory values fit u32 (validated independently using
Python integers). Outside these domains Proverb returns `u32::MAX`. An
extern entry cannot require the `Abort` permission needed by `assert`
on the Chapter 13 path. C and Rust abort outside the domains. No timed
input takes these paths.

## Six additional workloads

Each variant uses the same algorithm across C, Rust and Proverb. The
`optimized` column names an experiment. Any variant may win.

| ID | Timed input | Idiomatic | Optimized |
|---|---|---|---|
| sieve | Upper bound 32,768 | Count primes with Eratosthenes | Skip even candidates and multiples |
| matmul | Seed | 32 × 32 u32, i-j-k | i-k-j for contiguous updates |
| dot | Seed | 1,024 pairs | Two independent accumulators |
| quicksort | Seed | Lomuto partition, last pivot, 512 keys | Insertion sort up to 12 keys |
| binarysearch | Seed | 512 lower bounds in 1,024 keys | Descending powers of two |
| fnv1a | Length 65,536 | FNV-1a over repeating byte values 0 through 255 | Four bytes per iteration and a tail |

The seed starts at 123456789. Setup is part of each call, including local
arrays and deterministic input generation. A linear congruential generator
advances modulo 2^32 with multiplier 1664525 and increment 1013904223.
Matrix and dot inputs alternate draws of the high 16 bits. Quicksort also
uses the high 16 bits. Search uses the high 12 bits against multiples of
three. Matrix and sort fold every output in order with multiplier 31.
Results wrap modulo 2^32. Sieve and FNV-1a return u32::MAX above the
listed limits. The Python oracles in `run.py` check these cases as well.


The common C harness obtains input from argv, calls separately compiled
kernels without LTO, checks every result against expected values, and times
only the call loop. Inputs cycle over four neighboring values. Compilation,
process startup, validation and output are excluded. A uint64 checksum makes
all results observable. A separately compiled identity kernel measures the
harness/call overhead; this cost is reported and never subtracted.

`run.py` compiles C at GCC O3, Rust at rustc O3, Proverb dev at Cranelift none,
and Proverb release at LLVM O3. Both Proverb profiles use `--chapter13`.
The kernels use proved operations for guarded arithmetic and indexing,
and explicit wrapping methods for arithmetic without a local proof. The
Python oracle checks the bounds separately. C unsigned arithmetic and Rust
release arithmetic wrap. Rust O3 with overflow checks is an extra control.
Compiler versions and exact commands are recorded. Release uses baseline x86-64 by default.
Add `--target-cpu native` to use host targeting for all release compilers
(GCC/Clang, rustc and Proverb LLVM). The separate `--cpu` sets affinity. Cranelift dev selects host features. There is no LTO,
PGO or parallel execution within a kernel.

Measurements pin child processes to one allowed CPU, warm each configuration,
calibrate to at least 150 ms, then execute nine shuffled rounds. Raw samples,
checksums, build logs, source hashes, host data and compilation commands are
retained. Results report median time per kernel call and interquartile range.
Very small optimized kernels can be dominated by call/harness overhead.

Run from the repository root (requires Python 3, cc, rustc and LLVM 19):

```sh
cargo build --manifest-path compiler/Cargo.toml --release --locked -p proverb-driver
python3 perf/runtime/run.py --proverb compiler/target/release/proverb --compiler-revision "$(git rev-parse HEAD)"
```

Pass `--clang clang-19` to add a second C compiler. Ratios still use `CC`
(default `cc`) as their denominator.

The runner's generated `build/` directory is ignored. The checked-in `results.json` and
`REPORT.md` contain the original recorded run and correctness results. New runs
write unique raw files; they do not replace that historical comparison.

`candidates/` retains the legacy frontend alternatives screened by `tune.py`: simple iteration,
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
`u32 -> u32` kernels. Inputs or source changes start a new report series.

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
  not include building the compiler itself.
- Optional separate process profiles, including unavailable status/reasons.

The ratio labels distinguish a shared algorithm with differing overflow policies
from the best tested implementations, which may use different algorithms. C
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
host-supported ISA features; this suite currently builds baseline x86-64 Linux.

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
Compiler revisions vary within a series; changing LLVM as part of a compiler
upgrade is intentionally visible. A single observation produces one point,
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
compiler, Rust, LLVM 19 and optional perf/Valgrind there. PR code always runs
on a hosted runner; only trusted main-branch measurements use that setting.
No dedicated runner or repository settings are provisioned by this PR.

Validation without collecting a history point:

```sh
python3 -m unittest discover -s perf/runtime -p 'test_*.py'
python3 perf/runtime/run.py --proverb /path/to/proverb --validate-only
```

[Staged construction](SLOTS.md) compares release code for plain locals,
`Slot<T>`, `Partial<T>` and sparse array initialization. It includes a
separate comparison of warm compiler CPU time.
