# Compile-time log

`log.jsonl` holds one line per recorded run of `cargo xtask bench`, oldest
first. A run times the core checker on generated programs of known size and
is recorded with `cargo xtask bench --record --note "<what changed>"`.

A line has the date, the commit it was measured at (`+changes` if the tree
had uncommitted changes), a note, the machine, and `results`: one entry per
program and configuration.

| field | meaning |
|---|---|
| `stage` | `core-check`, `parse`, `resolve`, `types`, `elab` or `fill`. Entries from before there were stages have none and are `core-check` |
| `stage` (`erase`, `backend-c`) | erasure of checked/prepared functions, or C generation from prepared IR; `check_ms` is the named stage's time. JSON serialization and the external C compiler are excluded |
| `stage` (`backend-prepare`) | runtime IR verification, foreign publication validation and trusted binding checks; measured independently of C text generation |
| `prepare_ms`, `output_bytes` | for the runtime stages: core checking plus immutable declaration preparation, reported separately; generated C bytes, or zero for the unencoded erased IR |
| `program` | which generated program; `fns`, `units` and `scoped` say how it was generated. For `parse` it is `source`: every litmus program, one after another, repeated to four megabytes |
| `lines`, `lines_per_s`, `mb_per_s`, `elements` | for `parse`: lines of source, the rates, and the nodes and tokens of the tree |
| `files`, `errors` | for `resolve`, `types` and `elab`, whose program is `package`: every litmus program in a module of its own, the whole in 200 directories. `errors` counts what is reported, since some litmus programs use names nothing declares and some are meant to be rejected. What comes before the stage measured is done first and not measured |
| `stmts` | statements in function bodies, not counting blocks and `skip` |
| `bytes` | size of the serialized program |
| `checker` | `interned` is the checker the compiler uses; `reference`, in older lines, is a checker that mirrored the Lean model line for line and is no longer built |
| `threads` | threads the checker was allowed; 0 means all the machine has |
| `parse_ms` | time to read the serialized program into memory |
| `check_ms` | best time of up to five runs of the checker alone |
| `stmts_per_s` | `stmts` divided by `check_ms` |
| `rss_kb` | peak memory of the measuring process, which holds the parsed program and nothing else |
| `instructions` | instructions executed by one check, counted by valgrind; only for a compiler's checker on one thread, and `null` where valgrind is not installed |

The programs are described at the top of `compiler/xtask/src/bench.rs`.
`small`, `medium` and `large` have short functions and differ in how many;
`long` has few functions of about 1,500 statements each; `wide` is `long`
with no local ever going out of scope. The last two exist to show any cost
that grows faster than the length of a function.

Times from different machines are not comparable. Compare lines with the
same `machine`, and when a change is measured, record the run before it and
the run after it on the same machine. On a shared machine a time moves by a
fifth from one run to the next; a count of instructions does not move, which
is why the gate below uses counts.

## The gate

`cargo xtask bench-gate --base <ref>` checks out the last commit of `<ref>`
that the branch contains beside the working tree, builds both, and counts
the instructions the core checker executes on `small` and `long`, the
parser on `source`, and name resolution, type checking on a package of 20
copies. Elaboration uses 1,000 valid functions.
The gate counts filling on one rotation of the seven function templates.
The timing log uses all 1,000. The `fill` stage starts with the unfilled
program, checks it with proof search and writes validated solutions.
It excludes source elaboration. The `core-check` inputs already contain
explicit proofs. Bases predating `fill` have no comparison for that row.
The `std/line` row makes the standard library from its source, as the first
run of a new compiler does, and divides the count by std's lines of code
(without blank lines and comments). Adding to std does not move it, but a
slower compiler or proofs that cost far more than the rest of std do.
Counting it takes minutes, so it runs beside the other rows.
The gate fails if any comparable stage costs over 5% more here
(`--limit` changes the figure). Both sides are built and counted on the
machine that runs the gate, so the comparison does not depend on which
machine or compiler that is. If the base cannot be measured on these
programs, because it predates the bench or reads another serialized form,
the gate says so and passes.

## What the log does not show

Reading the serialized program takes longer than checking it: the second
column of times against the third. The serialized form is what the model
and the compiler exchange in tests, and what a certifying build would hand
to the Lean checker; a normal build will pass the core between stages in
memory. About two fifths of the instructions the checker executes are
spent turning the names of a function body from text into numbers, which
is also work a stage that hands over a body in memory will not repeat.

## Backend pipelines, including C compilation

`cargo xtask bench-backends --record --note "<what changed>"` records
`backends.jsonl`. `--functions`, `--units`, `--threads` and `--runs` control
the workload (defaults: 100 functions, seven units, all workers, three runs).
It uses the core workloads above, with public scalar entry wrappers for every
generated function so the external C compiler must process their bodies.
Each sample compiles a fresh PIC object and links a shared library with all
symbols resolved. There is no incremental cache; OS caches are not flushed.

Each backend/profile sample records these nonoverlapping wall-clock stages:

| Field | Work |
|---|---|
| `check_prepare_ms` | Core checking and immutable erasure declarations |
| `erase_ms` | Function erasure |
| `backend_prepare_ms` | Runtime IR verification, publication and runtime bindings |
| `codegen_ms` | C text emission, or native layout, ABI preparation, lowering and parallel machine-code generation |
| `object_ms` | Cranelift relocation/object assembly, or LLVM machine-code generation and object emission; zero for C |
| `llvm_verify_ms`, `llvm_optimize_ms` | LLVM loading/setup/verification and the O0/O3 optimization pipeline; zero for other backends |
| `c_compile_ms` | External C compilation, including process startup; zero for native codegen |
| `write_ms` | Writing generated C or native object bytes |
| `link_ms` | System linker driver, including process startup |
| `total_ms` | Entire sample, including unclassified driver overhead |

The log includes compiler versions, host target, machine, thread count,
profile, every run (not just the best), and source/object/artifact sizes.
Core input generation is outside each sample; this is a backend measurement,
not a source parsing benchmark. C compilation uses `-O0`/`-O2`; Cranelift uses
`none`/`speed`; LLVM uses `default<O0>`/`default<O3>` and corresponding machine optimization. These names do not imply equal optimization quality or runtime
performance. Overflow checks remain present in every configuration.

The generated corpus uses the test-only `mint`/`redeem` bindings. Their tiny
C implementation is compiled **once**, shared across all samples, and recorded
as `fixture_bindings_compile_ms`. It is excluded from sample totals. Production
native memory primitives do not require this fixture C compilation. Set `CC`
to the C compiler/linker-driver executable to measure another toolchain.

`generic-query-source.json` records PR59's paired frozen-corpus and implementation
index measurements. Compare entries within one named corpus. The current corpus
contains additional generic fixtures; its time is not directly comparable to the
older main corpus. `perf/log.jsonl` also retains the standard baseline and head
benchmark records, including core instruction counts.

`logical-source.json` measures the new logical-source path before and after
reusing its admitted prefix and separating unrelated opaque bundles. It keeps
the exact synthetic sources, hashes, timing and whole-process peak RSS. This
is a comparison within PR59: main does not implement these logical bodies.
Elaboration is measured separately from parsing, name/type checking and core
admission; it is not a whole-build benchmark.

`logical-witnesses.json` retains the closed logical-trait workload before and
after conservative opaque-component splitting, plus the preceding published
binary. That binary reports unsupported-source errors on the witness workloads;
its shorter time does not mean it checks the same feature. The benchmark's
`accepted` flag means the measurement completed; inspect `errors` separately.

`generic-certificates.json` measures abstract runtime certificates and generic
forwarding. It preserves the preceding binary's unsupported verdicts, current
scalar/closed-trait comparison workloads, and a long-callee workload before and
after signature-only substitution. All raw repeats are retained; same-host wall
time remains noisy. These are elaboration measurements, not whole builds.

`logical-families.json` retains the preceding published binary and dependent
logical-trait workload, equivalent closed-trait/generic-forwarding workloads,
and compact-witness term measurements. Wall time is noisy; the file also records
callgrind counts for a single closed-trait elaboration. The preceding binary's
unsupported verdict on the new dependent workload is not equivalent work.

`logical-evidence.json` records declared trait evidence in runtime certificates.
The new 80-function workload is rejected by the preceding binary; its time is
not equivalent checking work. Existing closed-witness/forwarding samples are
paired on the same host, with exact sources, binary hashes and all repeats.
Callgrind measures existing forwarding and the standard small-core workload.

`typed-comparisons.json` pairs the preceding recursive-contract compiler with
primitive comparison certificates and filtered proof search on identical existing
inputs. New integer max/comparison sources are measured separately because the
base rejects them. `comparison-proof-search.json` retains expensive failed proof
searches, intermediate optimization samples and the final rewrite-aware filter.
Its `accepted` flag means the measurement ran; `errors: 1` records rejection.

`generic-implementation-witnesses.json` measures the generic witness increment
against the preceding comparison compiler on identical inputs. New wrapper law
and default sources are reported separately. `generic-witness-sharing.json`
retains the initial exponential diamond, the intermediate shared-let version,
and final context-keyed inference measurements. Inputs, binary hashes and raw
samples are retained; none of these is a complete compiler performance gate.

`private-implementation-certificates.json` compares separate private body-proof
arguments against the generic-witness checkpoint on identical source inputs.
It records optimized binary hashes, paired wall samples and instruction counts.
The generic runtime contract/default sources have head-only costs because the
baseline rejects them. Standard small-core samples are in `log.jsonl`.

`short-associated-types.json` pairs the private-certificate checkpoint with
concrete short associated lookup and closed-cycle diagnostics. Identical
accepted inputs measure ordinary functions, qualified associated outputs and
conditional outputs at the type stage, with three paired wall samples and
measured-region callgrind counts. Sources and optimized binary hashes are kept.
`associated-component-preflight.json` retains the initial source-order-sensitive
preflight and the shared-fragment implementation on chains of 8–128 traits.
These are type-stage measurements, not full builds or preservation evidence.

## LLVM backend measurement

The paired PR59/LLVM entries record a 100-function, seven-unit workload, three
samples per backend/profile. On that host, median full pipeline times at the
LLVM head were C O0 262.39 ms, C O2 503.80 ms, Cranelift dev 39.95 ms,
Cranelift speed 41.50 ms, LLVM O0 135.41 ms and LLVM O3 1,259.66 ms. LLVM O3's
median optimization stage alone was 1,176.42 ms, including verification after
each pass. LLVM object generation and linking are separate columns. C's
external compilation dominates its total; no C compilation is hidden in LLVM.
These are compile-time observations, not generated-program speed comparisons.

The small-stage core instruction counts were 13,473,930 at the PR59 base and
13,475,211 at the LLVM head (+0.01%). The shared preparation time was 0.164 /
0.169 ms on one worker. Full `bench --record` runs on both revisions encountered
the existing 120 parser-corpus syntax errors and therefore did not write a
record. The recorded `--only small` pairs exclude that failing parser workload;
the separate full backend pipeline records cover all three backends.

## Generated-program runtime

[`runtime/`](runtime/README.md) contains an extensible source benchmark suite,
its append-only `log.jsonl`, machine metadata, optional hardware/simulated
instruction profiles, C-relative comparisons and HTML history reports.
`--record` adds a reviewed local observation; CI stores automated history and
raw samples in the repository's separate `runtime-results` branch. Runtime
measurements are separate from the compiler execution measurements above.

## Proof statements after runtime code

`generic-proof-sequences.json` measures the P1 straight-line bridge against main
7c4df1b, with frozen optimized binaries, exact source and all paired samples.
The base rejects the late-proof inputs; its short rejection times are not
comparable checking work. At the measured head, sparse sequences of 8/32/64
calls and dense sequences with one proof per call expose the cost of repeated
context/proof construction. Dense scaling remains a P9 optimization task.

`generic-proof-sequence-package.json` retains an identical 20-copy standard
package before P1, before its final optimization, and after it. Profiling found
an unnecessary whole-program target lookup for each ordinary runtime function.
Moving that lookup after typed-proof selection reduces measured elaboration
instructions from 449,375,290 at base and 475,677,370 before optimization to
313,219,832 (-30.30% from base). Error counts stay 7,860 on this mixed accepted/
rejected corpus. These measurements cover elaboration, not whole compilation.
The standard 200-copy and small-core records in `log.jsonl` retain the earlier
P1 checkpoint (xtask SHA 954fe8d6), before that lookup optimization; the paired
20-copy artifact records the final binary separately. Core instructions at that
checkpoint change from 13,492,122 to 13,492,552 (+0.0032%). Shared-host wall times
are noisy and retained without being presented as a speed guarantee.

## Lexical proof scopes and checked source joins

`generic-proof-scopes.json` retains paired P1 and P2 binaries, exact inputs,
all wall samples, source-to-core CLI stage reports and measured-region
instruction counts. `p2_initial` exposes an avoidable oldest-first proof search;
`p2_eager_std_scan` is a second intermediate checkpoint. The `p2_final` samples
include newest-visible-fact search, one streaming classification per user
function, lazy std classification, indexed declaration lookup and validated
root-only scope omission. The frozen binaries are hashed; `bench-run` executes
them directly, whereas `bench` rebuilds the current checkout.

On the unchanged 20-copy package, final elaboration executes 392,719,784
instructions versus P1's 313,204,108 (+25.39%; 7,861 diagnostics versus 7,860 at P1), down
from 657,209,818 before optimization. The 32-call sparse/dense sources execute
43,474,936 / 282,420,362 instructions versus 36,070,162 / 263,014,490 at P1
(+20.53% / +7.38%). The initial P2 dense implementation took 2,554,349,005
instructions because it tried old facts before the immediately relevant call
guarantee. Small-core checking changes from 13,492,415 to 13,726,340 (+1.73%).

These are compiler costs, not runtime costs or a complete-build speed claim.
Source visibility checking retains a second admission before backend admission
when a nontrivial legacy scope overlay is present; its named stage is included
in CLI reports. New nested-scope proof cases reject at P1, so its shorter
rejection time is not equivalent work. Wall samples are noisy and all retained;
dense proof-context scaling and broader source joins/loops remain follow-ups.

`generic-proof-continuations.json` pairs the published lexical-scope compiler
with continuing source proof statements. Sparse/dense existing sequences have
unchanged instruction cost within 0.03%. The generic join and shared maximum
are new accepted workloads; the preceding compiler rejects them. Their absolute
cost, all wall samples, CLI stage reports, exact sources and frozen binary hashes
are retained rather than comparing rejected input as equivalent work.


`generic-proof-forks.json` compares later/nested branch support with the
published continuation compiler (3bf8f5f), using frozen binaries on one machine.
The final checkpoint limits generated-equation normalization to Boolean guard
premises and retains original facts. Existing sparse/dense sequences remain
within 0.03%; generic-join/shared-maximum instruction costs rise 3.34%/21.01%.
The initial and unsuccessful intermediate search checkpoints remain visible.
New nested-fork and surviving-guard sources reject at baseline; their final
absolute costs are reported without an equivalent-work comparison. Stage/wall
samples, exact sources and hashes are retained. These are elaboration costs,
not generated runtime or complete-build measurements.


`generic-proof-loop-core.json` pairs frozen 89ec457 binaries with checked
loop-core admission. All six existing source elaboration inputs remain within
0.05% in instruction count; small-core checking changes by +0.0028% in the
paired `log.jsonl` records. The new source-loop bridge is not enabled, so these
measure regression cost on existing programs, not the cost of compiling typed
source loops. Binary hashes, sources and all stage/wall samples are retained.


`generic-kept-proofs.json` pairs frozen loop-core (6160188) and explicit
kept-assignment compilers. All six existing elaboration inputs change by less
than 0.1% in instructions; the new generic kept fixture rejects at baseline and
is reported without an equivalent-work ratio. Exact sources, hashes, stage
reports and all wall samples are retained. Paired small-core log records change
by -0.0026%. These are compiler measurements, not generated runtime timings.


`generic-kept-joins.json` pairs frozen 58cdfa6 and named-proof join compilers.
It retains the initial implementation and the final version that searches named
proofs only once. The shared-maximum instruction increase falls from 10.43% to
0.73%; all existing inputs range from -0.26% to +1.35%. The new opaque kept-join
program rejects at baseline and is not an equivalent-work comparison. The
small-core records change by -0.0121%. Sources, binary hashes and all wall/stage
samples are retained; neither whole-build nor runtime speed is claimed.


`generic-proof-loop-trace.json` compares frozen 22ee6d0 with optional loop
tracing on eight identical existing source programs. Elaboration counts remain
within 0.1%, and paired small-core counts change +0.0143%. Tracing is not yet
used by source-loop proof replay, so these are regression measurements, not
measurements of that future path. Exact sources, hashes and all samples remain.

`generic-proof-integer-rebase.json` compares the unchanged proof workloads on
frozen fc24d9c and its rebase f5e99d0 onto c20969b. It includes upstream integer
changes: elaboration instructions decrease 0.63%–4.45% across eight inputs;
small-core counts increase 0.93%. This is integration regression evidence,
not a new proof feature's cost or a generated-runtime benchmark.

`generic-proof-loop-source.json` compares frozen 4ffc085 with the Rust loop
source/exit helper increment. Eight existing source workloads range from -0.15%
to +0.002% elaboration instructions; small-core counts increase 0.078%. The
helpers are not yet invoked by source traversal, so these measure existing-path
regressions, not source-loop compilation or helper throughput.


`generic-proof-historical.json` pairs frozen baa0e03 with historical named-proof
capture recovery. Eight existing accepted workloads change +0.016% to +0.156%
in elaboration instructions; small-core checking changes +0.103%. The new
historical fixture rejects at baseline and is not an equivalent-work comparison.

`generic-proof-source-loops.json` pairs frozen 1549b17 with automatic typed
source-loop traversal. Nine existing inputs range from -0.035% to +0.121% in
elaboration instructions; small-core counts change -0.095%. The new loop input
executes 436,380,941 elaboration instructions, covering a real backedge, direct
breaks, generic early returns and nested/zero-iteration while loops. Its baseline
rejects, so the rejected path is not equivalent checking work. Binary hashes,
exact sources and all wall/stage samples are retained. Measurements precede the
subsequent main array/text/character integration; no runtime-speed claim is made.


`generic-proof-source-loops-rebase.json` measures ten identical accepted proof
workloads before and after integrating main 98f26b2 (arrays, text and characters).
Elaboration instructions range from -0.061% to +0.048%; the typed loop workload
changes -0.037%. Small-core checking changes +0.292%. Frozen binary hashes, exact
sources and all samples remain. These measurements include upstream costs and
are separate from generated runtime performance.


`generic-proof-while-conditions.json` compares frozen b172df6 and checked
while-condition exports. Nine existing non-loop inputs range from -0.127% to
+0.142% elaboration instructions; the prior loop input changes +0.366% and
small-core checking changes -0.007%. The new seven-loop fixture executes
45,705,291,526 elaboration instructions and takes approximately seven seconds
in the optimized compiler. Its baseline rejects, so that is not equivalent
checking work. This stress case exposes repeated context processing and kernel
hashing that require optimization. Exact sources, hashes and all samples remain;
these numbers do not measure generated runtime speed.


`generic-proof-contexts.json` compares eleven identical accepted proof workloads
against frozen f858832 on the same machine. The before samples are retained
from the preceding while-condition artifact with exact sources and binary
hashes verified. Direct fully validated context checking, the existing compiler
hash and zero-shift comparison reduce elaboration instructions by 37.6%–61.7%.
The seven-loop case decreases 55.7%, from 45.7 to 20.2 billion instructions;
its three-sample median falls from 7,452 to 3,051 ms. Small-core checking changes
+0.074%. Final certificates remain closed-kernel checked. These are compiler
measurements, not generated runtime timings.


`generic-proof-exports.json` compares the final mixed-block implementation with
frozen 1f569f2. Eleven identical accepted workloads change -0.215% to +0.099%
in elaboration instructions; the seven-loop workload changes +0.001%.
Small-core instructions change -0.095%. The new mixed-export fixture costs
226,072,320 instructions (41.9 ms median); baseline source checking rejects, so
its shorter rejection time is not equivalent work. Whole-source exit codes are
retained because the elaboration benchmark's `accepted` flag alone does not
account for omitted functions with errors. The earlier implementation checkpoint
is in `generic-proof-exports-initial.json`; retaining the existing evaluator for
pure logical blocks removes its 5.6% overhead on the join workload. These measure
compiler work, not generated runtime performance.


`generic-proof-compounds.json` compares twelve identical accepted workloads with
frozen bf6c9f8. Elaboration instructions change -0.070% to +0.361%; the seven-loop
stress workload changes -0.005%. The before samples are retained from the prior
artifact on the same machine, with exact source and binary hashes verified.
`generic-proof-compounds-initial.json` retains the checkpoint before normalizing
inferred models. The added source regression accepts on both revisions; new
captures with different expression shapes are covered by fixed Lean/Rust helper
tests. These measurements concern compiler work, not generated runtime speed.


`generic-proof-conditional.json` measures conditional proof values against frozen
d8d6c9f. Twelve identical accepted workloads change -0.124% to +0.475% elaboration
instructions, including -0.006% on the seven-loop case. The new conditional/loop
fixture costs 465,230,079 instructions and 106.8 ms median; the baseline rejects
it, so its shorter failure is not equivalent work. All repeats, exact sources,
whole-source verdicts and frozen binary hashes are retained. This measures
compiler work, not generated runtime performance.


`generic-proof-compound-conditions.json` compares six representative accepted
workloads with frozen ae5ee84: -0.153% to +0.042% elaboration instructions and
+0.0035% small-core instructions. The long seven-loop case was not repeated;
kernel context processing is unchanged. The new compound-condition fixture costs
770,460,553 instructions and 125.8 ms median, while the baseline rejects it.
Raw samples, whole-source verdicts, exact sources and binary hashes are retained;
rejection is not equivalent work and no generated-runtime timing is claimed.

`generic-proof-overwrite.json` compares frozen d071ea5 with generic replacement
and exact-type dictionary slot reuse. Five existing accepted elaboration inputs
change -0.004% to +0.008% instructions; the unchanged mixed package changes
-0.027% with identical diagnostics, and small-core checking changes +0.008%.
Identical existing enum core changes -0.143% erasure instructions. New generic
replacement and scalar self-assignment reject at baseline; the artifact records
the changed verdicts and absolute head costs, not an equivalent-work speedup.
Erasure excludes core admission. Exact core inputs are retained under
`generic-overwrite-core/` as gzip files, with uncompressed SHA-256 hashes in the
artifact. All raw samples, input/core content and binary hashes remain; concurrent validation and shared-host variation limit wall-time
interpretation. Long-loop stress was not repeated and runtime speed is not measured.

`generic-proof-prop-gap.json` checks the proposition-constructor metadata guard
against frozen eb22f42. Two existing accepted model inputs change less than
+0.002% elaboration instructions, the unchanged mixed package changes -0.010%,
and small-core checking changes -0.002%. The new diagnostic source changes from
a panic to explicit unsupported status; it is not accepted proof construction.
Sources, frozen hashes, verdicts and samples remain, with no wall-time or runtime
speed claim.


`generic-proof-let-divergence.json` pairs frozen 3ced80a with initializer control
propagation. Existing accepted sources change less than +0.005% type-checking
and +0.009% elaboration instructions; the unchanged mixed package changes
+0.0023% / +0.0320% with identical diagnostics. Small-core instructions change
+0.0017%. The new source changes from rejection to acceptance, so its baseline
cost is not equivalent work. Exact sources, hashes, verdicts and raw samples
remain; no precise wall-time or runtime-speed claim is made. Long-loop stress
was not repeated.

`generic-proof-explicit-model.json` pairs frozen 12fabf2 with explicit model
captures. Existing accepted workloads change -0.0315% to +0.0089% elaboration
instructions. The mixed package changes +0.436% with identical diagnostics,
and small-core checking changes -0.0024%. The new fixture accepts at head and
rejects at baseline. Exact sources, hashes, verdicts and samples are retained.
Long-loop stress and generated-runtime speed were not measured.

`generic-proof-propositions.json` compares 75eecaf, eager checked proposition
bundles and source-selected introductions. The synthetic 32-arm case with one
constructor use falls from 600.66 to 36.22 million elaboration instructions.
The real fixture accepts only after the feature and costs 53.88 million
elaboration instructions. Existing accepted sources change less than +0.262%.
The mixed package uses +1.79% with 40 fewer elaboration diagnostics, and
small-core checking changes +0.0139%. Sources, hashes, verdicts and all samples
are retained. These are compiler costs.

`generic-proof-recursive-propositions.json` pairs frozen 7d8d736 with
positive self-recursive proposition admission. Five unchanged accepted inputs
change from -0.014% to +0.031% in elaboration instructions. The unchanged
mixed package changes +0.079% with the same diagnostics and small-core
checking changes -0.0175%. The new recursive input uses 66.64 million
elaboration instructions at head and rejects at the baseline. The artifact
retains sources, hashes, verdicts and all samples. These are compiler costs.

`lifetime-foundations.json` compares the compiler on main at 4309e06 with the
source lifetime type and referenced std function selection. The unchanged
192-function package changes +0.125% in resolution, +0.047% in type checking
and +1.213% in elaboration instructions. The new lifetime proof uses 9.38
million elaboration instructions. The baseline rejects that fixture.
Small-core checking changes +0.015%. The artifact retains sources, binary
hashes, verdicts and samples.

## Proof binding

[proof-binding.json](proof-binding.json) compares ee7166c and 325c800.
It includes the inputs, samples in nanoseconds, medians in milliseconds
and separate allocation counts. Each input is a single `main.prvb`.
The two elaborators share the same Core checker. On the first pair for
each input the filled programs serialize identically. Every sample also
passes the checker with search disabled.

For the fill measurements, start from the same unfilled Core program
and a fresh store on each run. Time `check_and_fill` with one worker.
Search is the time inside the `FactSearch` callbacks during that call.
The last column gives allocation requests during fill, including
reallocations, measured separately. The 20 paired wall times per case
alternate which build goes first.

| Input | Search ms, base → head | Fill ms, base → head | Allocations, base → head |
| --- | ---: | ---: | ---: |
| Four variables, three inequalities | 10.15 → 8.24 | 13.94 → 12.08 | 54,167 → 25,636 |
| Twelve variables, eleven inequalities | 38.75 → 20.85 | 43.67 → 25.86 | 335,208 → 85,895 |
| Twenty variables, nineteen inequalities | 99.47 → 51.46 | 108.25 → 59.80 | 842,764 → 156,541 |
| Twelve variables, automatic postcondition | 44.21 → 25.54 | 47.68 → 28.87 | 355,390 → 105,717 |
| Equality chain | 9.69 → 7.48 | 12.54 → 10.31 | 66,219 → 34,683 |
| Forward reasoning, 24 implications | 1.19 → 1.12 | 4.23 → 4.08 | 13,043 → 12,445 |
| Exact fact, 48 requests | 0.030 → 0.027 | 3.29 → 3.35 | 5,372 → 5,372 |

The fresh measurements time elaboration and fill from typed input,
using thread CPU time for 12 pairs. This includes proofs completed
during elaboration, such as `by compute`. The separate recheck and the
empty input are controls. Small changes on this shared machine are
inconclusive. The inputs exercise particular proof patterns and give no
estimate of the mix in a typical package.

The variant measurements switch row batching and expression batching
independently while keeping in-place binding and read-only occurrence
checks. The in-place version alone captures most of the improvement.
Batching avoids repeated walks of a growing proof. The timings do not
resolve a separate speedup for each batch operation.

The two `bench --record --only small` runs measure an already generated
Core program. One-worker checking took 278.49 and 279.01 ms. The parallel
measurements were 163.99 and 259.22 ms, so the same file was checked again
with both binaries in alternating order. Across five pairs, the medians
were 182.32 and 188.57 ms with overlapping ranges. The checker is unchanged.

## Compact arithmetic certificates

[compact-certificates.json](compact-certificates.json) compares 0ec2212
(proof binding, #286) with 4c14c5d. Both use the same Core checker.
The file contains sources, samples, medians, store growth, sizes and hashes.
The builds take turns going first. Proof timings use one worker pinned
to one logical CPU on a shared Linux machine. Small differences are
inconclusive.

The first series starts from identical unfilled Core and measures 20 pairs
of wall times. Search counts time spent in the proof search callbacks
inside `check_and_fill`. Fill includes search. Recheck is a separate check
with search disabled. All columns run from base to head. Core bytes count
the serialized program after removing the shared prelude.

| Input | Search ms | Fill ms | Recheck ms | Core bytes |
| --- | ---: | ---: | ---: | ---: |
| 4 variables | 5.33 → 2.67 | 8.22 → 5.33 | 6.53 → 4.54 | 50,315 → 22,833 |
| 12 variables | 21.21 → 8.46 | 26.09 → 12.18 | 17.67 → 8.31 | 159,573 → 71,296 |
| 20 variables | 42.64 → 15.57 | 48.43 → 19.88 | 31.64 → 12.69 | 268,973 → 124,333 |
| 12 variables, automatic postcondition | 20.99 → 9.51 | 24.19 → 12.47 | 16.19 → 7.60 | 159,038 → 70,761 |
| 12 variables, two links needed | 7.93 → 4.04 | 11.02 → 7.18 | 7.41 → 5.33 | 48,348 → 29,275 |
| Equality and inequality | 4.61 → 2.82 | 7.16 → 5.37 | 5.79 → 4.47 | 35,756 → 16,638 |
| 24 repeated inequalities | 0.63 → 0.60 | 3.89 → 3.99 | 3.15 → 3.08 | identical |
| 48 exact facts | 0.03 → 0.03 | 3.61 → 3.49 | 3.28 → 3.22 | identical |
| Empty program | 0.00 → 0.00 | 2.46 → 2.48 | 2.37 → 2.39 | identical |

For the 20-variable chain, the solver still makes the same eliminations.
The certificate goes from 39 uses of `Lin.restate` to zero. It sums the
weighted premises in a balanced tree, then applies `Lin.farkas`. The
store grows by 15,177 entries during fill, down from 43,600. The checked
64-bit little-endian standard library file also shrinks, from 2,942,688
to 2,806,000 bytes.

The second series measures thread CPU time across 10 pairs per input.
Start with fresh typed input and time elaboration plus fill, including
proofs completed during elaboration. Each total is the median of paired
sums. Both series exclude parsing, resolution, type checking, admission
of the prelude and serialization. Times from the two series are separate.

| Input | Elaboration + fill ms | Recheck ms | Core bytes |
| --- | ---: | ---: | ---: |
| 12 variables | 32.93 → 18.25 | 15.25 → 7.15 | 159,573 → 71,296 |
| 20 variables | 48.84 → 25.96 | 24.36 → 10.22 | 268,973 → 124,333 |
| Automatic postcondition | 31.01 → 20.23 | 12.58 → 6.82 | 159,038 → 70,761 |
| Sum of eight naturals | 48.57 → 37.05 | 9.46 → 5.53 | 156,471 → 68,132 |
| Contradiction using a multiplier | 36.72 → 33.87 | 5.34 → 4.28 | 25,218 → 13,398 |
| Two-sided bound | 39.32 → 45.72 | 6.39 → 6.87 | identical |
| Numeral combination | 37.02 → 41.58 | 6.03 → 5.01 | 33,897 → 17,523 |
| Signed addition | 47.99 → 45.45 | 9.49 → 6.42 | 81,585 → 46,038 |
| Natural subtraction split | 57.69 → 45.99 | 12.66 → 8.23 | 216,214 → 120,738 |
| Integer rounding | 40.37 → 42.70 | 6.33 → 6.60 | identical |
| Empty program | 11.18 → 13.00 | 2.58 → 2.54 | identical |

The three examples using `Lin.tighten` retain byte-identical Core.
A weighted sum alone cannot justify rounding. The two-sided bound
was slower in the median. So was the smaller proof in the numeral combination.
Each build won five pairs in both cases. These timings show no consistent
improvement for small bounds.

A separate package puts two copies of eight inputs under distinct function
names. Across six alternating pairs, the median time from source text
through Core checking with `proverb_testkit::litmus::report` went from
329.32 to 254.34 ms (1.29×). This includes parsing, resolution and type checking
with a warm standard library. It excludes startup and code generation.
The new build was faster in five pairs. The sixth took 437 ms against
339 ms for the base. This package deliberately concentrates arithmetic
proofs, so its result does not predict the speedup of an arbitrary build.

The `bench --record --only small` control checks pre-generated Core.
The two runs recorded 266.34 → 1,309.11 ms with one worker and
141.35 → 680.72 ms with all workers. The second run overlapped several
builds. Repeating `bench-one` on the same file in five alternating pairs
gave medians of 241.23 → 266.02 ms and 161.45 → 167.24 ms respectively.
Pinning the single worker to the same CPU for ten more pairs gave
255.89 → 245.91 ms. This control exercises no certificate generation.

## Proof graphs

[Samples, inputs and Core hashes](proof-graphs.json) compare #288
(`a64d88d`) with `3564b35`. Both binaries use the release compiler without
instrumentation. Each starts from its own elaboration of the same source.
The table shows median wall times in ms across four batches of five runs
per build. Build order alternated by batch. The benchmark used one worker
pinned to a single logical CPU. Other checks ran concurrently on separate
CPUs of the same host.

Each run uses a fresh store over the sealed input and a clone of the
unfilled program. Fill times `check_and_fill` with `FactSearch`. Recheck
times `check_program_over` on its result with search disabled. These
measurements exclude reading the input, elaboration, store setup, prelude
admission and serialization. Growth counts new store nodes during fill.

| Input | Fill before | Fill after | Recheck before | Recheck after | Growth before | Growth after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mixed package | 49.95 | 21.85 | 19.92 | 7.07 | 23,352 | 5,586 |
| 19 strict comparisons | 15.01 | 4.93 | 9.44 | 3.03 | 15,177 | 794 |
| Automatic postcondition | 10.95 | 6.14 | 6.82 | 3.03 | 9,340 | 717 |
| Sum of two bounds | 5.64 | 4.83 | 4.69 | 4.41 | 4,665 | 4,665 |
| Equality premise | 5.01 | 5.92 | 4.20 | 4.86 | 4,209 | 4,209 |
| Order | 3.29 | 3.56 | 2.78 | 2.90 | 336 | 336 |
| Empty | 2.42 | 2.40 | 2.35 | 2.35 | 1 | 1 |

The package repeats eight proof patterns twice. Shorter transitivity
proofs account for the reduction in store growth. The sum needs a
weighted certificate and has identical serialized Core in both builds.
The other controls are noisy. On a different logical CPU, six batches of
ten runs gave 5.27 → 5.18 ms for equality, 3.39 → 3.28 ms for order and
2.40 → 2.58 ms for empty. Sum measured 5.39 → 5.06 ms and the package
49.99 → 21.04 ms.

For the same package from source through Core checking,
`proverb_testkit::litmus::report` measured 346.76 → 290.52 ms with
a warm standard library. This includes parsing, resolution and type
checking and excludes code generation. The new compiler was faster in
five of eight alternating pairs. Shared-host variation was substantial.
The proof mix is deliberate and the result does not predict a typical build.

The two `bench --record --only small` entries for pre-generated Core give
237.41 → 174.01 ms with one worker and 129.33 → 117.89 ms with all workers.
Ten alternating one-worker `bench-one` pairs pinned to the same CPU gave
282.14 → 196.65 ms with other checks on separate CPUs. The samples include
an earlier series that shared its CPU with an integration test and ran
much slower in both builds. This control measures checking without search.

## Scoped proof search

[Inputs, CPU and wall samples, Core hashes and errors](scoped-proof-search.json)
compare the first production version of #289 (`04d477f`) with `d775212`.
This measures the additional effect of the search changes. The proof graphs
table above has a different baseline and ran under different host load.

The two release binaries alternate which runs first in each pair on one
logical CPU. Each gets two warmups and 24 measured runs per source. A fresh
store and unfilled program are set up for each run as above. A wrapper
times the search callbacks inside fill. These callbacks include checking
candidates. The independent recheck runs on the filled result, outside
both timers. Each cell shows the two medians in milliseconds, before and
after. The last column repeats the experiment with process CPU time to
check the effect of scheduling on this shared host.

| Input | Search wall | Fill wall | Fill CPU |
| --- | ---: | ---: | ---: |
| Mixed package | 20.23 → 17.51 | 30.50 → 24.43 | 25.75 → 19.42 |
| 11 comparisons, automatic | 3.50 → 1.94 | 8.17 → 4.91 | 6.30 → 4.67 |
| Same with 48 unrelated Boolean premises | 6.51 → 3.75 | 11.97 → 7.23 | 10.77 → 7.15 |
| 19 comparisons, automatic | 5.90 → 3.39 | 9.63 → 6.09 | 9.74 → 6.49 |
| 19 comparisons, explicit `linear` | 2.86 → 2.73 | 5.83 → 5.71 | 4.90 → 4.74 |
| 20 unused implications | 6.44 → 3.41 | 9.86 → 7.42 | 8.46 → 6.43 |
| Failed automatic postcondition | 2.51 → 1.23 | 5.18 → 3.78 | 5.12 → 3.87 |
| Failed forward search | 6.66 → 3.63 | 9.51 → 6.41 | 8.91 → 5.92 |
| Repeated exact fact | 0.026 → 0.026 | 3.12 → 3.41 | 3.48 → 3.34 |
| Empty | 0 → 0 | 2.52 → 2.53 | 2.53 → 2.53 |

An automatic comparison with 11 premises expanded the facts 15 times
in the original trace. The procedures now borrow the same split facts
within a derivation. They start over when a branch or implication changes
the context. Order search compares the left operands of inequalities by
conversion when the right operands are identical. Fact lookup copies
only the selected witness. The 19-comparison automatic case added 852 store nodes,
down from 1,112. Explicit `linear` already avoided most of this work.

Each arithmetic premise now supplies its atoms once per build. Elimination
scores columns without allocating a row list per column and moves rows
into the selected partition. Search retains an arithmetic failure for the
original request. A failed subgoal or transformed goal cannot supply that
reason.

All 25 successes produced byte-identical serialized Core, and all five
timed failures produced identical errors. The independent recheck of the
package measured 8.11 → 7.73 ms wall and 7.32 → 7.74 ms CPU. The changes
target search. A zero callback count means no search during fill. For
example, a logical definition can already contain its proof on input.

The same source through Core checking with a warm standard library took
213.56 → 206.75 ms. Each of 12 alternating pairs ran the two binaries in
fresh processes with separate standard-library caches. The new build won
six pairs. This does not establish a general compile-time gain.

The `bench-run --record --only small` control checks pre-generated Core,
so it exercises no search. The two records show 165.83 → 190.73 ms for
one worker and 120.40 → 184.87 ms for all workers. The latter run shared
the host with the test suite. Twelve alternating pairs on one logical CPU
gave 255.38 → 243.94 ms for the checker. Another 12 pairs with all workers
gave 141.97 → 132.50 ms. There is no change to Core in this comparison.

### Alternatives tried

- Running arithmetic before fact search would change the order in
  `logic.hole`, including length and rewrite handling. The fast lookup
  instead uses the same exact-ID preference as `Kernel::first_same` at
  the fact step.
- An experimental shortcut for chains with one incoming and outgoing
  edge per atom saved about 4% on the mixed package in an exploratory
  run. It needed a separate bound on row growth and coefficient sizes
  tied to the elimination strategy. The implementation keeps one numeric
  decision and the existing limits for all encodings.
- A separate store builder for transitivity paths saved roughly 2% on
  the explicit 19-comparison case and 3% on the package in an isolated
  experiment. It duplicated the tree builder for these short proofs.
  Weighted certificates keep their existing store builder.
- A one-entry cache of failed kernel comparisons changed package fill
  from 18.48 to 18.54 ms. The kernel keeps no such state.
- In a separate incremental check of the mixed package, `FillingSession`
  reused all 17 bodies on an unchanged revision and 16 after a one-body
  edit. All 24 revisions matched fresh checking. A second cross-edit cache
  would duplicate the existing invalidation work.

The exploratory runs use separate builds and smaller samples. Only the
production comparison above uses the linked release series.

## Development session comparison

Build the release driver with the Jitter feature on Linux x86-64. From the repository root, run both commands with that binary.

```sh
python3 perf/session.py /path/to/proverb > resident.jsonl
python3 perf/session.py /path/to/proverb --fresh > fresh.jsonl
```

Add `--unchanged` to measure a repeated filtered request without rewriting
the source file. The first request warms the session. Combine with
`--fresh` to measure the same input across process restarts.

To compare two compilers, keep both sessions open and give them the
same sequence of edits. Each has a separate package and KV directory.
Use separate prepared sysroots if the compilers package different
standard libraries.

```sh
PROVERB_SYSROOT=/path/to/new-std python3 perf/session.py /path/to/new/proverb \
  --baseline /path/to/old/proverb --baseline-sysroot /path/to/old-std \
  --jobs 1 --samples 50 > paired.jsonl
```

The harness waits for each request to finish before timing the other
compiler and alternates which goes first. Group the JSON rows by
`mode` and `sample`, using `version` to identify the candidate and
baseline. The paired difference is the median of candidate minus
baseline for each warm pair. Negative values mean a faster candidate.
Both processes occupy memory during a resident comparison.

### Session latency and storage

To isolate the persistence choice, use the same M19 or later binary for
both sessions. The harness gives each process its own private cache.
For a process restart comparison replace `--ranges` with `--fresh`.

```sh
bin=compiler/target/release/proverb
PROVERB_KV_BACKEND=gravel python3 perf/session.py "$bin" --baseline "$bin" \
  --baseline-backend lmdb --edit-method --ranges --functions 10000 \
  --jobs 2 --samples 12 > stores.jsonl
python3 perf/latency.py < stores.jsonl
```

Use one workload per summary. Sample zero warms each store. The summary
groups later rows by size, mode, process lifetime, version and backend.
For older compilers use the original `session.py` client timings alone.

* `result_ms` reaches the first finished event at the client. The driver
  clock starts after reading a request line. `driver_result_ms` ends just
  after emitting the report. It excludes process and library startup.
* The session event's `wall_ns` contains ordered cumulative offsets.
  `phases_ms` partitions that clock into disjoint intervals through
  `summary`, including cleanup and reporting. The sum plus `outside_ms`
  equals client `complete_ms` on each sample. The residual includes
  startup on the first request of a process, transport, event serialization
  and scheduling. `process_exit_ms` measures EOF to process exit separately
  on each last request, including the WAL drain. Individual phase medians
  need not add up to the median total.
* `aot-link` includes lookup, linking and publication. The existing
  `test-link` stage narrows this down. `jitter-catalog` and `jitter-image`
  split preparation. `children` includes guest work and
  on-demand compilation. `jitter-image-reuse` replaces both
  preparation phases when the last image is used again. The `runner-lookup` stage
  reports whether a host toolchain probe was needed. Jitter sessions
  without a linked runner receipt must skip that probe. An idle runner retires during publication of a
  changed program or at session exit.
* `session-startup` in the first stage report times the combined library
  load, prefix preparation, compiler identity and session setup before
  reading input. This overlaps the client's `outside_ms` on fresh starts.
* `cache` identifies the active backend. Gravel records attempted reads,
  hits, puts, read batches, publication batches, failures and aggregate call times. These
  times include queueing, can overlap across threads and are already
  inside the phase measurements. Keep them separate from elapsed totals.

The generated package has 10,000 functions including a leaf, caller and
one test. Each save changes a fixed-width literal in the leaf. The test
returns that exact value through its error report. The harness checks it
on every request to detect stale code, and fails if Jitter falls back to
AOT. AOT runs first. Each mode has a separate temporary package and KV
directory. Both use the default development profile, two jobs and a name
filter. Use `--functions`, `--jobs` and `--samples` to change the workload.

To test replay across several kinds of edits, run the same sequence
with and without differential checking. The second run deliberately
performs extra work. Compare the reports and reuse counts across runs.

```sh
python3 perf/session.py /path/to/proverb --edit-mixed --functions 18 --samples 70 > mixed.jsonl
python3 perf/session.py /path/to/proverb --edit-mixed --functions 18 --samples 70 --verify-incremental > checked.jsonl
```

Each leaf has a distinct pair of fixed-width values. A save toggles
the selected leaf, except every third save toggles its uncalled neighbor.
Every fourth save redirects the caller before the toggle. Every seventh
moves all source positions by one byte and every thirteenth reverses the
declaration order. These changes can coincide. The harness derives the
expected result by leaf identity independently of declaration order.
At least four functions are needed. The verification flag also works
with the other workloads. In a resident mixed run with verification,
the harness also requires exactly one rebuilt typed export per target
on literal-only edits in the candidate. Other stages can reset at
different times as the two runs fill their term stores.

Sample zero warms the cache. The summary on stderr excludes that sample.
Each JSON line includes milliseconds from the end of writing the source
to receiving the test result and to revision completion, the reported
compiler stages, and on Linux the driver's peak resident memory so far
(excluding children). These times include process creation for fresh
runs. They do not measure the instant of guest entry. The resident run
keeps one compiler and sends a new request for each edit. Both modes
leave the driver's compiler installation and sysroot cache in place.

To separate qualification from demand, run a set of selected calls
behind a branch the edited leaf never takes.

```sh
python3 perf/session.py /path/to/proverb --functions 132 --untaken 128 --samples 3
```

The function count includes the leaf, caller, test and skipped helper.
Compare `jitter-qualification` with `jitter-plan` and `jitter-object`.
The first counts all selected bodies. The latter two count only functions
requested for execution. After the cold sample, only the changed leaf
should need a fresh qualification and native plan in this workload.

To stress implicit operand types during cold selection, give each
skipped function a callback address and an i16 literal. Reserve two
more functions for the callback and its helper. The harness checks that
at least the skipped functions and their three helpers stay unresolved.

```sh
python3 perf/session.py /path/to/proverb --functions 1030 --untaken 1024 --callbacks --samples 10 --fresh
```

To measure a warm session where most exports miss, use
`--edit-many --functions 1000`. This changes the literal in the leaf
and 997 uncalled functions. The caller and test stay unchanged. Compare
the `typed-export` counters and timing with a single leaf edit. This
exercises the cost of checking for reuse before dispatching new work.

For logical admission, keep the executable test fixed and edit one
predicate per request.

```sh
python3 perf/session.py /path/to/proverb --edit-predicates --functions 201 --samples 16
```

This generates 200 predicates and one test returning 73. After warmup
the bounds toggle between 10 and 11 at positions 0, 199, 199, 0 in
each group of four edits. Group rows by `predicate_index` and mode.
Sum `chapter13-check` and `generic-growth` separately across the two
targets. Check `admitted-definition` for the length of the retained
prefix and `finite-instantiation` for the instances followed again.

To measure reuse of the generic growth check, change a literal passed
to a generic function while keeping its type and call target fixed.

```sh
python3 perf/session.py /path/to/proverb --edit-generic-body --functions 128 --samples 15
```

Sum `generic-growth` across both targets. No warm request should follow
an instance again (`finite-instantiation`), and the test must return the
new literal.

To exercise a long session with deferred calls, run beyond the store's
64-layer fallback threshold.

```sh
python3 perf/session.py /path/to/proverb --edit-caller --functions 3 --samples 75
```

Here the edited function passes the changing literal through an identity
function. The test must return the new value. Watch for a warm revision
where `elaborated-decl` loses all hits even though the callee and test
remain unchanged.

To change a runtime signature and its only caller, run

```sh
python3 perf/session.py /path/to/proverb --edit-signature --functions 18 --samples 5 --verify-incremental
```

The leaf parameter alternates between u32 and bool. The report must
return the current revision's value. Compare both `verified-ir-body`
rows. Production publishes the linked program directly. The test target
also updates the caller and exports a bridge. Check that both
`verified-type-table` rows hit when a patch preserves discovery. Compare `linked-instance` with `erased-instance` to count
bodies relocated and lowered respectively. These counters exclude
copying previously linked instructions and rebuilding the slot maps.

To change an immutable scalar without editing its reader, run

```sh
python3 perf/session.py /path/to/proverb --edit-static --functions 12 --samples 10
```

Every report must return the new initializer. In a live process inspect
`erased-instance` for reader reuse across data edits. Add `--fresh` to
measure the first production and test builds in separate sessions. The
second target can reuse frozen library roots even with client storage.
Both images must still link the current initializer.

To execute unchanged callers above a changing leaf, run

```sh
python3 perf/session.py /path/to/proverb --call-chain --functions 32 --samples 10
```

The function count includes the leaf and the test. The runtime also
demands harness functions. For warm Jitter requests compare `resolved`
and `digest_only` in `jitter-unit`. Only the edited leaf should need
localization if the image keeps the verified caller recipes and objects.

### Fixed leaf-edit gate

Run `python3 perf/scale.py /path/to/proverb` with the matching sysroot.
For each of 100, 1,000 and 10,000 functions this starts separate AOT and
Jitter sessions with two workers. Each summary reports cold time, warm
median and nearest-rank p95 over ten edits, and peak driver RSS in KiB.
The script fails if any edit checks or lowers other than one client body
in each of the production and test targets. The two counts measure work,
while report time also includes the remaining full-program passes.


The fixed-width gate also checks that each warm edit reuses both root
projections, package interfaces and source bridge indices. The filtered
test must keep its scheduling index. One file is reparsed at declaration
granularity and the second target reads that same raw revision.
With `--modules`, `external-projections` must show one reused external
file and zero recomputed files per target on each live edit. Each load
still checks filesystem paths and contents. A clean external file can
reuse its selected syntax and visibility checks when its logical path,
physical path, configuration, exact text and raw tree layout match.
The loader always registers the current parent declaration and checks
for duplicates. External files with active submodules or spec blocks
continue through ordinary discovery.

To exercise byte position changes run
`python3 perf/session.py /path/to/proverb --edit-width --functions 10000 --samples 10 --jobs 2`.
This alternately grows and shrinks an integer in the first function.
Every following source position moves. This workload applies the fixed-width
work gates and checks the number of relocated exports. Add `--ranges` to
send the replacement from the previous revision in memory. The default
reads the new file from disk. Both runs include the runtime result check.
The gates count body work and reuse. They do not bound file copies, span
updates, source hashing or linking time.

The linked runner key uses groups of 128 selected declarations per file.
`selected-source-groups` reports retained and rehashed groups for the
test target. A stable layout permits comparing each covered range with
the previous source. A direct range edit certifies the unchanged bytes outside
the replacement. Groups containing a displaced token are always
rehashed. The digest includes every group in order for both one-shot
and live builds. The leaf gates require one rehashed group.

To change the syntax and bindings of a function before a long suffix run
`python3 perf/session.py /path/to/proverb --edit-body --functions 10000 --samples 10 --jobs 2`.
The first function alternates between a direct call and a local binding
followed by a branch calling a different function. This changes both
the number of nodes and the proof obligations. The same relocation
and work gates as `--edit-width` apply in both directions. Each request
must produce the expected runtime value. Use `--ranges` to replace the
body in memory. Use `--verify-incremental` for a separate comparison
against fresh results, which bypasses some reuse and disables the gate.

To exercise a receiver method in a mixed file use
`python3 perf/session.py /path/to/proverb --edit-method --functions 10000 --samples 10 --jobs 2`.
The changed method precedes another method in its impl, an enum and free
functions. The test calls through the second method. The gate accounts
separately for header exports, bodies and top-level selection groups.
Every warm edit must revisit one body per target in typing, elaboration and
Core. Use at least six functions. By default the compiler reads the file from disk. Use `--ranges` to send the changed method body in memory.

## Incremental regression suite

Run from the repository root on Linux x86-64. The Rust integration tests also build the command used
by the Python checks.

```sh
(cd compiler && cargo test --release --locked -p proverb-driver --features jitter --test build_commands -- chapter13_live_ chapter13_kv_ chapter13_jitter_ warm_source_ --test-threads=2)
python3 perf/incremental.py compiler/target/release/proverb
```

The `incremental` CI job enables the optional KV and Jitter paths.
The Rust tests cover cross-process replay, proof dependencies, unselected
bodies, rejected inputs, recovery, source ranges, method lookup, native
reuse and execution. The Python suite exercises the same release binary
through AOT and Jitter. Every request checks its guest result. A separate
verification pass compares with fresh compilation across edits that move
positions, change calls, reverse declarations and edit methods.

Check library method sharing directly from `compiler/` with
`cargo test --release --locked -p proverb-types --test types -- extending_one_primitive`.
A new implementation on one primitive must leave an unrelated receiver's
table shared. A sibling client still sees the original overloads.

Work budgets run on warm requests. They check the production and test
targets separately. A repeated unchanged request must reuse its work.
Changing a leaf, caller, generic edge, predicate, signature, static or many
bodies has a distinct budget. The native budget permits the first use of
a newly reached callee. Returning to the previous callee must reuse it.
Callbacks in untaken branches must stay lazy. The position checks bound
translated rows, reject a bulk copy and require one replacement region
for repeated edits to one function. Sizes 127 and 2,048 exercise selection
boundaries and multiple pages. File-backed and revision-relative updates
are both covered. For direct range edits the suite also requires
the replacement to fit in 512 bytes and at most three pieces for these
fixtures. A whole-string materialization fails the check. The separate
fresh comparison intentionally materializes source. Use `--ranges` with
`--baseline` to compare two live drivers on identical in-memory edits.

Use `session.py` directly with the failing workload and inspect its JSON
records. Compare measurements on an idle machine with alternating baseline
and candidate requests. CI gates deterministic work counts. The log tracks
wall time separately, including costs outside instrumented stages.

Paired runs use separate project directories with equal byte lengths.
The archive stores absolute paths, so even a one-byte difference can move
a lookup across a page boundary and change the number of reads.

For fresh-process free function and method edits at 100 and 1,024
functions, Gravel must skip disconnected private functions before
resolution. Both the production and test target report `checked-components`
with top-level item counts and total bytes read for the index. At most
seven source items may be restored per target. Check that both projections
report one frontend worker in `pass_threads`. The driver uses the current
lane for passes on up to eight restored items. It applies that decision
to each phase's own worker budget, since the test frontend shares its
budget with production checking. Larger closures and unprojected builds
keep their normal budgets. The suite also limits the
number of typed declarations visited, elaborations, Core jobs, erased
instances and store requests. Each omitted function in these fixtures
corresponds to one erased instance. The count of reused plus recomputed
instances must decrease by at least the omitted count relative to sample
zero for the same mode and target. This keeps changes in the shipped
library from masking a regression or breaking the budget.
The projected test target may lower at most 16 instances, including test
roots and their imports. Production and tests have identical runtime type
tables even in the method case. The erasure suite changes a field or
variant payload at fixed declaration counts and checks that sibling reuse
stops and the linked program matches independent erasure.
Changing the call in the edited body must reach the newly selected helper.

The Core tests guard library admission independently of timings.
`forks_share_inductive_tables_until_admission` requires sharing the
admitted blocks, types and constructor index. Extending a child must
keep the parent's view free of the new type, constructor and recursor.
`library_extensions_share_the_checked_directory_but_not_the_namespace`
requires pointer sharing of the checked name directory and definition
list, and distinct certificate identities after a type or reservation
change. `client_types_precede_checked_definitions_and_recheck_generated_names`
compares against a clean check for a forward reference, a collision with
both a constructor and recursor, and successful recovery in a sibling
store.

The fresh range cases move public helpers and unrelated functions to a
second file. They pass the original checked revision ID to a new process
on each edit. Both targets must avoid materializing complete physical
sources. The `snapshot-source` totals include the page directory and all
pages loaded through reporting. The 4,096-function cases and the
10,000-function method edit require less than three quarters of the
archive and at most 96 KiB per target.
At most eight distinct name lookups are allowed per target. Unchanged
declarations follow saved edges without querying the name table.
The `--siblings 128` variant adds 128 unrelated modules that each define
another function named `caller`. Only two modules may be loaded and at
most four path records decoded across the 130 files per target. Each
skipped module accounts for one non-executable declaration in the
omitted count. Its function must still save a full erasure.

```sh
python3 perf/session.py /path/to/proverb --fresh --ranges --modules --edit-method --functions 4096 --samples 5
```

Omit `--fresh` to measure a live session with a separate helper file.
The 1,024-function live guard checks one replacement region and one
body checked and erased per target, no flattened root and no restart.
A smaller two-file workload also compares results with a clean compile.
This exercises live reuse while still checking the helper file on disk.

The same method workload runs through `--verify-incremental` at both
sizes. This forces a complete source tree and retains the separate budget
for the typed page path. The suite requires Gravel to restore the production
target's unchanged typed bodies
from revision pages and leave the base untouched. Allow one read per
128-job page and 24 other reads including the changed declaration's
historical lookup, signatures and native artifacts. The unchanged literal
functions must share a payload per page. The old method's private payload
must remain unopened. Fresh differential runs cover shared payloads and
a chain of distinct function references.
Missing pages batch historical reads. A stale row on a present page
uses a point lookup without prefetching its neighbors. The sibling test target and
warm body edits must perform no page traversal.
A warm unchanged request must avoid these batches. Jitter must reuse its
image without object or plan lookups on unchanged requests and must
replace the revision-specific runner when the method or leaf changes.
Every edit must find the stable callers linked, requesting at most
the edited object and a newly selected helper. The restart budget counts production reads and
the test target's validated sibling hits separately. Run the standalone tests of
Jitter and its store as well.

```sh
(cd jitter && cargo test --release --locked -p jitter)
(cd jitter && cargo test --release --locked -p jitter-store --features gravel)
```


### Release executable identity

The driver hashes the complete executable, including non-loadable sections.
Cargo strips the release driver to reduce those bytes. The Linux incremental
job checks for an ELF static symbol table. Dynamic symbols needed by the
loader stay in the binary. This setting also applies to the driver's release
tests. It can make release panic backtraces harder to read. Dev and debugging
profiles keep their existing symbols. To keep symbols for a release investigation
from `compiler/`, run

```sh
cargo --config 'profile.release.package.proverb-driver.strip="none"' build --release --locked -p proverb-driver --features jitter
```

That produces a different cache identity. Use separate populated caches
when comparing these executables.

The release driver also uses one code generation unit. This reduces the
bytes hashed on every fresh launch at the cost of parallelism when building
the compiler itself. It does not change code generation for Proverb programs.
To compare with rustc's usual non-incremental release setting, run

```sh
cargo --config 'profile.release.package.proverb-driver.codegen-units=16' build --release --locked -p proverb-driver --features jitter
```

On Linux a prepared session hashes the running executable on the same
scoped pool as the frontend and Core readers, with at most four workers.
Other commands use up to four workers and fall back to a serial reader
on a single CPU. The driver unit test compares
both pool sizes with the serial digest and changes bytes at fixed size.

### Fresh process CPU control

On Unix, `session.py --fresh` records `process_cpu_ms` using the change in
child CPU time from process launch through exit. It includes waited
descendants and shutdown. Use `getrusage(RUSAGE_CHILDREN)` to preserve
sub-tick precision where available. `process_system_ms` is the portion
spent in the kernel. The tail report includes page faults and voluntary
and involuntary context switches for the same process tree. A high
switch count alone cannot explain a stall. Compare paired CPU and
wall times. Client latency still ends at the first result. These fields
are absent from live requests because two sessions can overlap.

A Jitter worker reaps the processes that it forks. Child accounting
can miss their faults. For a Linux memory comparison, keep
the same test session open after the revision completes. Find the
worker with `ps --ppid`. Read field 10 of
`/proc/<worker-pid>/stat` for minor faults and `Private_Dirty` in
`smaps_rollup` for private dirty pages. Compare the same workload,
page size and allocator. The large slot stack should use demand-zero
pages where the allocator supports them.

### Startup attribution

See [M24–M31](../issues/fresh-startup.md) for budgets. With a prepared
sysroot, compare sample zero (empty project store) with subsequent rows
in each of these runs. Use separate project directories as session.py
does automatically. Repeat at 100 functions.

```sh
python3 perf/session.py "$compiler" --jobs 2 --edit-method --modules --ranges --fresh --functions 10000 --samples 10 >fresh.jsonl
python3 perf/session.py "$compiler" --jobs 2 --edit-method --modules --ranges --functions 10000 --samples 10 >live.jsonl
```

Only a process's first row has a session-startup stage. Its intervals
use nanoseconds since the start of session initialization. Input sizes
are section lengths, zero where unspecified. Container and section
lengths overlap. A build-library interval indicates sysroot regeneration.
The startup summary merges the intervals before counting covered time.
A blocked worker may overlap useful work. Coverage does not establish
CPU usage or identify the critical path on its own.

The client completion time consists of startup, coordinator phases and
outside_session_ms (including launch and transport). In live requests
after startup, outside_ms is the residual. Cache runtime_ns and open_ns
are one-time costs inside the request. A lazy database can open shards
during later reads. Never add those timers to the coordinator phases.

On a pinned first edit with at least two jobs, the test frontend can
start after production loading. Its `sibling-load` record gives
`start_ns` and `end_ns` on the request clock. `overlap_ns` counts
the portion hidden by production checking. The coordinator charges
that portion to `production-check` alone. `test-graph` and `test-load`
show only the remaining tail, possibly zero. Individual frontend
stage timers and cache requests still cover the full work. A single
job or an ordinary disk request uses serial target ordering.

For Gravel, response_ns includes queueing and any lazy shard work
inside get_key or get_many. decode_ns covers envelope checks and
conversion to owned bytes. Both are included in read_ns. payload_bytes
counts verified value bytes delivered to the consumer, including
duplicates. `pinned_bytes` counts the subset returned as retained slices
of Gravel response buffers. Each `checked-components.record_bytes` counts
logical bytes visited in that target's archive. On projected fresh edits,
`pinned_bytes` must cover their sum less `shared_bytes`, the validated
pages already resident in production and used again by the test target.
Only explicit revisions can share leaves. The two-module range suites
require reuse of at least two pages. Avoiding a lookup can remove the
page from both targets. Gate physical reads as well as shared pages.

The checked directory retains up to 64 prior name queries from ordinary
functions and impls within that generation. It stores only absent and
single-slot answers. New names and hashes with multiple matches use
the full candidate index. `interface_lookups` counts every distinct
name hash in the changed declaration. `name_probes` counts the subset
requiring the full index. In the two-module range fixtures the original
body should require no full probes and the alternate body at most two.
The two targets together have an 80 KiB pinned input budget.
The offset index stores one start per 256 slots across the archive.
A lookup searches samples inside the edited module and then at most
4 KiB of item rows. The driver test `offset_search_reads_only_the_selected_block`
allows at most three additional pages (including the samples) on its 8,193-declaration fixture.
The two-module boundary test compares each start and preceding byte
with the expected slot. A layout change invalidates the component key.

The archive borrows ranges within one page. It still copies ranges
spanning pages and text that needs an owned string. These counters
exclude copies inside the storage engine and compiler deserialization
after delivery.

On a fresh explicit revision the driver queues one metadata probe for
each of four Gravel shards while the coordinator loads the package.
The [store layout](../jitter/store/README.md) uses a separate directory.
Populate the correct layout with sample zero before measuring edits. `prepared` counts
successful probes including absent shards. `prepare_ns` measures the
overlapping probe group. The `cache-join` stage measures any residual wait
before the summary. `read_shards` counts distinct shards with demand reads
over the process lifetime. `first_response_ns` is the subset of
`response_ns` for requests that first read at least one shard. A batch
counts once, including time for any other keys. This includes queueing
and can overlap recovery. It cannot isolate disk service time.

Run `python3 perf/startup.py <fresh.jsonl` or pipe in the live file.
Keep the workload and machine fixed per input. The report separates
sample zero, subsequent edits, runners and paired compiler versions.
Each row reports independent elapsed milliseconds, with nearest-rank p95.

#### Diagnosing tail latency

Pass `--runner aot` to session.py to isolate the AOT workload. Use
`python3 perf/startup.py --tails <fresh.jsonl` to see the contributing
phases of individual edits at or above each group's nearest-rank p95.
The report numbers package loads in trace order. For the two-module method
fixture, `load1` is production and `load2` is the test target. Tail output
lists individual loading stages taking at least 2 ms. The reported cache
times are nested in the phases. Never add them to
request time. Keep sample zero out of the comparison. As a control,
run the same binary on both sides with independent project stores,
then repeat with the candidate, holding CPU affinity and jobs fixed.
Use at least 40 pairs so a single outlier cannot set p95.

#### Shipped frontend work budget

On a prepared toolchain, the first request in either runner must show
`restore-resolved` and `restore-types` within `frontend-prefix`. Both
measure owned decoding. They may overlap. Neither `resolve-prefix` nor
`types-prefix` may appear. A cold build of the library can run both
constructors. Use a distinct PROVERB_SYSROOT directory per compiler
stamp when alternating binaries, since each can replace a stale image.

The prepared session maps the image once. Its `prepared-image` interval
includes executable identity, the frontend, prelude and Core readers on
one scoped pool of at most four workers. The suite checks their containment
and input sizes. Measure full initialization to include worker creation,
shutdown, publication and instance setup. Never sum nested intervals.

The sysroot tests compare the emitted typed standard library after clean
construction and restoration across targets. They also invalidate the
target, stamp and payload independently. Run them from compiler/ with
`cargo test --locked -p proverb-sysroot --lib`.

#### Mapped library rows

The `library-elaboration` records count indexed rows and distinct rows decoded by the end of a request.
Counts accumulate within one process and include the first request.
The first request also reports `library-uses` for the standard library's
resolved token references. Each file shares its decoded rows between
clients. The prepared two-module method edit may materialize at most
512 rows. All encoded rows still undergo format validation during
`restore-resolved`. Fixed-width encoding costs about 204 KiB extra on
the 64-bit little-endian target.
The `identity-items` record counts item slots in each target's shared
standard index and its local additions. These are sizes, including
retained items on live edits. On the fresh two-module method edit
the two targets must share the library and may have at most four
production and seven test items in the local layer.

A target library built in this process has no mapped rows.
`validate-program` verifies a shared digest and splits
the declarations and ordinary bodies. `decode-program` now measures only
declarations (including erased functions) and definitions, whose terms stay
in the mapped term store. Its input includes a borrowed
signature directory. `index-signatures` times reading that directory and
the signatures required by admission. Count the directory bytes once.
`decode-bodies` reads the
directory of ordinary bodies and any statements required for type
admission. Both workers use independent checked term ID decoders. The incremental suite requires each part to be consumed once,
accounting for the complete section including the 40-byte envelope.
`freeze` and `admit` are nested in `freeze-admit`.

The first request reports `library-typed-functions` for the type checker's
standard function headers. The prepared image stores names and source
locations in the directory so method lookup and revision keys can use
them without opening a header. Production and tests share the decoded
rows. The fresh two-module method edit can open at most eight headers.
The sysroot round-trip test checks that restoring the index opens zero
headers and that checking the whole library agrees with a clean build
on every target. This counter is separate from Core admission.

The `library-signatures` record counts stored ordinary signatures, rows
opened eagerly for admission, and all rows decoded through the request
(including eager rows). On an explicit projected method edit the total
budget is 384, with at most 32 beyond admission. Directory reads for
names and generic membership do not decode a signature. A projected
build follows the relevant generic calls on first demand for an ABI.
It solves the same sharing constraints over the reachable graph. Retained
revisions keep the full graph for subsequent invalidation.

Core hands erasure the ordinary signature and body positions from
the successful check. The release unit test
`erasure_shares_current_checked_positions_across_rejection_and_reordering`
requires the plan and checked revision to share one allocation. It
rejects a duplicate, moves bodies without moving signatures and checks
both the new positions and the still-pinned original directory.

The `library-bodies` record counts mapped rows, distinct rows decoded
through the end of the request, and rows loaded eagerly. Fresh Gravel
body projections may touch at most twelve ordinary library bodies in
total. This includes any eager admission work. Full outputs and clean
comparisons can demand the entire image.

Run the library tests with
`cargo test --release --locked -p proverb-core -p proverb-elab -p proverb-sysroot --lib`.
These exercise first use and repeated lookups, client shadowing and
mutation, prefix forks, the typed library and the stored image round trip.
The separate `cargo test --release --locked -p proverb-core --test program_admission`
covers changed definitions and rejection when a prefix cannot be reused.

The explicit two-module method edit is limited to 24 decoded Core
definitions and zero decoded elaborator rows. The observed 18 definitions
leave room for a few additional primitive operations. All prepared
starts in the suite, including logic predicates, must leave at least one
row in each section unread. To test the guard on the earlier implementation,
compare the predicate case before and after 31684c6b9. Mapping a row to
its decoded definition before skipping the prefix forced every definition.

#### Linux launch attribution

On Linux the client and the compiler use the same monotonic clock. The
first request partitions `outside_session_ms` into four disjoint times.
`launch_ms` starts before preparing the process and ends on entry to
Rust main, including dynamic linking. `dispatch_ms` covers argument and
option processing up to session entry. `first_input_ms` covers the gap
after initialization up to the first request timer, including waiting for
input. `completion_gap_ms` ends when the client sees the completion event,
including serialization, delivery and the small clock sampling gaps. Older
binaries and other platforms keep the aggregate measurement.

The incremental suite passes `--check-lazy-llvm` on the Linux unchanged
fixture. After each runner's first result the harness inspects the living
session's mappings. Neither Cranelift AOT nor Jitter needs LLVM.
The check runs outside the timed request. Benchmarks omit this flag.

On the first valid request of a Jitter session, `jitter.prestart` measures
dispatch of the blank worker inside the request phase. Worker setup
overlaps compilation. `request.jitter-image` includes the remaining wait
for readiness plus image preparation. `jitter.prepare_total` adds early
dispatch and the entire later `jitter.prepare` call per sample, including
catalog setup and the image phase. It excludes background
work overlapping compilation. The incremental suite checks that
the first acquisition consumed the early worker, subsequent revisions
never launch speculatively again, and AOT never launches it. Compare
process-tree CPU alongside elapsed time to account for overlap.

`jitter.worker_start` is the time from the start of the worker until the
first image has it, which is mostly compilation where it was started early.
Split `request.jitter-image` into
`jitter.acquire` (acquiring the worker, including residual wait for
readiness) and `jitter.after_acquire` (everything else in that phase).
Neither part should be added to the worker's concurrent timer. Reusing an
entire image bypasses acquisition and has no such breakdown.

For a separate diagnostic run set `PROVERB_JITTER_TIMINGS=1` in the
environment of `perf/session.py`. Use `perf/startup.py` on its JSONL
output to see sums per revision for lazy loads and prelinking. The `jitter-materializations` record contains individual
events with function identities and timing fields in nanoseconds.
On successful lazy calls, `object` plus `link` equals total
time. Lookup and codegen are components of `object`.
Different tests can run concurrently. Never add event totals to
the coordinator clock. Omit this variable from latency comparisons
because tracing increases traffic on each materialization.

### Diagnosing periodic host slowdowns

Use a separate Linux run when long requests recur at similar time
intervals across binaries or workloads. Keep a CPU outside the measured
set. The outer taskset pins the probe and the inner one pins the client
and compiler. Use a new path for each recording.

```sh
taskset -c 4 python3 perf/host_probe.py probe.txt taskset -c 0-3 python3 perf/session.py "$compiler" --baseline "$base" --baseline-sysroot "$base_root" --jobs 2 --edit-method --modules --ranges --fresh --runner aot --functions 10000 --samples 100 >probe.jsonl
python3 perf/host_probe.py probe.txt <probe.jsonl
```

The probe repeatedly computes a checksum of the same 512 KiB in memory,
sleeping 10 ms between calls. It stores monotonic start, duration and
thread CPU nanoseconds locally and writes them after the client exits.
The report pairs each fresh edit with overlapping calls from launch to
first result, using the original chronological rows. `peak_cpu_x` is
the maximum thread CPU time divided by the median of the entire probe
recording. A dash means no overlap. A high ratio can flag a slowdown
affecting independent work. Long requests have more chances to overlap
one. The probe also consumes CPU and memory bandwidth. Never filter,
adjust or replace ordinary p95 measurements using these results.

For a fresh Gravel body projection, count the **total** of reused and
recomputed instances at erasure, linking and interface verification.
The fixture allows up to eight production and sixteen test instances.
A large graph made entirely of hits still fails this check. The erasure
suite also compares a new generic import with independent rooted
collection and then requests the complete program in the same session.

For fresh projected Gravel edits the compiler has two read batches.
Jitter reads each object when a test needs it.
For full replay under `--verify-incremental`, no batch is allowed. Beyond
the existing replay budget, allow Jitter one lookup that tells whether
this compiler stored any object.

On the first request with a prepared frontend, `library-syntax` reports
the total number of mapped syntax rows. Its `decoded` field counts rows
expanded into full file arrays by bulk access. It excludes validation
and individual node reads. A fresh projected edit must leave that count
at zero. The syntax image test deliberately requests a bulk view after
an edit and checks invalid rows even outside the accessed subtree.

## Macro controls

Use a Linux x86-64 release driver with Jitter, a C compiler (`cc`) and
a prepared matching `PROVERB_SYSROOT`. Use an absolute path for the
sysroot. From the repository root run

```sh
python3 perf/macro_build.py "$DRIVER" --functions 100 --uses 5 > fixed.jsonl
python3 perf/macro_build.py "$DRIVER" --functions 100 --uses 9 --kind computed > computed.jsonl
python3 perf/session.py "$DRIVER" --functions 1024 --beside plain --check-beside > live.jsonl
python3 perf/session.py "$DRIVER" --functions 1024 --beside plain --check-beside --fresh > restart.jsonl
```

The default object builds spell out the expansion. The fixed template
chooses the larger operand. The computed one alternates larger and smaller
using a constant argument. Each places its inputs once, including a local
that shadows a caller name. With a driver implementing that form, add
`--paired` to alternate the expanded program with the macro version on the
same driver. Match rows by kind, size, jobs and sample. Use 5 and 9 uses
at 100, 1,000 and 10,000 functions and vary `--jobs` separately. Compare
CPU per placement and the difference between the two arms. Record fixed
costs separately before extrapolating to many uses.

Every build gets a fresh project and cache. A hit in parsing, typed
bodies or native functions fails the run. After timing, a C program links
the object, calls every export on five inputs and compares it with its own
loop. Each JSON row retains the driver's stages. Wall time covers the driver
command. `child_cpu_ms` counts waited children, including their own waited
children. Use this CPU measure with an in-process driver. A detached
compiler requires separate CPU accounting. Pin to one core for single-core
comparisons, and measure cold std generation separately.

For the edit runs replace `plain` by `copy` to put `#[derive(Copy)]` on an
unrelated struct, or compare `expanded` and `fixed` to put an unrelated
function beside the edited leaf. The latter pair uses a hand expansion
and a fixed macro respectively. The padding keeps the leaf byte offset
equal within each pair. `fixed` needs a compiler with user macros.
`--functions` counts the original leaf workload before adding the marker.

The ordinary session result and execution-path checks still apply.
`--check-beside` additionally bounds visited and rechecked bodies in each
warm request. The live limit is one of each per target. The restart limits
allow the reachable caller and test roots, up to five visited and four
checked per target. Jitter must emit exactly one object. Use at least two
sizes. Run `--verify-incremental` separately, without the work gate.

On 6537054ed, `--beside copy --fresh` is a negative control. At 100
functions the first edit visits 100 library and 102 test bodies, while
`plain` visits two and five. Both Jitter runs emit one object. Remove
`--check-beside` to collect the complete failing workload. Preserving
checked components on restart should eventually make both cases pass.
