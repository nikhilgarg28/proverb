# A running log of compile times

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `cargo xtask bench`, `cargo xtask bench-gate` and `perf/log.jsonl`

## Goal

`cargo xtask bench` compiles a fixed set of programs and appends a line to a committed log, as [the compile-time record](../design/performance.md) describes, so that compile time can be read over the history of the repository.

## Required behavior

- Per program and stage: wall time, items and statements per second, peak memory, speed-up from one thread to all.
- Generated programs of several sizes, to show growth.
- An instruction-count comparison in continuous integration that fails on a regression past a threshold.

## Out of scope

Stages that do not exist yet. The log starts with the core checker.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.

### 2026-11-30, the compile-time record accepted

The owner accepted decisions T1 to T5 of [design/performance.md](../design/performance.md). This task is to be done before milestone M1.

### 2026-11-30, the bench and the gate

`cargo xtask bench` generates five programs, measures each checker on each in a process of its own, and with `--record` adds a line to `perf/log.jsonl`: time to read the program, time to check it, statements a second, peak memory, on one thread and on all, and for the compiler's checker the instructions executed. `perf/README.md` describes the fields.

`cargo xtask bench-gate` builds the base beside the working tree and compares instruction counts on the same machine. Continuous integration runs it on every pull request with a limit of 5%; the label `compile-time-change` skips it.

Not done: per-stage figures, since there is one stage; and budgets, which the record says are set once there is a first measurement. The first measurement is now in the log.

### 2026-12-18 · PR #273 · Multiple bodies for one declaration

In a fixed pass a single duplicate used to disable reverse lookup for
every request. In 4b9ec89ea the dispatcher keeps pending positions in
publication order and resumes at the next sibling. In 1a846d119 the index
uses the first eight bytes of an identity as a bucket. Dispatch still
checks the complete identity. This index is private to the pass and
cannot authorize reuse. Cancellation and renewal restart the lookup
without dispatching a job twice. A generated contract adapter has its
own runtime symbol and shares the source method's scheduling key.

The following probe includes building the index. Run one optimized
Rust process per cell with Callgrind, one worker, 100,000 pending slots,
and a blocking request for slot 99,998. Reserve the index, insert all
keys in order, and stop on the first publication. In the second row the
last slot repeats its predecessor's key. For slot i the four little-endian
words of the key are (i + 100000 × j) times 0x517c_c1b7_2722_0a95 modulo
2⁶⁴, rotated left by 8 × j bits for j from 0 through 3. Both indexes
use the compiler's FxHasher. The instruction counts cover the whole probe,
including input construction. They do not predict package speedups.

| Keys | Original instructions | Full-key groups | Prefix buckets | Identity checks before first publication |
| --- | ---: | ---: | ---: | ---: |
| Unique | 11,496,286 | 14,819,940 | 10,633,628 | 1 → 1 |
| Last two share a declaration | 19,332,766 | 14,821,348 | 10,634,998 | 100,000 → 2 |

The scheduler tests force a prefix collision and renew an interest during
lookup. The elaborator test pulls a method and its contract adapter, then
compares the filled program with the serial result.

### 2026-12-18 · PR #273 · Client environments and Core admission

Compared 0d14e5ac0 with 72ac3caec on one pinned CPU. For each of 300
indices the package declares a one-field struct and a field reader. A leaf
alternates between 1u32 and 2u32 every second request. A filtered test
returns Ok. Each compiler runs a separate warm `test --session --release
--timings -j 1 --jitter report` in a separate package directory. Alternate
which runs first for each kind of request. Discard five requests per
process and take the median of twenty samples of each kind. Sum typecheck
and chapter13-frontend over production and test before taking medians.
Worker preparation is billed to typing, so a separate elaboration time
would overstate the savings.

| Request | Run 1, ms | Run 2, ms | Run 3, ms |
|---|---|---|---|
| One edited body | 20.36 → 19.13 | 22.36 → 20.65 | 20.42 → 18.82 |
| Unchanged | 20.44 → 18.46 | 21.83 → 20.22 | 20.86 → 18.53 |

The new environment was retained on both targets in every measured request.
Both still verify the program. These numbers exclude execution and do not
measure cold builds. Initial unpinned comparisons under competing builds
disagreed on the direction of the change.

The single-thread small Chapter 13 checker measured 656,116,829 instructions
before sharing record signatures and collecting admission nodes directly,
and 655,851,233 afterward (−0.04%, including the SelectVal fix). This
workload measures the general pass cost. It does not isolate records.

### 2026-12-18 · PR #273 · Linear search plans

A package with twelve u32 parameters, eleven adjacent strict inequalities
and a single explicit linear proof of the first versus the last took
28.69 ms without KV and 27.12 ms with a warm plan (median Chapter 13
check, c73b34982). Each pair ran in separate processes on CPU 1 with
the same release binary, alternating order. Discard the first two of
twelve pairs. This includes proof checking and excludes startup.

An earlier trial computed the compiler identity for loose files solely to
access plans. That raised the loose median from 30.75 to 45.23 ms.
Restricting plans to existing package caches gave loose medians of
29.87 and 30.38 ms with KV off and on respectively, with no plan lookup
in either run. This is a single synthetic proof, not a package-wide estimate.

### 2026-12-18 · PR #273 · Contract edits and lazy tables

The small single-thread Chapter 13 checker went from 655,851,305 to
656,132,832 instructions (+0.04%) across 658cab17d. In the live driver
fixture, changing a requirement and its uncalled reader retained 562 of
563 production and 565 of 566 test instances through linking. Changing the
test report in the same revision kept 564 test instances through erasure
but required a full test relink. The old path discarded all instances
on either edit. Serial checks compared all filled, erased and published
results before execution.

A local release harness at 969212fb9 measured worker setup plus the first
import of one table with two pointers to the same target. Each pair used
fresh ORC sessions with the same declared functions. Compare prebinding
every target and patching one aligned allocation with loading the table
object and resolving just its gate. Median microseconds across three runs
pinned to CPU 1, twelve alternating pairs per run after two warmups.

| Distinct targets in image | Prebind all | On import |
| ---: | ---: | ---: |
| 1 | 32.76 | 68.40 |
| 128 | 881.63 | 71.92 |
| 1024 | 7077.38 | 85.15 |

This isolates the worker. It excludes session construction, host validation,
IPC, guest execution and promotion. A single fully used table costs more.
The intended saving is on images with many unused targets. No body was
loaded in either case. Tables aligned beyond a page still prebind.

At 3d7284d59 the same combined edit relinks 2 of 566 test functions.
The new local type imports were already numbered before the report.
Type or call imports that would change discovery still need a full link.

At 56d4f188f the live Jitter session reuses six of seven requested
plans on a leaf edit. Reverting localizes the leaf again while all seven
objects hit. Changing the report to take the success path reuses three
plans and creates two. The final edit to the uncalled reader reuses
all five. These counts cover requested functions only. They exclude
whole-target admission, eligibility checks and interface publication.

### Live header reuse and the session benchmark

At d20f59ea5, three alternating paired runs against 14333f895, one
pinned CPU, release, no KV. The package had 300 structs and readers
plus a leaf and a test. A fixed-width local rename now keeps the
environment in both targets. After five warmups per binary each run
measured 20 edits and 20 repeats. Median combined typecheck and
frontend time on edits went from 21.2–21.9 ms to 17.8–18.3 ms and
on repeats from 18.3–18.8 ms to 17.7–17.8 ms.

On the same revision, perf/session.py defaults, release with Jitter,
two jobs, shared compiler and execution KV per run, 10,000 functions,
one warmup then 20 leaf edits per mode. Resident AOT first result
median 1,525 ms (p95 1,711) and Jitter 1,487 ms (p95 1,632).
Median typecheck across production and test targets costs 965 and
906 ms respectively, even with only one typed body miss per target.
Loading modules costs another 334 and 354 ms. These wall times include
the test report and all admission work. Each result carries the
current edited value.

### Compiler reads on blocking workers

Same perf/session.py workload and release settings as d20f59ea5,
sequential runs on the shared host. Each typed hit normally reads two
records. Removing the Tokio round trip and intermediate Arc copy on
synchronous reads reduced resident typecheck medians from 965 to 445 ms
for AOT and 906 to 412 ms for Jitter. LMDB still verifies the same size
and digest under a short read transaction. Jitter still uses async batches.

| First result in ms, median / p95 | Before | Direct read |
| --- | --- | --- |
| Resident AOT | 1525 / 1711 | 1103 / 1370 |
| Resident Jitter | 1487 / 1632 | 1055 / 1187 |
| Fresh AOT | 2556 / 2840 | 2084 / 2218 |
| Fresh Jitter | 2492 / 2674 | 2010 / 2177 |

All 168 reports (including warmups) matched the edited leaf and
requested execution mode. These are end-to-end elapsed times, subject
to host load. The compiler instruction gate runs separately.

### Declaration ordinals by sibling head

Same 10,000-function protocol immediately after aac397d72. Replacing
the sibling scan with a map brought the median cost of load-modules
across both targets from 344 to 23 ms (AOT) and 369 to 23 ms (Jitter)
in the resident run. All 84 reports including warmups matched.

| First result in ms, median / p95 | Direct read | Plus sibling index |
| --- | --- | --- |
| Resident AOT | 1103 / 1370 | 693 / 1042 |
| Resident Jitter | 1055 / 1187 | 679 / 750 |
| Fresh AOT | 2084 / 2218 | 1870 / 2029 |
| Fresh Jitter | 2010 / 2177 | 1912 / 2064 |

Resident typing still accounts for 426 and 429 ms respectively.

### Direct worker claims in the bounded window

At dc824623e a sweep of 100, 1,000, 2,500 and 5,000 functions showed
roughly 40 ms of typing per 1,000 functions across both targets with two
workers. At 5,000 functions two workers were slower than one. A worker
waited for another dispatch from the reducer even with jobs queued.

With workers claiming directly, the same 10,000-function resident run
(two workers, one warmup and 20 leaf edits per mode) measured first
result median / p95 of 528 / 823 ms AOT and 520 / 594 ms Jitter, down
from 693 / 1042 and 679 / 750 ms. Typecheck medians were 290 and
284 ms. No new fresh-process measurement for this change.

Smaller 5,000-function probe, six edits per mode, median ms before and
after. All returned values and execution modes checked.

| Jobs | AOT before | AOT after | Jitter before | Jitter after |
| --- | --- | --- | --- | --- |
| 1 | 310 | 268 | 280 | 247 |
| 2 | 342 | 289 | 350 | 279 |
| 4 | 265 | 247 | 266 | 261 |

The serial route is unchanged. Its variation and outliers up to 708 ms
in the short runs limit the conclusions, especially for four workers.
Two workers still trail one on this workload. Measurements are sequential
wall times on a shared host, not a general recommendation on job count.

### Signature storage on fixed-position edits

All 40 measured resident revisions (perf/session.py defaults) reused
the file signatures in both targets. Median / p95 first report in ms
was 520 / 794 AOT and 509 / 793 Jitter versus 528 / 823 and 520 / 594
at 5f210e234. The median differences are small and Jitter's tail grew.
This is a storage win. No general latency improvement established.

In separate empty KV directories, measured lmdb-v1/data.mdb file
length after edit 1 and edit 11 of the same workload. At d20f59ea5
(before the read, sibling and worker changes as well), both AOT and
Jitter grew from 10,047,488 to 28,971,008 bytes. With signature reuse
both stayed at 8,110,080 bytes. Other entries can still consume free
pages. This measures file growth over ten edits, not live record size.

### Repeated parameter flow queries

On a single-worker warm package check with 2,000 unrelated functions
and one changed leaf, Callgrind inclusive instructions in growing_call
went from 115,098,583 at dc824623e to 61,412,541 with the bounded
query table. Both runs reused 2,000 typed bodies. The later compiler
also reused the signature file and changed worker scheduling. The count
is restricted to generic growth checking. Valgrind printed brk growth
warnings in both runs.

Relative to 399239235, perf/session.py defaults, resident growth
medians across both targets dropped from 19.4 to 15.4 ms AOT and
19.3 to 14.9 ms Jitter. First result median / p95 was 484 / 767 ms
and 503 / 859 ms respectively. Jitter's tail is still variable.
The table keeps at most 1,024 exact pattern queries per pass, including
failed matches. It retains no term IDs or cycle decisions across edits.

### Resident typed bodies

Same 10,000-function resident session protocol against a56ab2477.
Every one of the 40 edits found 9,998 production and 10,000 test bodies
in memory. These hits skip directory and body reads, but still decode
the portable body. The test target found the new leaf in KV. Timings
report resident-bodies hits and retained_bytes (wire payloads only).

| Median stage or first report, ms | AOT before | AOT after | Jitter before | Jitter after |
| --- | --- | --- | --- | --- |
| Type checking | 266 | 241 | 286 | 255 |
| First report | 484 | 453 | 503 | 479 |
| First report p95 | 767 | 859 | 859 | 717 |

Median driver high water in KiB went from 369,044 to 374,712 AOT and
381,454 to 374,828 Jitter. An intermediate implementation that copied
dependency lists measured 380,148 and 395,620 respectively. These
process peaks include other stages. No claim about memory savings.

### Jitter qualification versus execution

At 42283b5bd each selection walked the statements of every eligible
function. With qualification reuse, perf/session.py --functions 132
--untaken 128 --samples 3 checked all 141 selected bodies at cold launch,
localized nine and emitted nine objects. Each following revision qualified
one new body, retained 140, reused eight native plans and objects, and
made one of each. AOT and Jitter returned the four current leaf values.
Closure selection, data, bindings and ABI checks still run. The counts do
not measure timing or eliminated upstream erasure.

### One leaf edit at three program sizes

At fe17c2a84, run `perf/session.py` with `--functions` set to 100,
1000 and 10000 in turn. Each mode starts with a new package and store.
Exclude the first request and measure 20 leaf edits with two jobs. All
120 measured requests reported the current value on the requested path.
Times are milliseconds. Type checking sums production and test stages per
edit before taking the median. Hits count both targets together.

| Functions | Mode | First report median | First report p95 | Type checking median | Resident hits per edit |
|---:|---|---:|---:|---:|---:|
| 100 | AOT | 56.76 | 110.29 | 6.3 | 198 |
| 100 | Jitter | 61.87 | 92.13 | 6.8 | 198 |
| 1000 | AOT | 96.37 | 179.50 | 29.2 | 1998 |
| 1000 | Jitter | 103.93 | 285.29 | 32.3 | 1998 |
| 10000 | AOT | 484.18 | 828.71 | 257.6 | 19998 |
| 10000 | Jitter | 583.49 | 956.76 | 310.2 | 19998 |

Every unchanged typed body hit the resident cache. At 10000 functions the
type checking stage still accounted for over half the median first report
time in each mode. It includes validating read sets, decoding, remapping
and typed export. This experiment does not isolate their individual costs.
The edit changes no ABI and does not measure the new signature invalidation
path. Sequential runs on a shared host cannot establish a backend speedup.

### Revision hashing during a warm edit

Use the 1000-function AOT input from `perf/session.py` with one job and
a new package and KV per process. Start Callgrind 3.24 with instrumentation
off. After the report for 10001 and revision completion, change the leaf to
10002, enable instrumentation and request the second revision. Dump after
its completion. Both reports matched in every run. The counts below are
inclusive driver instructions from one dump per binary. Rows overlap.

| Scope | 3c2c5ac14 | Lazy streaming state | Separate buffer flush path |
|---|---:|---:|---:|
| Revisions::new | 29,091,239 | 23,580,799 | 20,261,666 |
| Revisions::content | 13,130,619 | 11,761,580 | 9,976,836 |
| Revisions::signature_content | 4,117,808 | 6,145,834 | 4,351,189 |
| items::collect_with_cache | 29,226,970 | 31,239,100 | 29,333,842 |
| proverb_types::run | 139,101,000 | 134,550,370 | 127,534,010 |
| Whole dump | 409,879,654 | 403,671,418 | 397,623,044 |

The final version uses direct BLAKE3 for keys fitting one buffer and
streams only on overflow. Keeping the flush path separate recovered most
of the intermediate regression on file signatures. File signature hashing
alone still rose 5.7%, collection overall rose 0.37%, and the complete
type stage fell 8.3%. The driver dump fell 3.0%. Valgrind warned about
brk growth in each run. These are instruction counts for a live edit,
not elapsed times or the CI cold compilation workloads.

### Declaration-local path and type tables

Repeat the preceding warm AOT experiment on efd62308e and with a linear
lookup through four entries, building the reverse index at the fifth
distinct value. Larger tables and the local token index use the compiler's
FastMap. IDs still follow insertion order. A regression checks all old
indices on every insertion through 32 distinct values.

| Inclusive driver instructions | efd62308e | Small tables |
|---|---:|---:|
| typed_out::function | 22,002,423 | 17,736,778 |
| proverb_types::run | 127,534,010 | 124,078,122 |
| Whole dump | 397,623,044 | 393,256,613 |

One dump per binary with the same brk warning. Typed export fell 19.4%,
type checking 2.7% and the whole dump 1.1%. The input favors declarations
with few distinct paths and types. These numbers do not measure larger
generic bodies or elapsed time. Export still visits each declaration.

### Elaborating changed leaves on type workers

Run `perf/session.py` with the default 10000 functions, two jobs, one
warmup and 20 edits per mode. Every measured edit produced the expected
report. On all 40 edits the production target accepted 9998 previously
elaborated declarations and one freshly elaborated leaf from the typing
workers. The test target accepted 10000 prior results and one fresh leaf.
Both targets validated the complete environment before using the products.

| Mode | First report median (ms) | First report p95 (ms) | Type checking (ms) | Remaining frontend (ms) | Core check (ms) |
|---|---:|---:|---:|---:|---:|
| AOT | 478.47 | 796.32 | 256.90 | 58.89 | 21.67 |
| Jitter | 460.80 | 506.01 | 251.15 | 54.51 | 21.55 |

Stage times are medians of the sum across the two targets. Type checking
includes early elaboration. This measures where the work ran. It cannot
isolate a latency benefit from overlapping the single small leaf. The
remaining full-target work still dominates.

### M5-04 · Test preparation after a literal edit

Run `python3 perf/session.py /path/to/proverb --functions 132 --untaken 128 --samples 5`
with the release driver and Jitter enabled. Each mode runs a cold test and
five edits. The harness checks the reported value each time. Before this
change each preparation unconditionally scanned exports and traversed the
selected instructions. Both modes now reported one cold traversal and
five `runtime-closure` hits. Each edit still checks references in changed
selected bodies and validates the required runtime bindings.

Jitter qualified 141 functions cold and one per edit. Nine resolved each
time, with eight object hits and one new object on each edit. Median warm
report latency was 74.76 ms for AOT and 80.92 ms for Jitter. The sample
maxima were 80.76 and 638.70 ms respectively. This small run establishes
the change in work counts only. The driver still enumerates selected
requests and checks the entire target before launch.

### M6-04 · Selected native layouts

The codegen test `sparse_layouts_follow_only_dependencies_and_match_dense_offsets`
places a record at slot 9,999. The focused layout table now contains four
entries for the record, array, element and flag, down from 10,000 initialized
slots. The test compares each layout with the complete AOT pass. The count
measures table entries, excluding hash table capacity and metadata.

### M5-05 · Runtime initializer verification

The maximum-array-length regression checks two supplied elements against
4,294,967,295 declared elements. The verifier now compares lengths in
constant space. The previous temporary would have needed 4,294,967,295
TypeId slots. We did not allocate it to time the old path. On exact
signature-preserving link patches the verifier checks only the written
data slots. The live scalar regression compares a two-static patch with
a clean check and retains every function check. The negative test changes
one of three statics and compares the diagnostic with a full check.

### M5-06 · Verified type tables

Run `perf/session.py` with 1,000 functions and five edits in both modes.
Before the change every edited image rebuilt its type index and traversed
the aggregate layout graph. The four cold target publications each checked
a table. All 20 warm target publications reported a `verified-type-table`
hit, with one changed body per target still verified. All 12 guest results
matched the edit. Only work counts are comparable during concurrent builds.
Keeping the index owns one copy of the type keys per live namespace,
including function pointer argument lists. It retains no body arenas.

### M5-07 · Foreign validation

On the same 1,000-function workload with five edits per execution mode,
four cold target publications performed the foreign checks. All 20 warm
publications retained those checks. Each local patch still validates
the changed slots before comparing parameter types and linkage. The
separate publication test changes the export mapping, observes a fresh
check and confirms rejection of the reserved C name `main`.

### M5-08 · Publication after leaf edits

Run `python3 perf/session.py /path/to/proverb --functions 10000 --samples 20`
with two workers. Compare with the recorded c4a8d2d4c run using the same
inputs. Times are warm medians in milliseconds. Publication sums the two
`test-verify-interface` stages per request. This comparison includes M5-04
through M5-08 and M6-04.

| Mode | Earlier publication | Current publication | Earlier first result | Current first result |
| --- | ---: | ---: | ---: | ---: |
| AOT | 2.887 | 0.035 | 478.47 | 495.74 |
| Jitter | 2.794 | 0.043 | 460.80 | 470.21 |

All 42 results matched the edited leaf. Each warm revision retained both
type and foreign checks for both targets, verified one body per target
and reused the runtime bridge slots and selected closure. This removes
most publication time. The runs show no end-to-end speedup. Type checking
still took 256.5 ms AOT and 246.4 ms Jitter across the two targets.

### M3-05 · Ordered header reads and borrowed signature payloads

Repeat the warm 1,000-function AOT Callgrind protocol above on 987c1533c
and with the cursor and decoder changes. The first revision prepared the
library before instrumentation. Both runs checked reports 10001 and 10002.
One dump per binary, same Valgrind brk warning. Inclusive rows overlap.

| Scope | Before | After |
| --- | ---: | ---: |
| Revisions::new | 20,257,578 | 17,495,815 |
| Shard::lookup | 10,317,832 | 8,466,442 |
| items::collect_with_cache | 29,456,472 | 27,500,571 |
| proverb_types::run | 124,173,525 | 118,942,096 |
| Whole dump | 393,123,977 | 388,200,701 |

Type checking used 4.2% fewer instructions and the full dump 1.3% fewer.
The cursor relies on the resolver sorting uses by syntax index. The
portable bytes, identity remapping and dependency checks are unchanged.

Repeat the 10,000-function edit sequence from M5-08. The type column
sums type checking of both targets per request. Warm medians in ms.

| Mode | Earlier type | Current type | Earlier first report | Current first report |
| --- | ---: | ---: | ---: | ---: |
| AOT | 256.54 | 233.45 | 495.74 | 431.63 |
| Jitter | 246.45 | 229.24 | 470.21 | 437.79 |

Both runs checked all 42 reports and retained the type table, foreign
interface, bridge slots and runtime closure on all 40 edits. Host variance
affects wall time. The instruction measurements above better isolate the
type change.

The small release benchmark in perf/log.jsonl measures cold backend
preparation, including the M5 verifier changes. Its generated workload
does not exercise signature replay. The last earlier record at 658cab17d
measured 0.198 ms serial and 0.374 ms with automatic parallelism. The new
record measured 0.185 and 0.532 ms during concurrent profiling. A separate
record after the suites finished measured 0.183 and 0.356 ms. In three
quiet repeats the serial display read 0.18 ms each time and the parallel
display read 0.36, 0.36 and 0.51 ms. Core instructions in the quiet
record were 655,583,240 versus 656,132,832 in the earlier record.

### M4-06 · Ordered logical admission

On the small cold benchmark, Core went from 655,581,630 to 655,733,255
instructions (+0.023%). The intervening record preceded the counter fix.

Using the session runner with two workers and persistent KV, generate 200
predicates of the form `logic fn p0(n: Nat) -> Prop { n < 10 }` with
successive names and one test returning Err(73u32). After a warmup,
toggle the bound between 10 and 11 at indices 0, 199, 199, 0 four times.
Each runner returned 73 throughout. Both targets rechecked 200 definitions
for the first edit position and one for the last. The median summed
chapter13-check times for eight edits per position were 6.52 and 5.14 ms
for AOT, 6.97 and 5.66 ms for Jitter. This compares two edit positions
within one build. The end-to-end medians (56.59 and 57.26 ms for AOT,
81.28 and 95.05 ms for Jitter) show no overall speedup. The generic growth
pass alone took 12 to 15 ms across the two targets despite identical calls.

### M3-06 · Generic growth in live targets

Repeat the M4-06 workload with the command in perf/README.md. Both
targets retained finite instantiation on all 32 warm revisions across
the two runners. The median sum of generic-growth times across targets
was 0.005 to 0.006 ms for each position and runner, down from 12 to
15 ms. Completion medians for first and last edits were 52.72 and
45.41 ms for AOT and 66.95 and 62.82 ms for Jitter. The runs include
other variable costs, so only the stage measurement isolates the change.
The small cold benchmark measured 656,127,933 Core instructions versus
655,733,255 before (+0.06%). It does not exercise the live graph cache.

### M3-07 · Temporary term layers

The three-function caller edit in perf/README.md crosses the session
layer limit on 65d8fdbf3. Out of 75 warm edits, both runners lost
all elaboration hits on edit 59 (80.7 ms AOT and 84.3 ms Jitter).
With retained environment terms and rejoined worker layers, all 75
edits per runner retained one production declaration and three test
declarations, elaborating one per target. Every returned code tracked
the edit. Edit 59 took 40.7 ms AOT and 45.8 ms Jitter. The earlier
run overlapped a build, so the counts are the reliable comparison.
The cold small benchmark measured 655,841,126 Core instructions
versus 656,127,933 before (−0.044%).

### M6-05 · Symbol lookup in a verified selection

Run perf/session.py with eight samples and two jobs. For 128 and
1,024 untaken calls use 132 and 1,028 functions respectively. All
36 reports across AOT and Jitter matched the edited value. On every
warm Jitter request the directory was reused, one body requalified,
nine functions resolved and one object emitted. The two closures
contained 141 and 1,037 eligible functions. Median jitter-prepare time,
including worker startup, was 18.76 and 30.31 ms respectively. These
counts establish which work was skipped. They do not establish constant
startup latency. Static provisioning and export checks remain per image.

The small cold benchmark measured 0.183 ms for serial backend
preparation on both builds. Core instructions changed from 655,841,126
to 655,986,342 (+0.022%). That benchmark does not run Jitter.

### M6-06 · Static layout and relocation reuse

Repeat M6-05 after the release builds finish. All 36 reports matched.
For each workload the first Jitter request checked four nonempty data
initializers. Each of eight edits retained all four, resolved nine
functions and emitted one object. Median jitter-prepare time including
worker startup was 19.99 ms with 128 untaken calls and 21.17 ms with
1,024. The previous medians were 18.76 and 30.31 ms. Startup varies,
so the work counts provide stronger evidence than the latency change.
The cold small benchmark measured 0.183 ms serial backend preparation on
both builds and 655,994,759 versus 655,986,342 Core instructions.

### M3-08 · Caller elaboration on typing workers

Run perf/session.py --edit-caller --functions 3 with two jobs. Before,
zero of 20 warm edits per runner delivered a fresh elaboration on a type
worker. After, all 20 did on both production and test targets. All reports
matched. First-result medians changed from 41.19 to 43.88 ms AOT and
43.11 to 45.43 ms Jitter. Repeating with 75 edits gave 41.04 and 41.24 ms
and the same scheduling counts per edit. A run concurrent with the type
suite gave 116.54 and 146.29 ms. No consistent latency improvement
established. The cold small Core count was 655,991,868 instructions,
previously 655,994,759. Cold checking does not exercise this path.

### M4-07 · Typed cache addresses

Repeat M3-08 after adding the ordered keys to each dependency digest.
All 194 reports matched, including the four cold launches. Each warm
edit produced one fresh caller on the typing worker for each target.
For 75 edits at three functions, median first report took 41.95 ms AOT
and 42.69 ms Jitter. For 20 edits at 1,000 functions, the medians were
74.06 and 71.39 ms. Median combined typecheck time across the two
targets grew from 4.22 to 27.37 ms across the two workloads. This
includes typed export and worker elaboration. The cold small Core
benchmark measured 655,820,330 instructions, previously 655,991,868.

### M4-08 · Live typed exports

The first version cloned each retained tree into the next revision. At
1,000 functions and 20 edits the first report medians went from 74.06
to 78.45 ms AOT and 71.39 to 81.08 ms Jitter. Repeating the prototype
for 60 edits gave 79.23 and 76.13 ms. Share immutable trees between
the resident table and elaboration instead.

Run `perf/session.py --edit-caller` in baseline, candidate,
candidate, baseline order with two jobs, warm standard libraries and
separate KV stores per process. The baseline binary is 6cf43972f, so
the comparison also includes M4-07. All 456 reports matched including
16 initial launches. Each warm candidate edit rebuilt one export per
target. The baseline exported every function. Times are pooled medians
in milliseconds, first report for each runner and combined typecheck
time across targets for both runners. Memory is maximum driver VmHWM.

| Workload per process | Build | AOT | Jitter | Typecheck | Peak KiB |
|---|---|---:|---:|---:|---:|
| --functions 1000 --samples 35 | baseline | 78.54 | 81.60 | 28.35 | 180668 |
| same | shared | 80.90 | 82.10 | 28.94 | 182560 |
| --functions 300 --samples 20 --call-depth 12 | baseline | 68.55 | 64.72 | 18.15 | 195872 |
| same | shared | 63.06 | 60.23 | 13.49 | 198376 |

Tiny functions regressed by 3.0% AOT and 0.6% Jitter with substantial
run variation. Nested calls reduced typecheck time by 25.7% and first
report latency by 8.0% and 6.9%. The namespace comparison and tree
retention have costs even for trivial bodies. The cold small Core count
was 655,999,259 instructions versus 655,820,330 before this change.

### M5-09 · Edges to existing specializations

Run `perf/session.py --edit-generic-edge --functions 12 --samples 25`
with two workers, first on d9b30ce23, twice on the candidate and again
on d9b30ce23. Each process gets a new KV directory and a warm standard
library. An unselected root requests identity<u32> before the edited body
alternately adds and removes a call to that specialization. All 208
reports matched, including eight initial launches.

| Median over warm edits | Before | After |
|---|---:|---:|
| First AOT report, ms | 55.11 | 43.79 |
| First Jitter report, ms | 56.74 | 44.47 |
| Erasure and link for both targets, ms | 8.347 | 0.305 |
| Interface verification for both targets, ms | 1.075 | 0.031 |

Each build lowered one instance per target on all 100 warm edits.
The original relocated 572 production and 578 test functions each time.
The candidate relocated one per target. Peak driver memory was 159,412
and 158,996 KiB. The cold small Core check measured 656,017,014
instructions versus 655,999,259. Changing a first discovery can still
require full linking. Cold erasure still validates all batch roots.

### M5-10 · Share admitted library roots between targets

Compared eb93c5760 with the shared library implementation using
`perf/session.py --fresh --functions 12`. Each sample starts a driver.
The KV directory survives within each mode of a run. Ran old, new,
new, old with 10 samples and reversed the order with 25 samples.
All 296 reports matched, including 16 initial reports excluded from
the medians. The first series moved first AOT report time from 229.94
to 249.55 ms. The repeat moved it from 232.09 to 219.91 ms. Startup is
noisy. Both series consistently spent less time in erasure.

| Median over 70 fresh processes per mode per build | Before | After |
|---|---:|---:|
| AOT erasure and link, both targets, ms | 10.067 | 9.174 |
| Jitter erasure and link, both targets, ms | 10.047 | 9.212 |
| First AOT report, ms | 231.91 | 225.07 |
| First Jitter report, ms | 231.88 | 226.57 |

Production lowered 570 instances each time. The test target went from
577 to 18, reusing 559 roots. Both targets still relocated and verified
their full image. Peak driver memory was 155,048 and 153,416 KiB. The
small cold Core check used 655,823,297 instructions versus 656,017,014.
Additional runtime types, implementations or statics preclude sharing.

### M4-09 · Logical function exports in a live session

Ran `perf/session.py --edit-predicates --functions 129 --samples 10`
before and after the logical export change, then in reverse order. The
harness checked 88 AOT and Jitter reports including the cold requests.
Across 40 warm edits per build, each target formerly rebuilt all 128
predicate trees. Each now rebuilt one. The two test-only exports hit
on both builds.

| Median over warm edits | Before | After |
|---|---:|---:|
| AOT type checking, both targets, ms | 7.26 | 7.15 |
| Jitter type checking, both targets, ms | 7.95 | 7.54 |
| First AOT report, ms | 36.78 | 36.93 |
| First Jitter report, ms | 55.47 | 54.35 |

This measures reduced work with little effect on total time for small
predicates. The peak driver high-water mark rose from 160,548 to
160,840 KiB. Logical exports occupy session memory and have no portable
body payload. The small cold Core check used 656,014,867 instructions
versus 655,823,297. The proof regression requires a typed hit followed
by rejection after an equation changes.

### M5-11 · Client statics and shared library roots

Compared 5061eef84 using `perf/session.py --edit-static --fresh
--functions 12 --samples 10` in old, new, new, old order. All 88 reports
returned the current initializer. Per test target, 559 library roots
were reused and 18 instances lowered, versus 577 lowered before. First
report medians rose from 225.00 to 245.02 ms for AOT and from 220.35 to
246.33 ms for Jitter. Several unrelated stages also slowed down,
including loading the standard prefix and generic growth checking.

Repeated with the same session harness, alternating binaries on every
initializer and reversing their order on alternate edits. Each binary
and mode kept its own KV directory across restarts. All 204 reports
matched. Excluding the four initial runs gave 50 pairs per mode.

| Paired series medians | Before | After |
|---|---:|---:|
| AOT erasure and link, both targets, ms | 9.405 | 9.096 |
| Jitter erasure and link, both targets, ms | 9.099 | 8.901 |
| First AOT report, ms | 228.53 | 223.58 |
| First Jitter report, ms | 225.40 | 217.08 |

The timings disagree on direction. The repeatable result is the saved
lowering work. In the separate resident run all 20 warm edits returned
the new value with zero instances lowered. Peak driver memory in the
paired run was 152,724 and 152,476 KiB. The small cold Core check used
655,995,663 instructions versus 656,014,867.

### M6-07 · Resolve retained fingerprints before binding native plans

Ran `perf/session.py --call-chain --functions 32 --samples 10` on
e44a07f01 and the changed driver, then repeated in reverse order.
All 88 reports matched the edited leaf. The 20 warm Jitter requests
per build resolved 38 functions each, including the harness. The
baseline bound a plan on every resolution. The new driver answered 37
from retained fingerprints each time. Only the edited leaf needed a
bound plan, packing and decoding 50 bytes. Both builds lowered one
instance per target on every edit.

| Warm median | Before | After |
|---|---:|---:|
| First AOT report, ms | 43.21 | 43.08 |
| First Jitter report, ms | 54.02 | 49.05 |
| Jitter children, ms | 13.19 | 12.42 |

The two baseline Jitter series differed by 12 ms. The saved bindings
are repeatable. A precise time saving is uncertain. Peak driver memory
was 156,872 and 156,544 KiB. Cold small Core checking used 655,815,475
instructions versus 655,995,663. First demand on a fresh revision with
no verified recipe still localizes to establish the object key.

### M4-10 · Portable logical typing across restarts

M4-09 incorrectly described the portable format as unable to represent
logical bodies. The record already distinguished them. This change removes
the logical-only replay path and uses the existing identity remapping,
visibility checks and dependency validation for both roles. No proof
judgment is stored.

Ran `perf/session.py --fresh --edit-predicates --functions 129 --samples 10`
on 60e491102 and the unified path, then repeated in reverse order. All 88
reports matched. Over 40 measured restarts per build, the baseline retyped
128 logical definitions per target without counting them in `typed-body`.
The new driver recovered all 128 from disk in production 32 times and
127 on the other eight requests. The test target hit on all 128 predicates
and both test functions every time. Edits alternate between two previously
seen bounds, so the store can return a historical result.

| Fresh process median | Before | After |
|---|---:|---:|
| AOT typing, both targets, ms | 8.89 | 8.27 |
| Jitter typing, both targets, ms | 9.73 | 9.65 |
| First AOT report, ms | 210.55 | 213.89 |
| First Jitter report, ms | 234.90 | 242.38 |

These small predicates saw no end-to-end speedup. Portable decoding,
resolution and admission still have costs. Peak driver memory was
154,704 and 154,420 KiB. The cold small Core check executed 655,992,319
instructions versus 655,815,475.

### M5-12 · One-shot test targets

Compared ad6962a3e with batch sharing in release drivers, alternating
order for 16 edits after one warmup per driver and mode. Each edit changed
a scalar static read through two functions. Each fresh process ran
`test --timings -j 2` with its own driver's warm sysroot and KV directory.
All 68 JSON reports had the expected changed error code. Every candidate
production target lowered 561 functions and every test target reused 559
and lowered nine. Previously both targets lowered all their functions.

| Median, ms | Before | After |
|---|---:|---:|
| AOT erasure, both targets | 8.67 | 8.37 |
| Jitter erasure, both targets | 8.98 | 8.59 |
| AOT command | 232.96 | 230.15 |
| Jitter command | 230.27 | 229.88 |

The first link now saves copies and tracks dependencies. Both links still
relocate every function. The wall time changes are too small to establish
a user-visible speedup. The small cold Core check executed 655,991,534
instructions versus 655,992,319.

### M4-11 · Finite instantiation across targets

Repeated the M5-12 scalar static experiment against 11d6759b1. Each
candidate checked the production graph once and reused it for the test
target. All 68 expected AOT and Jitter reports matched. Timings below
exclude warmup and combine the two targets.

| Median, ms | Before | After |
|---|---:|---:|
| AOT generic growth | 12.41 | 6.53 |
| Jitter generic growth | 12.81 | 6.41 |
| AOT command | 231.46 | 223.89 |
| Jitter command | 230.74 | 228.51 |

This workload adds only monomorphic test declarations. A test-only
generic function still requires its own analysis. The small cold Core
check executed 656,008,733 instructions versus 655,991,534.

### M4-12 · Share each retained tree with elaboration

M4-08 shared the handoff with the typer but copied the tree again on
insertion into the elaboration snapshot. The live cache now retains
the original allocation. Equality still falls back to the full structure
when an independent export replaces it.

Ran `perf/session.py --edit-caller --functions 1000 --samples 30` with
two jobs and warm standard libraries in baseline (a2bebb526), candidate,
candidate, baseline order. All 248 AOT and Jitter reports matched including
the eight initial launches. Pooled medians exclude those launches.

| Metric | Before | After |
|---|---:|---:|
| Peak driver KiB across runs | 181708 | 176624 |
| First AOT report, ms | 71.74 | 72.66 |
| First Jitter report, ms | 78.60 | 74.14 |
| AOT typecheck, both targets, ms | 27.18 | 27.14 |
| Jitter typecheck, both targets, ms | 27.88 | 27.32 |

Peak memory fell by about 5 MiB. Latency was mixed and Jitter p95 varied
widely. The small cold Core check executed 656,009,741 instructions
versus 656,008,733.

### M1-923 · Defaulted contract parameters

Compared f652b2072 to the written-entry fix. Ran release
`xtask bench-one <package> types 1 once` under Callgrind with collection
limited to the measured region. Each binary processed the same saved
litmus package copy (`c0`) and a second package with 100 copies of the
new contract-default UI fixture in separate modules.

| Single-thread typecheck | Before | After |
|---|---:|---:|
| Litmus instructions | 2,620,716,279 | 2,621,233,118 |
| Litmus errors | 2,236 | 2,236 |
| Contract-default instructions | 1,351,878,847 | 1,349,483,067 |
| Contract-default errors | 400 | 0 |

The litmus instruction count rose 0.02%. Valgrind warned about brk
growth for both litmus runs. The second comparison includes the change
in diagnostic work. The cold small Core check executed 656,009,842
instructions versus 656,009,741.

### M1-925 · Generic addresses in accessor arguments

Core now inspects callback arguments to held calls, cases and value
selections in the generic growth pass. The cold small Core check took
655,859,480 instructions, down 0.02% from 656,009,842. The new regression
checks unused functions in both profiles so it exercises admission
independently of runtime reachability.

### M1-926 and M3-09 · Discover calls and function addresses once per walk

The same traversal now drives generic growth checking, the retained
request list and shared ABI constraints. A generic address depending
on a parameter needs a concrete adapter. Development and release
Cranelift both return 42 on the callback example. The session test
changes only the address to introduce a growing cycle and checks
recovery with fresh verification in both runners.

Ran perf/session.py with --edit-generic-body --functions 128 --samples 15
twice per binary in baseline, candidate, candidate, baseline order.
Medians over 30 warm edits per runner per version, milliseconds.
Growth sums both targets. Every edit returned the updated literal.

| Runner | First result at f554fe295 | First result now | Growth before | Growth now |
| --- | ---: | ---: | ---: | ---: |
| AOT | 56.70 | 47.46 | 6.655 | 0.129 |
| Jitter | 60.29 | 55.61 | 6.849 | 0.142 |

The baseline rebuilt the graph for production and reused it for tests.
Both targets reused it on every warm candidate edit. First result
timings had outliers above 200 ms in both versions. This workload
isolates literal edits in generic bodies. It does not measure changing
calls or types. The cold small Core check executed 655,826,727
instructions versus 655,859,480.

### M3-10 · Share dependency traversal and bound generic growth work

Core used to search for a return path from each expanding parameter edge.
A component now labels all edges in one pass. Scanning the original flow
list afterward preserves the first diagnostic. Revision hashing consumes
each component in dependency order and reuses its scratch vectors. Typing
and Core still build their own dependency graphs and decide what a cycle
means independently.

For an isolated measurement, compile both versions of growing_edge with
rustc -O. Supply the edges (i-1, i, true) for i from 1 to n-1 in order,
passing the slice through std::hint::black_box. Time seven calls per
version per size, including adjacency construction. Both report no cycle.

| Parameters | Previous median (ms) | Shared traversal (ms) |
| ---: | ---: | ---: |
| 1,000 | 2.247 | 0.045 |
| 2,000 | 10.622 | 0.152 |
| 4,000 | 42.019 | 0.178 |
| 8,000 | 158.908 | 0.390 |

This synthetic chain exercises a worst case. Other builds were active on
the host. The cold small Core check executed 655,409,055 instructions
versus 655,826,727, down 0.06%. No whole-program latency claim.

### M3-11 · Reuse the declaration index in revision tracking

Compared 3dddfde43 with this change. On the resident AOT workload in
perf/session.py, 1,000 functions, one worker, enable Callgrind immediately
before the second request (leaf 10001 to 10002) and dump after completion.
Both runs reported the new literal.

| Instructions | Before | After | Change |
| --- | ---: | ---: | ---: |
| Identities::extend | 9,578,862 | 5,808,312 | −39.4% |
| Revisions::new | 15,790,715 | 15,468,026 | −2.0% |
| proverb_types::run | 88,259,918 | 84,286,722 | −4.5% |
| Driver dump | 231,944,056 | 227,258,287 | −2.0% |

These inclusive counts overlap. One dump per binary. The cold litmus
typing measurement with one worker moved from 2,621,640,424 to
2,592,560,745 instructions, down 1.1%. Valgrind reported brk growth
warnings on both versions. The small Core check executed 655,405,092
instructions versus 655,409,055.

### M3-12 · Skip configuration traversal of ordinary declarations

Measured the selector with the previous ordinal counter, switching
between forced traversal and the shortcut on one optimized binary.
10,000 ordinary functions, parsed once, clone before timing. Medians
of 20 calls each after two warmups under concurrent builds.

| Source | Full walk | Skip ordinary syntax |
| --- | ---: | ---: |
| Ordinary file | 4.143 ms | 2.478 ms |
| With one trailing test | 4.078 ms | 2.604 ms |

Compared the same selector variants on 2,019 inputs under litmus,
litmus-packages and the type UI suite, each with test enabled and
disabled. All 4,038 comparisons agreed on tree elements, diagnostics,
comments and ordinals. The separate shared declaration iterator has
nested-scope coverage.

With both changes, the 1,000-function warm AOT edit from M3-11 used
220,682,908 driver instructions versus 227,258,287 on f3b812db9,
down 2.9%. One Callgrind dump per version, with brk growth warnings.
The cold small Core check used 655,390,452 versus 655,405,092.

### M3-13 · Share frozen library signatures

Same single-worker 1,000-function warm leaf edit as M3-12. One
Callgrind dump for each version, including the brk growth warnings on
both. Counts include callees, so the rows overlap.

| Instructions | 44159e0c8 | Shared signatures | Change |
| --- | ---: | ---: | ---: |
| Signature collection | 27,399,838 | 17,814,126 | −35.0% |
| Typing | 84,084,949 | 74,440,402 | −11.5% |
| Whole driver | 220,682,908 | 205,722,888 | −6.8% |

The old function vector clone alone used 6,320,992 instructions. Sharing
also avoids dropping the copies. The cold litmus package typing pass
used 2,501,789,312 versus 2,497,778,788 instructions (+0.16%). This
workload includes diagnostics. The small cold Core check used
655,387,423 versus 655,390,452.

For M3-11 through M3-13 together, ran `perf/session.py --functions
10000 --samples 10` with two workers in baseline, candidate, candidate,
baseline order. Each run used both modes. Each row gives medians for
20 warm edits per version in ms. Stage times sum the two targets
within each request before taking the median.

| Mode | Metric | 3dddfde43 | M3-13 |
| --- | --- | ---: | ---: |
| AOT | Load modules | 19.45 | 11.19 |
| AOT | Typing | 232.31 | 247.09 |
| AOT | First result | 402.97 | 413.63 |
| Jitter | Load modules | 19.46 | 11.45 |
| Jitter | Typing | 251.81 | 248.36 |
| Jitter | First result | 416.25 | 405.91 |

Loading improved consistently. First-result timings moved in opposite
directions. Even the two baseline Jitter runs differed by 49 ms in
their medians, so this does not establish an overall latency gain.

Repeated with one worker and only the M3-13 change, candidate first and
last. AOT went from 301.96 to 306.21 ms and Jitter from 300.07 to
325.68 ms (+8.5%). Treat that Jitter slowdown as open. The driver's
largest observed peak across the warm Jitter requests fell from 391,040
to 378,780 KiB. Counts for a single 10,000-function AOT edit under
Callgrind (same brk warning) fell from 1,342,079,906 to 1,325,425,520
overall, 656,917,757 to 645,960,765 for typing, and 163,887,718 to
153,963,693 for signature collection. The savings from sharing library
rows are roughly fixed as the client grows. Two workers cost more than
one here. Measure dispatch overhead separately from signature reuse.

Follow-up on the one-worker Jitter result above. Kept both 10k drivers
resident in separate packages with separate stores and sysroots. Used
the same session.py workload, alternating which version received each
edit first. Waited for completion before starting the other request.
Across 50 warm pairs, each version won 25. First-result medians were
302.89 and 300.31 ms, with a median paired difference of −0.49 ms.
Typing medians were 140.62 and 141.42 ms. Median driver high-water
marks were 386,368 and 372,776 KiB. The earlier 8.5% slowdown did
not reproduce. Neither run establishes a latency gain at this size.

The paired procedure is now available via `perf/session.py --baseline`.
A separate 20-pair run at 10,000 functions with one worker measured
median paired differences of +11.46 ms for AOT and +5.53 ms for Jitter
(8 of 20 faster in each mode). First-result medians were 298.40 vs
322.67 ms AOT and 327.08 vs 330.47 ms Jitter. Retain both results
when evaluating scheduling changes. All 84 reports including warmups
gave the expected edited values and execution mode.

### M3-14 · Replay validated exports at dispatch

Measured against the M3-13 release driver using `perf/session.py
--baseline`, 10,000 functions, 20 alternating pairs per mode and worker
count. Changed one literal per edit. Both versions produced the requested
results using the requested execution mode. Each time is in milliseconds.
The difference column takes a median after subtracting within each pair.

| Workers | Mode | Before | After | Paired difference | Faster pairs |
| ---: | --- | ---: | ---: | ---: | ---: |
| 2 | AOT | 402.37 | 305.13 | −70.89 | 18/20 |
| 2 | Jitter | 404.76 | 289.80 | −129.86 | 20/20 |
| 1 | AOT | 304.59 | 307.63 | −0.67 | 10/20 |
| 1 | Jitter | 309.17 | 316.89 | −1.82 | 10/20 |

Two-worker typing fell from 238.46 to 139.58 ms for AOT and 246.99
to 135.75 ms for Jitter. AOT p95 rose from 449.69 to 507.30 ms with
two workers. The small sample cannot establish a tail improvement.
The one-worker comparison was inconclusive. This change saves queue
traffic. It still visits the declaration list and validates content
and dependencies on every live hit.

The opposite workload, now reproducible with `--edit-many --functions
1000 --samples 10`, changed 998 bodies per edit with two workers.
Median AOT time went from 151.48 to 152.72 ms and Jitter from 152.58
to 152.05 ms. The paired differences were −1.36 and −4.52 ms.
Both versions saw large outliers. All 100 warm pairs across the three
experiments had identical counts for body reuse, typed exports, logical
admission, finite instantiation and priority dispatch. All 212 results
including warmups matched the expected value and execution mode.

The small cold Core check used 655,412,717 instructions versus
655,387,423 (+0.004%).

### M2-04 · Reclaim the dynamic priority index

Measured the scheduler alone against 572a62248 with optimized Rust.
One worker, 200,000 jobs in total, eight launch interests just beyond
the last job. Use the little-endian job number in the first eight
identity bytes and zero for the rest. With N initial jobs, publishing i
adds i + N while that index is below 200,000. Each worker returns its
input through `black_box`. Check every publication against its position.
Medians of twelve fresh processes per version in alternating ABBA order.
Peak RSS is Linux VmHWM, elapsed time includes process startup.

| Initial jobs | Before KiB | After KiB | Before ms | After ms |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 21,168 | 1,274 | 47.56 | 19.40 |
| 64 | 21,060 | 1,326 | 50.84 | 23.93 |
| 200,000 | 18,736 | 18,756 | 33.76 | 33.41 |

The first prototype stored full keys to remove every dispatched job
immediately. That added roughly 6 MiB to the wide case. Batch reclamation
keeps the compact lane and link arrays and their peak capacity. It reduces
growth during discovery. The wide case still requires the initial index.

Compared 256 serial discovery traces with 2,048 jobs each, changing
subscriptions during publication, varying the number of initial jobs
from 1 to 65 and using repeated keys. Both versions chose the same order
for all 524,288 dispatches. Each job's identity was read at most once.

The small cold Core check used 655,412,017 instructions compared with
655,412,717 at 572a62248.

### M4-13 · Validate declaration spelling under the file signature

Compared with 8b2c366c3 using release drivers and separate prepared
sysroots. One warm 10,000-function AOT edit under Callgrind with one
worker went from 1,315,716,494 to 1,207,387,183 driver instructions
(−8.2%). Inclusive typing went from 635,687,533 to 528,378,220 (−16.9%).
Both runs reported a brk growth warning. Measurement began after the
first report. This excludes guest instructions.

Used `perf/session.py --baseline` with 20 alternating pairs of warm
literal edits per mode and worker count. Milliseconds to first result.
Paired differences subtract the baseline within each pair before taking
the median. Typing sums both targets. Both versions rebuilt one export
in each target on each edit, reusing 9,998 and 10,000 respectively.

| Workers | Mode | Before | After | Paired difference | Faster pairs | Paired typing difference |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 2 | AOT | 284.07 | 275.36 | −7.52 | 13/20 | −15.67 |
| 2 | Jitter | 275.99 | 262.65 | −11.78 | 17/20 | −17.83 |
| 1 | AOT | 282.18 | 271.42 | −10.55 | 12/20 | −19.80 |
| 1 | Jitter | 313.02 | 292.95 | −21.11 | 15/20 | −24.28 |

The snapshots account for 357,788 and 357,997 bytes of source in the
two targets. Driver peak RSS also includes transient work and allocator
overhead. The median paired high-water change was +288 KiB and +664 KiB
for AOT with two and one workers, +5,552 KiB and +14,172 KiB for Jitter.
The one-worker Jitter candidate plateaued at 376 MiB after six edits.
The extra source alone does not explain that difference. Each comparison
used a single pair of processes across all edits.

With `--edit-many --functions 1000 --samples 10 --jobs 2`, 998 exports
per target rebuilt on each edit. The paired difference was −4.47 ms
for AOT (7/10 faster) and +0.40 ms for Jitter (4/10 faster). Typing
changed by −4.24 and +1.50 ms respectively.

The small cold Core check used 655,407,131 instructions compared with
655,412,017 at 8b2c366c3.

### M4-14 · Keep independent typed exports across a term store reset

Use `perf/session.py --edit-mixed --functions 18 --samples 70` with
and without `--verify-incremental`. The verified run reached the store
depth limit at sample 55 in both execution modes on this machine. The
ordinary run did not. The limit counts layers, not requests.

On 36771b75a that literal edit rebuilt all 17 production and 19 test
exports. With the source records retained each target rebuilt one.
Both AOT and Jitter still elaborated and checked all 36 bodies and
readmitted both logical environments at the reset. All 284 requests
gave the expected result and the verified and ordinary runs agreed
on typed export counts at every step. The harness checks the literal
edit invariant independently of when a store happens to roll over.

Small cold Core used 655,407,140 instructions during the typing suite
and 656,042,577 on an isolated repeat (+0.10% against 655,407,131).
The concurrent check took 236.69 ms and the isolated one 99.76 ms,
compared with 99.11 ms before. This workload never resets a session.

### M3-15 and M3-16 · Build declaration indices once

Measured one warm literal edit per release driver with 10,000 functions
and a single AOT worker. Callgrind began collecting after the first
report. Each run emitted a brk growth warning. Inclusive instructions
overlap between columns.

| Revision | Driver | Typing | Signature collection | Signature shard lookup |
| --- | ---: | ---: | ---: | ---: |
| 5c5321430 | 1,208,231,049 | 528,757,588 | 153,945,994 | 87,084,599 |
| 576149fcf | 1,204,130,698 | 526,116,414 | 153,809,843 | 86,901,820 |
| c3607ee02 | 1,185,603,015 | 506,259,297 | 134,039,243 | 71,880,254 |

The shared lazy indices saved 0.34% in the driver. Across both changes
collection fell 12.9%, typing 4.3% and driver work 1.9%. Each file
still decodes its function signatures on a portable hit. The combined
cold small Core run used 655,400,330 instructions compared with
656,042,577 at 5c5321430. It ran concurrently with other tests.

Short paired runs used 12 alternating warm edits per mode. With two
workers M3-15 alone changed first-result latency by +18.72 ms AOT and
+3.36 ms Jitter. With one worker the changes were +1.49 and +15.06 ms.
M3-16 alone measured −14.14 and −37.41 ms with two workers, +6.10
and +12.15 ms with one. The M3-16 runs overlapped compilation of the
elaboration tests. These differences are too noisy to add together.

Compared c3607ee02 directly with 5c5321430 after builds and tests
finished. Used `perf/session.py --baseline` and separate prepared
sysroots. Each row covers 24 alternating warm pairs of one-literal edits.
First-result times are medians in ms. Differences take the median after
subtracting within a pair. Peak RSS is the driver high-water mark in KiB
for a single pair of processes across all edits.

| Workers | Mode | Before | After | Paired difference | Faster | Typing difference | Peak RSS difference |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | AOT | 277.62 | 269.89 | −4.03 | 17/24 | −5.65 | −1,848 |
| 2 | Jitter | 256.92 | 266.39 | +8.96 | 7/24 | −0.74 | +492 |
| 1 | AOT | 306.79 | 314.14 | +8.28 | 9/24 | −0.87 | −988 |
| 1 | Jitter | 296.17 | 316.89 | +17.92 | 7/24 | +4.61 | −3,116 |

Both builds reused 9,998 production and 10,000 test exports on each
warm edit. One-worker Jitter regressed by 6% of the original median.
Resolution (+1.98 ms), typing (+4.61 ms) and Core (+2.18 ms) all rose.
These individual medians do not sum to the median across whole requests.

Repeated the one-worker comparison in three fresh process pairs with
the launch order reversed and 12 warm samples per mode. Expressed as
new minus old, Jitter paired medians were −8.51, +3.01 and −15.72 ms.
AOT measured −18.96, −1.46 and −9.66 ms. Across the 60 one-worker
pairs in each mode, Jitter won 31 (median −1.77 ms) and AOT 33
(median −5.41 ms). The initial slowdown did not reproduce consistently.
The launch orders have unequal sample counts and each session shares
allocator and cache state. Treat the latency result as inconclusive.

### M4-15 · Retain decoded file signatures

Compared with the c3607ee02 driver used at 838448968. One AOT worker,
10,000 functions and the same one-literal workload as M3-16. Start
Callgrind just before sending the measured request in a fresh session
after one or two earlier requests. Each run emitted a brk growth warning.
Counts are inclusive and the columns overlap.

| Edit | Version | Driver | Typing | Signature collection |
| --- | --- | ---: | ---: | ---: |
| First | Before | 1,185,603,015 | 506,259,297 | 134,039,243 |
| First | After | 1,203,212,680 | 523,067,823 | 149,739,709 |
| Second | Before | 1,189,161,348 | 508,487,559 | 135,112,601 |
| Second | After | 1,132,105,224 | 451,672,087 | 76,998,950 |

The first edit after an empty store decodes and retains the portable
entry (+1.5% driver instructions). The second avoids decoding (−43.0%
signature collection, −11.2% typing and −4.8% driver instructions).
The session still copies each retained shard to merge its types and
local indices. Changes in numbering can require portable decoding again.

Used `perf/session.py --baseline` with separate sysroots. Each row
covers 18 alternating warm pairs including the first edit. Times are
milliseconds to the first result. Differences subtract within each pair
before taking the median. Peak RSS counts the driver's high-water mark
in KiB across one pair of processes for each row.

| Workers | Mode | Before | After | Paired difference | Faster | Typing difference | Peak RSS difference |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | AOT | 287.84 | 291.48 | −9.11 | 10/18 | −6.70 | +6,332 |
| 2 | Jitter | 269.49 | 270.28 | +3.10 | 9/18 | −6.19 | +9,422 |
| 1 | AOT | 275.16 | 291.03 | +9.31 | 5/18 | −1.13 | +9,876 |
| 1 | Jitter | 279.48 | 289.89 | −6.51 | 10/18 | −5.51 | +2,400 |

Both targets hit the decoded cache on every edit after the first.
For 998 changes in 1,000 functions with two workers, the paired
difference over ten edits was −4.06 ms AOT and −0.92 ms Jitter.
The improvement in instruction counts has a measurable memory cost.
First-result latency shows no consistent improvement.

Cold small Core used 655,411,184 instructions against 655,400,330 (+0.002%).

### M1-928 and M1-929 · Search by predicate shape

Compared 2c284e0ab with the release Jitter driver containing dd5b35f67
and f3720cc15. Ran Callgrind once per executable on
`check --loose main.prvb --timings` with a populated sysroot and
`RAYON_NUM_THREADS=1`. The file imported `std::logical::PartialEquiv`
and contained 30 declarations like the following with distinct names.

```prvb
#[derive(Model, PartialEq)] #[model(derive(PartialEquiv))]
struct Bits0 { enabled: bool, count: u32 }
```

Whole-command instructions went from 2,779,662,421 to 2,778,367,156
(−0.05%). Both builds checked all 30 records. On a separate single
predicate, only the new build accepted the explicit rewrite under both
names. Without a rewrite the new build reported P0312 for both names.

The small single-thread Core benchmark at 7c0642f12 used 655,424,009
instructions versus 655,411,184 (+0.002%). Check time was 118.81 ms
versus 94.64 ms. A repeat after the other jobs finished took 95.23 ms.
These runs give no evidence of a sustained speedup.

### M5-13 · Retain the checked function directory for erasure

Compared 30be9f752 and 22d01a688 using release Jitter drivers. The new
directory uses the existing hashbrown 0.17.2 package directly with default
features disabled. Rows store positions only. The extra live memory stays
with the link snapshot. A name mismatch after reordering can require a
second directory during the repair.

Callgrind on the third request to a single-worker test session, editing
one literal in 10,000 functions, counted 8,908,909 → 25,949 instructions
inclusive in `PendingRevision::erase_with_library` for the production and
test targets together. Whole-driver instructions went from 1,131,769,188
to 1,123,414,245 (−0.74%). Both targets lowered one instance each. These
numbers exclude the earlier checks from the erasure figure. Cold erasure
still lowers the complete root set.

The small single-thread Core check went from 655,424,009 to 655,412,582
instructions (−0.002%). The corresponding single erasure timing went
from 3.19 to 3.52 ms. In a separate paired fresh-process run of
`perf/session.py --fresh --jobs 1 --functions 2000 --samples 10` the
median summed erasure times fell from 19.86 to 17.54 ms for AOT and
19.82 to 16.98 ms for Jitter.

Warm paired runs used `perf/session.py` with 10,000 functions and a
populated sysroot per version. Skip the initial request and sum
`test-erase` across targets. Deltas are median paired differences.
Positive first-result deltas mean the candidate was slower.

| Workers | Pairs | Runner | Erase before ms | After ms | First result Δ ms | Peak RSS Δ KiB |
|---|---|---|---:|---:|---:|---:|
| 2 | 16 | AOT | 2.93 | 0.09 | +6.02 | +1,536 |
| 2 | 16 | Jitter | 2.85 | 0.09 | +2.48 | +518 |
| 1 | 24 | AOT | 3.18 | 0.09 | +0.79 | +976 |
| 1 | 24 | Jitter | 2.92 | 0.09 | −3.37 | −1,184 |
| 2 | 24 | AOT | 2.87 | 0.09 | −7.38 | +5,816 |
| 2 | 24 | Jitter | 3.12 | 0.09 | +2.19 | +760 |

Erasure consistently takes less time on the edit. First-result latency
varies in both directions. The initial version and 35 mixed edits at
128 functions passed differential verification in both modes.

### M6-08 · Defer implicit operand types to first localization

In 17b2dde21 qualification still visits each selected body and checks
layouts and callback linkage before launch. It remembers slot use and
the presence of implicit types. The first request for a body with such
types makes another operand pass. The C layout walk also uses the shared
visitor, avoiding a temporary vector per statement.

A local optimized Rust probe counted system allocator calls during
`UnitCatalog::select` after verification and preparation. Its 10,000
internal callers each use an immediate function address to call the
same u32 identity indirectly. All 10,001 functions qualified in both
versions. Allocation calls fell from 50,044 to 10,043 and requested
bytes from 4,734,256 to 2,574,216. In a separate run packing every
unit, the demand phase added 20,000 calls relative to baseline. Total
calls through packing fell from 260,091 to 240,090. The concatenated
788,805 packed bytes compared equal. The small cold benchmark recorded
655,397,478 instructions against 655,412,582 previously (−0.002%).

Without allocation instrumentation the same selection took median
8.10 → 6.45 ms of process CPU time over 40 alternating pairs (Linux
`clock()`, paired median −1.71 ms). That isolates catalog construction.

For end-to-end measurements use `perf/session.py --functions 1030
--untaken 1024 --callbacks --fresh` with the two Jitter-enabled release
drivers and matching sysroots. Jitter resolved 9 of 1,039 eligible
functions. Two workers, alternating versions within each pair. The
second run swapped the baseline and candidate arguments. Deltas below
always mean new minus old, paired medians in ms.

| Pairs | AOT first result | Jitter first result | Jitter preparation |
|---:|---:|---:|---:|
| 10 | −62.78 | +63.27 | +4.29 |
| 16 | −38.36 | +43.22 | +4.22 |

The unpinned Jitter slowdown warrants follow-up. Repeating the Jitter
workload with fixed CPU affinity gave +7.98 ms to first result and
−0.36 ms preparation on CPU 3 (one worker, 24 pairs), then −9.45 ms
and +0.05 ms on CPUs 2 and 3 (two workers, 28 pairs). Peak driver
memory changed by −178 and −174 KiB respectively. These runs establish
a selection allocation saving. End-to-end performance remains uncertain.
The 128-callback incremental workload passed all 18 AOT and Jitter
requests with differential checking.

### M3-17 · Share the callable namespace in Core

Measured 72cf83132 against 4cfcf76ed on the c0036c21c parent before
the RFC 0080 step 8 refresh. Small Core instructions rose from
655,397,478 to 656,128,652 (+0.11%). With 10,000 functions, two workers
and 14 live edits per mode, median total chapter13-check across both
targets went from 18.41 to 16.84 ms for AOT and 20.04 to 17.13 ms for
Jitter. Paired median first-result deltas were +8.12 and −0.40 ms.
The check stage improved, with no consistent end-to-end gain.
All 72 differential requests on 128 functions with mixed edits passed.
The parent subsequently removed trusted and record signatures, so
these measurements describe the earlier four-source namespace only.

### M1-937 · Cold tuple comparison search

Compared 2db3b6789 and 7c4ae8d66 with the release Jitter-enabled driver
on the same checkout. Use a separate empty PROVERB_SYSROOT directory per
binary and run `proverb check --loose --threads 1 --timings main.prvb`
on `fn main() -> u32 {42}`. A cold check took 90.24 s before and 34.28 s
after. The std-load portion accounted for 90.11 s and 34.07 s. This is
one pair on a shared four-core host during other builds. On seven more
runs per binary, alternating order with the same populated directories,
median total time was 158 and 113 ms. Warm samples ranged from 92 to
296 ms and 97 to 172 ms respectively. Treat warm results as inconclusive.

The small Core control in perf/log.jsonl checks 8,913 statements in
14,133,412 bytes on both revisions. Single-thread instructions stayed
effectively flat (630,617,822 to 630,616,635), as expected for a change
in proof construction. Reported RSS went from 61,276 to 61,572 KiB.
This control excludes elaboration and cannot establish package speed.

### M1-946 · Keep proof head reduction in the term store

Compared 5f2d58b8a with the same driver after switching head reduction,
single-definition unfolding and readback to the existing interned lowering
path. Reproduce with the M1-937 command and source. Run the two release
drivers concurrently with one worker each and distinct empty sysroots.
Both checks succeeded. One paired sample on the same host gave these
process measurements (CPU includes user and system time).

| Driver | Cold check | std-load | CPU | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Parent | 26.747 s | 26.682 s | 26.948 s | 724,308 KiB |
| Interned | 23.875 s | 23.809 s | 24.089 s | 724,416 KiB |

The 10.7% wall time reduction was concentrated in standard library
construction. This sample says little about edits with a warm sysroot.

The release small Core control checked the same 8,913 statements in
14,133,412 bytes. Single-worker instructions went from 630,616,808 to
630,490,230 (−0.02%). The first binary was the prebuilt parent xtask
with unchanged Core. The second was rebuilt at 2bb3dfb6c. Only the
small workload was measured for this control.

### M6-10 · Reuse the blank worker in test sessions

Compare release drivers ce9ef47e3 and b3a335819 with Jitter enabled and
a populated sysroot on the same four-core host. Run
`python3 perf/session.py NEW --baseline OLD --functions 18 --samples 100 --jobs 2 --edit-mixed`.
The harness alternates revisions across binaries, checks each report and
excludes the initial request from the result latency distribution.

| Mode | Old median | New median | Old p95 | New p95 | Median paired difference | New faster |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AOT | 36.28 ms | 36.17 ms | 58.47 ms | 58.11 ms | −0.11 ms | 54/100 |
| Jitter | 39.53 ms | 22.16 ms | 59.59 ms | 38.14 ms | −16.92 ms | 99/100 |

Median Jitter preparation fell from 18.80 to 3.43 ms. The new process
started one factory on request zero. Every subsequent image forked from
that blank worker. It stays resident until the session ends. These times
exclude cold startup and apply to this small test workload.

In a preliminary 20-pair run Jitter medians were 38.38 and 22.32 ms but
p95 rose from 52.06 to 61.03 ms. The larger sample did not reproduce the
tail increase. Part of the AOT control overlapped the end of a separate
six-edit differential run. That run used the same options on the new
driver with `--verify-incremental` and no baseline. Both execution modes
passed the replay checks and reported 100, 101, 100, 100, 102, 103, 103.

### M5-14 · Generic library calls across production and test targets

Compare the b03c2bc54 release driver with the same driver after switching
the library instance map to full instance keys. In a library package use
the following source and send one run line to `proverb test --session
--timings --verify-incremental -j 2`. Repeat with `--release`.

```proverb
fn present() -> bool { Some(42u32).is_some() }
#[test] fn report() -> Result<(), u32> {
    if present() { Err(42u32) } else { Err(1u32) }
}
```

| Profile | Production lowered | Test reused before → after | Test lowered before → after |
| --- | ---: | ---: | ---: |
| Development | 562 | 558 → 560 | 10 → 8 |
| Release | 560 | 558 → 559 | 5 → 4 |

The same counts held under Jitter with an object timing record for the
generic call. All reports carried 42. Replacing the body with `true`
left the AOT controls at eight and four test lowerings respectively.
These counts measure avoided work at the second target only. Both
targets still link and verify the full program.

### M5-15 · Size of selected test closures

Use a release Jitter-enabled driver with a populated sysroot. Run
`python3 perf/session.py DRIVER --jobs 2 --verify-incremental` with
each set of options below. The initial revision counts as a request.
The function counts refer to the test target. The production target
is checked separately.

| Options | Requests per mode | Full link | Selected closure | Resolved by Jitter |
| --- | ---: | ---: | ---: | ---: |
| `--functions 18 --samples 5 --edit-mixed` | 6 | 582 | 12 | 9 |
| `--functions 128 --samples 2 --untaken 30 --callbacks` | 3 | 692 | 45 | 9 |

All 18 requests across AOT and Jitter matched the expected reports.
For every request the independent projection produced the same packed
units and relocated initializer definitions as selection from the full
link. The projected closure includes calls on untaken branches. Jitter
only resolved nine units even with those extra callbacks. These counts
measure possible reductions in work. Verification still performs full
erasure plus an additional projection, and adds no artifact hits to
the live tables.

### M5-16 · Verify runtime bodies after a signature edit

Compared with 5046263d7 in release sessions with two jobs and
`--verify-incremental`. Each compiler ran an initial request and
five edits with each of AOT and Jitter. All 48 reports across both
workloads and compilers matched. Count checks separately for the
production and test targets.

- In the 18-function signature probe, generate 16 unchanged functions
  returning their ordinal as u32. Alternate the last helper between
  `leaf(_x:u32)` and `leaf(_x:bool)`, returning 10000 plus the revision
  number as u32. The report returns Err of leaf applied to 42u32 or true.
  Each edit retained 579 of 582 test body checks, up from zero. The
  production target retained zero of 575 in both builds. Its direct
  publication releases the prior image and cannot compare full links.
- With `perf/session.py --functions 18 --samples 5 --edit-generic-edge`,
  both compilers retained 576 of 577 production and 582 of 583 test
  checks on every edit.

The signature probe measures invalidation. Concurrent tests and fresh
differential checks make these runs unsuitable for latency comparisons.
Full links still validate the complete type table and initializers.

### M5-17 · Direct publication after a signature edit

Repeated the M5-16 signature probe with the new
`perf/session.py --edit-signature --functions 18 --samples 5 --jobs 2 --verify-incremental`
against release build 603621bcd and the candidate. All 24 reports matched.
The initial request is excluded from the counts below. Each of the five
edits in AOT and Jitter gave the same counts.

| Target | Bodies | Rechecked before | Rechecked after |
| --- | ---: | ---: | ---: |
| Production | 575 | 575 | 1 |
| Test | 582 | 3 | 3 |

Both targets still relink and compare the full set of slots. The old
linked image lives through publication for this comparison and is released
with the revision unless a reader still holds it. This probe checks work
counts under differential verification with concurrent builds. It does
not estimate normal edit latency.

### M5-18 · Reuse relocated instructions during signature rediscovery

Repeated the M5-17 probe with the same flags against its recorded
9dfed49ea results. All 12 candidate reports matched. Every warm edit in
both AOT and Jitter gave these counts.

| Target | Relocated before | Relocated after | Reverified before and after |
| --- | ---: | ---: | ---: |
| Production | 575 | 1 | 1 |
| Test | 582 | 2 | 3 |

The live collector still copies retained instructions, rebuilds discovery
and compares the import maps. The counts describe instruction relocation
only. An unrelated array whose type slot shifts requires relocation even
though its local body stays unchanged. A separate regression compares
that edit and its revert with a fresh link.

After the tests finished, a separate release run without
`--verify-incremental` used 30 warm edits per mode, 18 functions and
two jobs. All 62 reports including the two initial requests matched.
Median and p95 report latency were 61.50 and 94.41 ms in AOT and
44.49 and 59.88 ms in Jitter. These are candidate timings only.

### M5-19 · Patch parameter changes that preserve discovery

Compared with 27a5b3a4d using release builds with Jitter. The
`perf/session.py --edit-signature --functions 18 --samples 5 --jobs 2 --verify-incremental`
probe matched all 12 reports against fresh compilation. On every edit,
production and test targets both reused the checked type table and
rechecked the foreign interface. The report bridge index survived.
The test publication copied two functions instead of 582 and checked
two bodies instead of three. Production checked one body throughout.
The shifted-array regression forces a full link in both directions.

The initial implementation cloned the relocation map even on a literal
edit. In two mixed probes, Jitter's median combined erasure time grew
by roughly 0.02 ms. The final version borrows unchanged maps.

Alternated the baseline and candidate with `--baseline`, 18 functions,
two jobs and 100 warm edits per mode, without differential verification.
All 808 reports matched including cold requests. Times are milliseconds.

| Workload | Mode | Median before → after | p95 before → after | Paired median change | Faster edits |
| --- | --- | --- | --- | ---: | ---: |
| `--edit-signature` | AOT | 60.51 → 51.42 | 82.88 → 91.76 | −7.64 | 79 |
| `--edit-signature` | Jitter | 39.30 → 31.72 | 58.62 → 55.83 | −7.48 | 87 |
| `--edit-mixed` | AOT | 36.44 → 36.53 | 54.78 → 65.53 | +0.32 | 43 |
| `--edit-mixed` | Jitter | 21.80 → 22.83 | 43.47 → 40.52 | +0.70 | 42 |

Median combined test-erase time on signature edits fell from 8.96 to
2.50 ms in AOT and 8.33 to 2.29 ms in Jitter. For mixed edits it rose
from 0.061 to 0.070 ms and 0.064 to 0.073 ms respectively. That small
increase only accounts for part of the observed mixed slowdown. AOT
p95 increased in both workloads. Track both in future session runs.

### M2-05 · Cold runtime verification and fixed-size jobs

A discarded prototype kept the production image for comparison with
the test target. With one helper it reused 559 of 566 body checks. With
1,000 helpers it reused 1,558 of 1,565. For ten one-worker
`test --timings --verify-incremental -- --list` requests per size, median
fresh serial interface validation took 0.132 and 0.323 ms respectively.
Comparison and publication took 0.204 and 0.410 ms even after fresh
verification had warmed the inputs. The comparison also extended the
production image lifetime. Keep fresh one-shot verification.

The fixed-size scheduler used by verification and emission now avoids
per-item synchronization on serial runs and only publishes errors from
parallel verification. The normal ordered result vector remains for
parallel code generation.

The two M2-05 rows in `perf/backends.jsonl` use 100 functions, one
worker and three runs for each profile and backend. The before binary
was the retained release xtask from earlier in this branch. It uses
the original per-item locks. The recorded commit field describes the
checkout at measurement time, not that binary's exact build revision.
The after binary was rebuilt with the driver and Jitter feature set.
Median backend preparation including runtime verification, publication
and binding across 18 samples was 0.262 ms before and 0.261 ms after.
Overall median total time was 169.86 and 169.31 ms. Individual backend
medians varied in both directions. This does not establish a speedup.
A separate 32-function three-worker run compiled and linked all six
backend/profile combinations.

### M1-950 · Runtime calls in logic

The two M1-950 records in `perf/log.jsonl` use the small generated
Core workload. One-worker checking took 106.32 and 102.94 ms. The
first ran during a Rust build. The workload starts after typing. These
rows cannot measure the new diagnostic.

The package generator attempted 200 copies and ran out of disk during
generation. For a smaller measurement, lay out one copy of the current
1,956 litmus files in the same package structure. Run each release
xtask with `bench-one <package> types 1` and again with 0 workers
(automatic). Alternate which binary runs first across six pairs per
configuration. All runs report 849 errors on this mixed corpus.

| Workers | Earlier median (ms) | Current median (ms) | Change |
|---|---:|---:|---:|
| One | 7432.54 | 7756.09 | +4.35% |
| Automatic | 2547.74 | 2560.05 | +0.48% |

The retained binary was built around b9712b914, before the parent refresh.
The new one includes 4c4460d98. The commit fields in the Core records name
the working tree at measurement time. Timing varied considerably, including
a 7.19–9.51 second range for the earlier serial runs. The six pairs cannot
separate this patch from the parent changes or establish a consistent speedup.

For a second signal, run Callgrind on `c0/perm_charter` (91 files)
with the measured-stage collection filter and `types 1 once`. Counts were
6,513,552,868 and 6,459,724,829 instructions (−0.83%). This subset
changed from 29 to 26 errors. Both runs reported the Valgrind brk limit
warning and completed. These are diagnostic workload measurements, not
a substitute for the CI Core gate.

### M2-06 · Filtered requests with unchanged input

Compared the release Jitter driver from before the routing change with
the new driver, alternating which ran first. Both used the same sysroot.
Use `perf/session.py --unchanged --functions 3000 --samples 40` with
both paths and two workers. Median time to the report, excluding the
cold request, went from 76.36 to 76.85 ms for AOT and 83.16 to 85.73 ms
for Jitter. The candidate was faster in 16 and 20 pairs respectively.
A preliminary 16-pair run gave 89.69 to 90.52 ms and 83.83 to 86.94 ms.
There is no demonstrated latency improvement.

The driver built the identity index once per cold filtered test target
and zero times on repeat requests in both modes. A single-worker
Callgrind dump for the second AOT request with 1,000 functions went
from 161,329,285 to 160,748,239 instructions (−0.36%). Both runs
reported the brk limit warning. The measured change is in session
orchestration outside the standalone Core benchmark. The differential
control used 18 functions and four repeat samples in each mode.

### M4-17 · Retain signatures on first collection

Compare c0f1aeca2 with the live signature change. One-worker AOT
Callgrind dumps cover a 1,000-function filtered test request and its
first unchanged repeat. Use separate prepared sysroots, start counting
after session startup and an empty package request, then dump after each
request. Both runs printed a brk limit warning.

| Request | Before | After | Driver instruction change |
|---|---:|---:|---:|
| First populated request | 1,093,482,044 | 1,094,170,544 | +0.06% |
| First repeat | 160,856,854 | 154,933,599 | −3.68% |

In `perf/session.py --functions 1000 --unchanged --samples 6`, production
and test signature hits on sample 1 changed from [0, 0] to [1, 1] in
both AOT and Jitter. Sample 2 already hit in both versions. Median
latencies over six repeat requests went from 34.25 to 36.91 ms for
AOT and 35.97 to 36.13 ms for Jitter. The first Jitter repeat alone took
74.23 and 237.44 ms. These timings do not establish a latency gain.
Both modes also passed 70 mixed edits plus the initial request with
18 functions and differential checking.

The two `bench --record --only small` controls use generated Core and
do not exercise file signatures. Single-worker checks went from 112.01
to 116.01 ms and automatic checks from 77.18 to 97.16 ms. The second
run overlapped profiling. Repeating just `bench-one` on that same file
with six alternating pairs in isolation gave medians of 94.22 to
90.87 ms single-worker and 70.16 to 71.70 ms automatic.

### M6-12 · Packed IR after a native miss

For an unchanged caller of an edited leaf, the packed hit leaves one
bound slot (the edited leaf) in the new table. A later pack from source
still binds the caller to the current arena. In the separate case where
the old arena has expired, a packed hit leaves the new table empty.
The tests compare the header and the body digest and retry with a valid
record after rejecting a stale body with the same header.

The two small generated Core controls recorded 102.33 to 95.81 ms on
one worker and 74.12 to 72.72 ms with automatic parallelism. These
controls do not exercise Jitter. The evidence for this change is the
number of bound slots, with no claim about elapsed time.

### M1-955, default arguments in destructor heads

Compared the release typer at 34bf593e2 with the omission check. A
single-threaded probe resolved and checked 200 declarations of the form
`struct W0<T = u32> { x:T } impl<X> Drop for W0<X> { fn drop(&mut self){} }`
with distinct names. Callgrind counted 1,602,282,144 and 1,601,426,888
instructions across the complete probe (−0.05%). Output was identical.

The recorded small Core controls ran alongside a release rebuild and
the Lean comparison. Serial time moved from 379.93 to 98.02 ms and
automatic from 130.03 to 227.62 ms. The controls bypass the typer and
the competing processes make these times unsuitable for measuring this
change.

### M4-18, admission after an opaque edit

Against bbff610dc, a single-worker release probe starts a Core session
with the prelude and 1,000 Boolean definitions. The first is opaque.
Its value alternates between true and false. Each later definition
refers to the first. Time only `Session::check`, excluding construction.
Run old, new, new, old four times, with a cold request followed by 23
edits per process. The median across 184 warm requests per build fell
from 37.045 to 9.614 ms. The old path checked all 1,000 definitions per
edit. The new one checked one and retained 999 plus the prelude.
The ordinary small Core controls were 96.61 to 92.40 ms serial and
75.00 to 72.23 ms automatic. These controls have no live edits.

This workload measures the cost of discarding valid admissions. It
still scans the suffix, compares definitions and reconstructs the
environment. It does not measure source compilation or test latency.

### M4-19, one snapshot of logical definitions

Repeating the M4-18 experiment against c7b279856 with the same 184
warm edits per build, median admission fell from 9.387 to 3.000 ms.
Both retained 1,330 definitions including the prelude and checked one.
The remaining work includes comparing the client definitions and
rebuilding the kernel environment. Small generated Core controls moved
from 102.84 to 88.33 ms serial and 69.86 to 74.69 ms automatic. They do
not use live admission.

### M1-957–959, proof graphs and search through cc51da827

Compared a426ed871 with the integrated release build. Use a single
named variable x in a telescope containing x. At each depth construct
one application of the previous term to itself. Check that lowering
yields the same graph starting at bound variable zero. Time ten calls
to lower_id at each depth and take the median per-call time across
eight processes per build (four old/new/new/old blocks).

| Depth | Before (µs) | Integrated (µs) |
| --- | ---: | ---: |
| 14 | 1,023 | 1.23 |
| 15 | 2,165 | 0.92 |
| 16 | 3,813 | 0.96 |
| 17 | 8,258 | 1.07 |
| 18 | 17,415 | 1.04 |

The graph has depth + 1 nodes. This isolates the pathological cost of
revisiting each occurrence in the expanded tree. It does not estimate
typical compiler performance. Small Core controls during other builds
moved from 93.60 to 94.96 ms serial and 103.22 to 79.10 ms automatic.

### M2-07, direct calls in filtered live requests

Ran the release driver before and after the change with
`perf/session.py --functions 134 --untaken 128 --callbacks --samples 6`.
In both AOT and Jitter the first request dispatched 12 priority jobs
including three erasures, up from eight including two. The next request
had three priority jobs instead of two, with no priority erasure in
either version. Two edits per mode also passed with
`--verify-incremental` on the candidate.

Median warm report latency moved from 41.13 to 43.28 ms for AOT
(+5.2%) and 30.59 to 26.93 ms for Jitter. A further 40 candidate
samples measured 46.02 and 28.04 ms respectively. These sequential
runs have no paired baseline and the first Jitter run had a 142 ms
outlier. Treat the AOT increase as a signal to remeasure. This shows
a change in dispatch order without establishing a latency win.
The small Core control, outside the scheduling path, went from 98.19
to 90.31 ms serial and 71.30 to 70.24 ms automatic.

Follow-up against 67321dce9 with alternating requests. Sharing a
sysroot rebuilt the library when changing drivers. The first 60 pairs
favored the candidate by 3.15 ms AOT and 0.40 ms Jitter, but several
first requests took 15–17 seconds. Giving each driver its own sysroot
and warming both reduced first requests to 201–231 ms. Exclude first
requests and use the separate warmed directories for comparisons.

| Mode | Pairs | Parent median ms | Candidate median ms | Median paired change ms | Candidate faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| AOT | 60 | 42.38 | 42.46 | +0.35 | 26 |
| Jitter | 60 | 24.74 | 25.13 | +0.58 | 23 |
| AOT | 120 | 43.32 | 43.01 | +0.14 | 58 |
| Jitter | 120 | 25.19 | 25.59 | +0.46 | 56 |

The initial AOT increase did not reproduce. Neither mode showed a
consistent improvement. Use `--baseline` and `--baseline-sysroot`
with the same callback workload. Compare the second and later runs.

### Frozen pipeline gate at 9d2a98758

Linux x86-64, release, LLVM 19, two workers. Reproduce with
`python3 perf/scale.py /path/to/proverb` and the matching sysroot.
Each row has one cold request and ten warm leaf edits. Report times
are in milliseconds. The nearest-rank p95 here is the slowest edit.
Peak driver RSS includes the cold request.

| Functions | Mode | Cold | Warm median | Warm p95 | Peak KiB |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | AOT | 250.30 | 39.86 | 54.65 | 131756 |
| 100 | Jitter | 294.02 | 48.11 | 938.65 | 132944 |
| 1,000 | AOT | 333.49 | 60.05 | 74.99 | 152428 |
| 1,000 | Jitter | 307.29 | 39.54 | 226.57 | 152728 |
| 10,000 | AOT | 1639.82 | 267.86 | 944.84 | 359280 |
| 10,000 | Jitter | 1834.61 | 232.64 | 607.84 | 361624 |

All 60 edits rechecked one client body and lowered one instance in
each of the two targets. The counts hold while time and RSS still grow.
Parsing the changed file, validating the complete namespace, comparing
declaration inputs and publishing the runnable image still touch data
that grows with the program. The high tails warrant repeated samples
before making latency claims. These sizes compare workloads on one build.

For the grouped proof annotation fix, the small Core control before was
124.46 ms serial and 104.73 ms automatic. During parallel integration
tests these rose to 396.43 and 123.61 ms. Repeating alone produced 91.33
and 67.75 ms. The slowdown did not reproduce. These controls exercise
Core directly and do not measure the typing change. See perf/log.jsonl
for the individual runs.

### Integration repeat at 242f2e0f8

Same scaling command with the compiler from 30746f398, including main
through 92df34365, and its matching foundation and std. All 60 edits
again checked one body and lowered one instance per target.

| Functions | Mode | Cold ms | Warm median ms | Warm p95 ms | Peak KiB |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | AOT | 746.55 | 45.12 | 62.40 | 131176 |
| 100 | Jitter | 252.98 | 27.22 | 32.25 | 132484 |
| 1,000 | AOT | 311.15 | 66.86 | 573.39 | 151824 |
| 1,000 | Jitter | 317.73 | 40.94 | 49.74 | 152520 |
| 10,000 | AOT | 2146.17 | 264.27 | 1373.60 | 357912 |
| 10,000 | Jitter | 1760.80 | 234.82 | 583.88 | 358872 |

To investigate the increase in small AOT times, alternate requests with
`perf/session.py`, using `--baseline` for 9d2a98758 and a separate
`--baseline-sysroot`. Over 25 edits at 1,000 functions the median paired
increases were 1.19 ms AOT and 1.33 ms Jitter on baseline medians of
58.10 and 43.88 ms. At 100 functions they were 2.15 and 1.57 ms on
46.44 and 27.98 ms. Reversing the binaries over 50 edits at 100
functions gave increases of 2.39 ms AOT and 0.03 ms Jitter on 43.84
and 26.40 ms. The Jitter increase did not reproduce.

A 100-edit repeat at 100 functions measured +1.40 ms AOT on 42.64 ms
(+3.3%) and +0.18 ms Jitter on 23.94 ms (+0.8%) by paired medians.
The largest AOT stage increases by paired median were test linking
(0.275 ms), Chapter 13 checking (0.128 ms) and resolution (0.079 ms).
Stage medians do not add up to the median total. There is a small AOT
cost across runs, with the 5% threshold exceeded only in the 50-edit
repeat. This comparison includes upstream changes to the compiler
and library. It cannot attribute the difference to a single patch.

### PR 273 integration with d86e2f62c

The expanded logical receiver checks made a call repeatedly rebuild the
declarations of every implementation of a trait. One copy of the gate
package took about 7.8 s at 86b941cab. A single copy reached Charter
directly over 15,000 times and expanded Fungible indirectly over 2,000
times in profiling runs. Sharing only the directly requested traits
left the indirect cost in place.

Keep a checked declaration closure per high fan-out trait in the
package's existing query cache. Replay its declaration reads for each
body. Each call still checks its arguments, scope, indices and selected
evidence. The coherence check still sees every candidate. A candidate
index is used only when all heads have nominal receivers.

Release xtask, one thread, same generated input, base then branch.
A single pass of the full 20-copy types workload took 13,988 ms and
7,407 ms, with peak RSS 1,252,468 and 1,265,544 KiB. Other local checks
ran concurrently. On just c0, Callgrind counted 2,715,328,342 and
2,030,967,980 instructions (−25.2%). The mixed corpus includes negative
programs. The branch reported 869 errors on c0 before and after this
optimization, compared with 856 on main. The full runs reported 17,460
on the branch and 17,200 on main. These timings do not measure leaf edits.
The small Core check is recorded separately in perf/log.jsonl.

### M7 — live declaration reuse

Compared 5cf62d1d5 and df575460f on Linux x86-64, release, LLVM 19.
Run `perf/session.py CANDIDATE --baseline BASE --baseline-sysroot BASE_ROOT
--functions N --samples 10 --jobs 2 --check-leaf` with PROVERB_SYSROOT
set to the candidate's matching prebuilt standard library. Alternate
request order, separate artifact stores. Cold means a new process and
empty target cache. Each cell shows base → M7. Report times in ms,
nearest-rank p95 (the maximum of ten edits), peak driver RSS in KiB.

| Functions | Mode | Cold | Warm median | Warm p95 | Peak RSS |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | AOT | 426.20 → 345.98 | 45.62 → 38.75 | 53.39 → 62.97 | 131284 → 136988 |
| 100 | Jitter | 432.39 → 231.63 | 30.71 → 24.15 | 48.91 → 49.16 | 131780 → 137952 |
| 1,000 | AOT | 334.81 → 347.26 | 69.00 → 52.56 | 79.77 → 92.39 | 151688 → 158856 |
| 1,000 | Jitter | 308.13 → 306.49 | 50.06 → 35.92 | 127.55 → 84.98 | 153284 → 159848 |
| 10,000 | AOT | 2258.34 → 2255.10 | 296.65 → 205.58 | 430.04 → 357.27 | 358140 → 389908 |
| 10,000 | Jitter | 1782.21 → 1466.38 | 252.18 → 177.55 | 291.18 → 316.22 | 363232 → 383212 |

All 60 warm edits passed the M7 gate in both the paired run and the
standalone scale run. Each target reused resolution and declarations and
rebuilt one typed export, elaboration, checked body and erased instance.
All 70 mixed edits per mode with 18 functions and `--verify-incremental`
matched fresh checking. An earlier run with a shared sysroot repeatedly
rebuilt the library on compiler swaps. Its cold times and memory figures
are excluded.

At 10,000 functions the median combined resolution time fell from 25.52
to 0.78 ms for AOT and 23.83 to 0.73 ms for Jitter. Type checking fell
from 121.65 to 58.25 ms and 112.54 to 57.30 ms. Whole-file input and
selection still run. Replay still visits every body. The Chapter 13
frontend took 50.10 and 51.91 ms, including work on unchanged declarations.
Stage times can overlap. The small pre-generated Core control measured
115.19 → 101.28 ms serial and 86.72 → 87.77 ms automatic, with serial
instructions up 0.09%. It does not exercise this frontend change.

A repeat with 30 edits at 10,000 functions checked the noisy tails
and the higher memory footprint. AOT median was 280.62 → 196.74 ms
(p95 370.35 → 225.46), Jitter 264.92 → 176.17 ms (p95 295.89 → 219.09).
M7 won 30/30 and 29/30 pairs respectively. Short-run tails vary.

Peak RSS rose again, AOT 361920 → 385572 KiB, Jitter 364072 → 386140 KiB.
This cost is visible on the cold request (+32052 and +34460 KiB), when
the two targets first retain their resolution, identity, signature and
revision tables. From edit 10 to 30 the M7 peaks grew by 1056 and
1832 KiB. This is consistent with one retained snapshot per target.
Sharing the common parts of those tables across targets is still open.

### Sparse runtime revisions after M7

Compared 7e2396439 with 283d6a671 plus the additional test and counter
checks through f584e0b48. Release, Jitter enabled, two workers, same host,
separate sysroots. Ran `perf/session.py --check-leaf --baseline ...`
for ten alternating pairs after a cold request. Values in each cell
are M7 → candidate. The cold number is one observation.

| Functions | Mode | Cold ms | Median ms | p95 ms | Peak KiB |
|---:|---|---:|---:|---:|---:|
| 100 | AOT | 721.66 → 221.87 | 38.61 → 34.39 | 57.91 → 46.85 | 137644 → 138536 |
| 100 | Jitter | 359.19 → 216.78 | 25.25 → 16.53 | 102.68 → 42.59 | 138536 → 139096 |
| 1000 | AOT | 363.63 → 335.65 | 46.34 → 33.97 | 56.99 → 71.95 | 159332 → 159556 |
| 1000 | Jitter | 302.96 → 387.62 | 30.72 → 17.82 | 33.21 → 44.61 | 160384 → 160956 |
| 10000 | AOT | 1937.29 → 1461.95 | 184.47 → 56.09 | 258.64 → 111.57 | 383832 → 380424 |
| 10000 | Jitter | 1364.70 → 1740.25 | 172.89 → 37.25 | 479.54 → 71.97 | 387896 → 379948 |

At 10,000 the candidate won 10/10 pairs in each mode. The Jitter cold
request was slower at 1,000 and 10,000. Tails at 1,000 worsened in both
modes. With ten observations these are noisy. A separate `perf/scale.py`
run reported medians of 55.44 and 34.07 ms at 10,000 and passed the
work counts at all three sizes. A deliberately inflated typed visit count
failed the check. Also ran 70 mixed edits per mode both normally and
with fresh comparison. Every request returned its expected value.

Median Jitter time summed across targets for each stage at 10,000 fell
from 54.45 to 0.43 ms in typing, 51.72 to 0.26 ms in elaboration and
12.83 to 6.05 ms loading modules. The 100-function candidate spent
0.14 ms loading modules and 0.24 ms typing. At 10,000 selected source
keys still took 1.41 ms, resolution 0.74 ms and test erasure 1.22 ms.
These individual medians do not add up to wall time. Source scans,
flat tree copies, scheduling, reclamation and runner costs remain.
A length-changing edit can reuse syntax but still rebuilds semantics.

The small cold control used the M7 and sparse admission xtask binaries
before the final driver changes. Single-worker Chapter 13 check time
was 98.35 → 89.60 ms, default workers 95.37 → 82.48 ms.
Default-worker erase rose from 2.82 to 2.97 ms. These wall times are
separate from the CI instruction gate.

### M12–M13 — selected roots and moved positions

Release with Jitter, two workers, separate warmed sysroots on the same
machine. Compared #322 at 2f794362e with 4b6136aa5, alternating which
compiler ran first. Every edit checked the returned value. The table
shows #322 → candidate. Cold is one observation per session. Warm is
the median time to the report. Fixed edits have 20 pairs per cell.
Moving edits have six, so their p95 is the maximum.

| Edit | Functions | Mode | Cold ms | Warm ms | p95 ms | Peak KiB |
|---|---:|---|---:|---:|---:|---:|
| Fixed | 100 | AOT | 247 → 305 | 32.76 → 32.28 | 38.92 → 37.38 | 138248 → 127560 |
| Fixed | 100 | Jitter | 211 → 229 | 17.44 → 17.32 | 21.31 → 26.61 | 139044 → 128556 |
| Fixed | 1000 | AOT | 758 → 306 | 34.41 → 33.16 | 40.63 → 35.78 | 159784 → 149076 |
| Fixed | 1000 | Jitter | 327 → 699 | 19.51 → 15.76 | 22.32 → 21.06 | 160812 → 149400 |
| Fixed | 10000 | AOT | 1972 → 1606 | 61.75 → 46.28 | 78.23 → 70.95 | 379860 → 359504 |
| Fixed | 10000 | Jitter | 1523 → 1948 | 41.30 → 22.06 | 70.07 → 43.64 | 381368 → 356772 |
| Moving | 100 | AOT | 216 → 223 | 43.77 → 38.89 | 53.54 → 47.59 | 145576 → 130424 |
| Moving | 100 | Jitter | 508 → 296 | 33.36 → 29.87 | 39.36 → 48.32 | 146240 → 131220 |
| Moving | 1000 | AOT | 299 → 334 | 75.00 → 48.51 | 269.29 → 51.12 | 174268 → 154736 |
| Moving | 1000 | Jitter | 298 → 328 | 65.59 → 32.50 | 75.75 → 37.45 | 179940 → 156260 |
| Moving | 10000 | AOT | 2695 → 1675 | 768.63 → 243.31 | 915.06 → 321.14 | 469796 → 405924 |
| Moving | 10000 | Jitter | 2098 → 2709 | 556.54 → 221.26 | 614.04 → 425.72 | 533212 → 409288 |

At 10,000 functions both fixed-width modes won 18/20 pairs. Jitter's
100 → 10,000 gap fell from 23.86 to 4.74 ms. AOT's gap fell from 28.99
to 14.00 ms. Jitter cold time grew in this sample. At 10,000 the
standalone scale run gave 18.92 ms median Jitter and 51.33 ms AOT,
with p95 of 22.08 and 238.75 ms. Separate stage medians do not sum to
report time. Jitter's module loading, selected source key and resolution
took 0.79, 0.73 and 0.51 ms at 10,000. Typing, elaboration and Core
checking took 0.39, 0.26 and 0.88 ms. AOT linking alone took 18.78 ms.

For moving edits the first function's literal changes width so every
later position moves. Both modes won 6/6 pairs at 10,000. Jitter still
spent 98.95 ms in typing, including signature work and validating every
retained export, 32.86 ms resolving, 8.53 ms loading modules and 22.51 ms
preparing execution. Elaboration took 0.27 ms. Each target visited one
typing job. This path is linear in the number of declarations.

The fixed and moving gates passed on all candidate rows and caught
artificially inflated job counts. Also ran 70 mixed edits per mode with
and without fresh comparison and six moving edits per mode with fresh
comparison. Fresh comparison bypasses several reuse paths. The ordinary
runs exercise reuse against the expected execution result.

In the small cold control the Chapter 13 checker took 102.57 → 99.01 ms
with one worker and 78.98 → 74.46 ms with default workers. Erasure took
3.61 → 3.56 and 2.81 → 2.08 ms respectively. These wall times do not
measure the CI instruction budget.

### M14 — shared syntax layouts across width edits

Release builds with Jitter, two workers, separate warmed sysroots on
one machine. Compared #326 at 876f23bfe with f1bd85044. Ten warm edit
pairs per size per mode, alternating the first compiler. Times are
milliseconds from sending a request until the filtered test's report.
The report code must equal the current literal. Cold is one opening
request, and p95 is the maximum of ten edits. Range is a separate run
on the candidate, sending the same edits in memory.

| Functions | Path | Fixed median | Moving median | Range median | Moving p95 | Moving cold | Moving peak KiB |
|---:|---|---:|---:|---:|---:|---:|---:|
| 100 | aot | 32.88 → 31.67 | 37.39 → 30.68 | 33.14 | 49.93 → 50.47 | 302 → 228 | 131172 → 128388 |
| 100 | jitter | 16.26 → 19.10 | 26.56 → 20.33 | 13.89 | 41.56 → 53.27 | 675 → 254 | 132912 → 129032 |
| 1000 | aot | 30.33 → 31.35 | 48.68 → 31.39 | 31.39 | 67.33 → 40.02 | 299 → 289 | 156004 → 148784 |
| 1000 | jitter | 15.60 → 15.96 | 32.96 → 16.44 | 15.27 | 47.52 → 20.59 | 292 → 469 | 157768 → 149068 |
| 10000 | aot | 37.45 → 38.82 | 167.35 → 42.37 | 39.78 | 287.62 → 183.36 | 1893 → 1277 | 405424 → 356116 |
| 10000 | jitter | 20.71 → 19.92 | 155.02 → 19.62 | 19.65 | 393.48 → 39.43 | 1688 → 1877 | 409876 → 355940 |

The candidate won all ten moving pairs per mode at 10,000 functions.
Jitter resolution across production and test took 26.13 → 0.65 ms
and the selected runner key took 0.68 → 0.05 ms. Signature movement
was outside the typecheck timer in this comparison. The repeat below
records it separately. The fixed-width comparison was mixed, including
16.26 → 19.10 ms on Jitter at 100 functions and 37.45 → 38.82 ms on
AOT at 10,000. Jitter cold start was slower at 1,000 and 10,000.
The large moving AOT sample includes a 183 ms outlier.

A second run at d5654275f used 30 warm requests per cell without
a baseline process. The two latency columns show median / p95.
Stage medians are for the moving workload, summed across targets
within a request. The last column includes module loading, resolution,
signature position updates, typing, the selected source key, Chapter 13
frontend and Chapter 13 checking. It excludes other driver work,
storage, code generation, linking and execution.

| Functions | Path | Fixed | Moving | Resolve | Signature positions | Typecheck | Selected stages |
|---:|---|---:|---:|---:|---:|---:|---:|
| 100 | aot | 32.93 / 89.02 | 35.58 / 78.63 | 0.03 | 0.02 | 0.35 | 1.71 |
| 100 | jitter | 16.09 / 19.39 | 17.25 / 23.59 | 0.02 | 0.02 | 0.29 | 1.52 |
| 1000 | aot | 33.83 / 41.41 | 31.91 / 36.59 | 0.07 | 0.07 | 0.25 | 1.43 |
| 1000 | jitter | 16.84 / 162.07 | 15.58 / 26.40 | 0.07 | 0.07 | 0.24 | 1.36 |
| 10000 | aot | 41.86 / 55.46 | 41.99 / 56.61 | 0.61 | 0.50 | 0.38 | 3.10 |
| 10000 | jitter | 19.61 / 23.20 | 21.10 / 29.07 | 0.60 | 0.49 | 0.36 | 3.09 |

Both edit shapes required one body job per target and one rehashed
source group. The new moving gate rejects the previous compiler.
Each of 27 mutations increasing a visit, group or admission count also
failed. Separately, both modes passed 70 mixed edits and eight moving
edits each via disk and byte ranges with fresh comparison enabled.
Comparison mode bypasses some reuse. Ordinary runs checked each
program result with reuse enabled.

The moving case changes the width of an integer in the first function
of a function-only module. The remaining growth includes updating
absolute name and signature spans, copying and comparing source bytes,
and folding group digests. AOT also links a runner. Edits changing
bindings or syntax shape and files with other declaration kinds can
require broader work.

The full package generator exhausted local space. The small control
recorded one-worker Chapter 13 time 187.50 → 220.98 ms and default-worker
179.42 → 118.58 ms with other compilation active. These samples do not
establish an instruction-count change.

### M15 — structural function body edits

Compared M14 at `124cd79d5` with M15 at `2bb435f59` on the same four-core
host after the builds and tests finished. Release binaries with Jitter,
separate sysroots and stores, ten alternating warm pairs per size and mode.
Run `python3 perf/session.py CANDIDATE --edit-body --baseline BASE --baseline-sysroot BASE_ROOT --functions N --samples 10 --jobs 2`.
The first function alternates between two calls with different behavior,
adding or removing a binding and a conditional. Every run checks the result.

Times in ms from request to first report. Stage columns are candidate
medians of the sum across production and test targets. Load includes
module discovery and parsing. Positions is `resident-signature-positions`.
Core is `chapter13-check`. With ten warm observations p95 is the maximum.
Outliers are included.

| Functions | Mode | M14 median | M15 median | M15 p95 | Load | Resolve | Positions | Typecheck | Core |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | aot | 45.92 | 31.36 | 242.04 | 0.10 | 0.07 | 0.03 | 0.29 | 0.99 |
| 100 | jitter | 27.47 | 14.40 | 24.28 | 0.08 | 0.06 | 0.02 | 0.24 | 0.85 |
| 1000 | aot | 86.81 | 31.18 | 35.42 | 0.20 | 0.09 | 0.07 | 0.30 | 1.03 |
| 1000 | jitter | 80.05 | 19.07 | 269.23 | 0.22 | 0.12 | 0.08 | 0.32 | 1.03 |
| 10000 | aot | 662.04 | 46.50 | 54.65 | 1.61 | 0.38 | 0.47 | 0.48 | 1.18 |
| 10000 | jitter | 582.58 | 22.50 | 57.14 | 1.58 | 0.32 | 0.47 | 0.41 | 1.04 |

At 10,000 functions the candidate was faster on all ten pairs in each mode.
Every warm structural edit scheduled one body for typing, elaboration and
admission in each target, erased one instance and rehashed one source
group. The gate caught a provisional implementation that checked one body
but scheduled 99 and 101 after a branch edit. It also rejected all 27
mutations increasing a gated work count. Separate 10,000-function fixed
and moving integer gates passed. Eight range edits in each mode also
passed with fresh comparison enabled, which bypasses some reuse.

Work still grows with the file. The driver copies syntax and source,
builds address tables, translates absolute spans and folds group hashes.
The reverse lookup for decoding calls is now shared with the retained
signature table. Reapplying proofs still visits retained substitutions.
The stage medians do not account for all end-to-end growth. Measure
allocation, destruction, runtime preparation and time between stages
before attributing the rest. A mixed file or method edit can still use
ordinary replay. These timings are for a function-only file.

The small pre-generated Core control recorded 111.46 → 92.08 ms for one
worker and 82.61 → 69.12 ms for the default worker count. The intermediate
runs overlapped competing compilation or tests, including the run labeled
“release builds finished” during which a further rebuild started. The last
isolated control is used above. These wall times do not establish an
instruction-count improvement. Disk capacity limited the control to small.

### M16 — method edits in mixed files

Compared M15 at `072050a23` with M16 at `1c87765d7`. Release builds with
Jitter, separate stores and sysroots, ten warm pairs per mode and size
after the builds and tests finished. Run
`python3 perf/session.py CANDIDATE --edit-method --baseline BASE --baseline-sysroot BASE_ROOT --functions N --samples 10 --jobs 2`.
The first method alternates callees and introduces or removes a binding
and conditional. The call goes through a second method in the same impl.
The file includes a struct, an enum and free functions. Every request
checks the runtime result. Times in ms from request to first report.
Stage medians sum both targets per sample. Positions measures
`resident-signature-positions`. With ten samples p95 is the maximum.

| Functions | Mode | M15 median | M16 median | M16 p95 | Load | Resolve | Positions | Typecheck | Core |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | aot | 46.67 | 31.34 | 42.45 | 0.09 | 0.08 | 0.03 | 0.33 | 1.15 |
| 100 | jitter | 36.06 | 18.25 | 205.56 | 0.10 | 0.07 | 0.03 | 0.30 | 1.16 |
| 1000 | aot | 93.54 | 37.29 | 170.95 | 0.21 | 0.10 | 0.08 | 0.38 | 1.17 |
| 1000 | jitter | 74.95 | 16.25 | 32.20 | 0.20 | 0.10 | 0.08 | 0.34 | 0.98 |
| 10000 | aot | 634.18 | 44.23 | 71.99 | 1.86 | 0.34 | 0.59 | 0.51 | 1.19 |
| 10000 | jitter | 634.62 | 24.39 | 65.86 | 1.82 | 0.28 | 0.61 | 0.49 | 1.22 |

At 10,000 functions M16 was faster on all ten pairs in both modes. Each
warm request visited one body per target in typing, elaboration and Core
and rebuilt one erased instance per target. The same work gates passed
for byte-range input at 127 functions, where the extra top-level items
cross the selection group boundary. Separate verification runs compared
with fresh checking. M15 failed the new gate at module reuse.

The single-file cost still grows. With Jitter, loading rose from 0.10 to
1.82 ms and position projection from 0.03 to 0.61 ms. The file index skips
unrelated files, but an early edit still moves later signatures. Packed
syntax copies, module discovery and byte comparisons remain. These stage
medians do not account for the entire wall-time difference. Measure
allocation, cleanup and uninstrumented intervals before attributing it.
At 100 functions the Jitter candidate won 7 of 10 pairs with a 206 ms
outlier. This sample is too small for a stable tail-latency estimate.

The small pre-generated Core control recorded 100.72 → 94.38 ms for one
worker and 76.24 → 77.28 ms at the default worker count. This control
bypasses the changed frontend. Disk space limited it to the small case.

### M17 — shared body regions and on-demand declaration positions

Compared M16 at `7828c1008` with M17 at `53c9aad4a` using the M16
method workload and command above. Ten alternating warm pairs per size
and mode, release with Jitter and separate stores and sysroots. Times in
ms to first report. Columns after p95 are candidate stage medians summed
over the two targets per request. With ten samples p95 is the maximum.

| Functions | Mode | M16 median | M17 median | M17 p95 | Load | Resolve | Positions | Typecheck | Core |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | aot | 30.59 | 29.88 | 77.66 | 0.10 | 0.08 | 0.02 | 0.34 | 1.03 |
| 100 | jitter | 15.91 | 21.25 | 42.78 | 0.10 | 0.08 | 0.02 | 0.33 | 1.16 |
| 1000 | aot | 34.52 | 31.82 | 52.64 | 0.27 | 0.09 | 0.02 | 0.39 | 1.12 |
| 1000 | jitter | 17.74 | 19.67 | 37.09 | 0.28 | 0.10 | 0.02 | 0.48 | 1.25 |
| 10000 | aot | 40.78 | 37.40 | 50.75 | 1.94 | 0.16 | 0.02 | 0.41 | 1.08 |
| 10000 | jitter | 21.57 | 19.43 | 42.77 | 1.90 | 0.16 | 0.02 | 0.47 | 1.00 |

At 10,000 functions the candidate won 9 of 10 AOT pairs and all 10
Jitter pairs. The initial Jitter medians at 100 and 1,000 functions
were slower. Repeating 100 functions with 30 pairs gave 21.08 → 19.81 ms
for Jitter and 34.84 → 34.68 ms for AOT. Small-size results are noisy.

For Jitter the signature position stage previously took 0.03, 0.11
and 0.52 ms. It now takes about 0.02 ms at each size. Both targets
passed the method work budgets across all three sizes. At 10,000
functions the first warm edit translated one function header per target
and one or two names, keeping one replacement region and no packed copy.

A separate ten-sample M17 run with `--ranges` at 100 and 10,000 functions
gave Jitter medians of 18.11 and 21.65 ms. Module loading still grew from
0.09 to 2.12 ms. Range input still constructs contiguous text. Source
copies, byte comparisons, selection, comments, data declarations and
default sites can still depend on file size. Module discovery can depend
on package size. The region index depends on distinct edited declarations.

The small pre-generated Core control recorded 98.55 → 90.75 ms with
one worker and 98.48 → 75.72 ms with the default worker count. This
control bypasses the changed frontend. Disk space limited it to small.

### M18 — source revisions and module loading

Compared M17 `969386ab1` with M18 `712d2fec8` on the same machine.
Release builds with Jitter, separate stores and sysroots, ten alternating
warm pairs per mode and size after builds and tests. Run
`python3 perf/session.py CANDIDATE --edit-method --ranges --baseline BASE --baseline-sysroot BASE_ROOT --functions N --samples 10 --jobs 2`.
Repeat with `--edit-body` and `--edit-width`. Load is the median of the sum
of both targets' load-modules times per request. Result is median wall
time to first report. Times are in ms. Faster counts paired wall-time
wins. Bytes is the largest replacement source allocation, excluding
metadata. Every request checked guest results and every warm candidate
passed the incremental work budgets.

| Edit | Functions | Mode | M17 load | M18 load | M17 result | M18 result | M18 faster | Bytes |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| method | 100 | aot | 0.091 | 0.070 | 32.32 | 32.45 | 5/10 | 84 |
| method | 100 | jitter | 0.093 | 0.066 | 16.76 | 16.53 | 5/10 | 84 |
| method | 1,000 | aot | 0.262 | 0.075 | 32.84 | 32.72 | 6/10 | 84 |
| method | 1,000 | jitter | 0.302 | 0.076 | 17.41 | 17.60 | 4/10 | 84 |
| method | 10,000 | aot | 1.989 | 0.093 | 41.06 | 40.13 | 7/10 | 84 |
| method | 10,000 | jitter | 2.012 | 0.080 | 21.14 | 19.23 | 6/10 | 84 |
| body | 100 | aot | 0.089 | 0.081 | 34.53 | 32.91 | 5/10 | 79 |
| body | 100 | jitter | 0.093 | 0.067 | 16.03 | 16.62 | 3/10 | 79 |
| body | 10,000 | aot | 2.164 | 0.098 | 47.82 | 38.99 | 8/10 | 79 |
| body | 10,000 | jitter | 1.966 | 0.124 | 19.96 | 17.77 | 7/10 | 79 |
| width | 100 | aot | 0.067 | 0.062 | 33.15 | 30.90 | 7/10 | 31 |
| width | 100 | jitter | 0.066 | 0.062 | 16.32 | 17.30 | 3/10 | 31 |
| width | 10,000 | aot | 0.275 | 0.076 | 41.22 | 40.45 | 5/10 | 31 |
| width | 10,000 | jitter | 0.246 | 0.072 | 16.24 | 15.86 | 6/10 | 31 |

The initial M18 Jitter run still took 1.67 ms to load the 10,000-function
method case. Selection inspected a flat slice of the previous function
body and packed its entire tree. A regression test failed on the second
edit. Walking that block directly brought the median to 0.080 ms.
Neither target materialized a contiguous source string in these runs.
The small time differences and ten pairs give limited evidence for
end-to-end speedups. At 100 functions some Jitter medians were slower.

Remaining costs include discovery across modules, comments, duplicate
declaration ordinals, selected group digests and the number of different
functions edited. Plain disk requests still read source. From 100 to
10,000 functions in the Jitter method case, type checking rose from 0.28
to 0.42 ms and Jitter preparation from 3.51 to 4.30 ms. These measurements
leave part of the wall time unattributed. AOT still has a larger slope.

Disk space limited the pre-generated Core control to small. The one-worker
and default times were 111.69 and 93.50 ms before, 105.59 and 87.78 ms
at the intermediate measurement and 92.96 and 79.78 ms after. This control
bypasses the changed frontend.

### M19 — Gravel and wall time from edit to result

Release driver with Jitter, two jobs, one method edit per request. For p100,
p1000 and p10000 run the following with N set to the function count. Use
the same binary and sysroot for both arms and separate cache directories.
The harness alternates order and excludes sample zero. For cold use
`--fresh` in place of `--ranges`, N=100 and five pairs. This restarts the
process with the disk cache retained. For version substitute the M18
binary (f8ca1e282) and its sysroot via `--baseline` and
`--baseline-sysroot`, omit `--baseline-backend lmdb` and run ten pairs
at N=10000. The version comparison includes all driver changes.

```sh
python perf/session.py "$bin" --baseline "$bin" --baseline-backend lmdb \
    --edit-method --ranges --samples 12 --jobs 2 --functions "$N" > rows
python perf/latency.py < rows
```

Medians in ms. The first two columns of times measure receipt of the
result. Delta is the median of paired Gravel minus LMDB times. Remaining
columns measure the Gravel run. Prepare includes lookup, runtime closure
and object generation or Jitter catalog and service. Outside measures
client time through completion less all server phases, including startup
for fresh processes. Cleanup and summary follow the result. Medians
are computed independently and do not sum to the total.

| Run | Mode | LMDB | Gravel | Paired delta | Preflight | Load + check | Prepare | Link or image | Children | Finish + report | Outside |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| p100 | aot | 37.67 | 40.66 | 2.60 | 1.01 | 3.14 | 4.62 | 25.43 | 5.88 | 0.07 | 0.16 |
| p100 | jitter | 17.57 | 14.77 | -2.28 | 0.93 | 2.75 | 1.56 | 3.31 | 5.44 | 0.44 | 0.15 |
| p1000 | aot | 38.18 | 36.26 | -2.89 | 0.96 | 3.29 | 5.09 | 19.84 | 5.81 | 0.07 | 0.18 |
| p1000 | jitter | 22.43 | 18.59 | -2.40 | 1.12 | 3.11 | 1.87 | 3.47 | 8.56 | 0.29 | 0.14 |
| p10000 | aot | 35.40 | 34.11 | -1.10 | 0.57 | 3.22 | 7.30 | 17.07 | 5.56 | 0.06 | 0.13 |
| p10000 | jitter | 17.07 | 14.93 | -1.49 | 0.72 | 3.22 | 1.58 | 2.97 | 5.62 | 0.42 | 0.13 |
| cold | aot | 305.71 | 310.47 | 12.22 | 1.06 | 190.04 | 4.76 | 21.99 | 5.66 | 0.05 | 76.60 |
| cold | jitter | 278.00 | 302.36 | 2.89 | 1.22 | 192.79 | 1.73 | 21.38 | 6.62 | 0.63 | 74.74 |
| version | aot | 49.85 | 41.37 | -2.75 | 0.99 | 3.63 | 9.69 | 20.30 | 5.92 | 0.07 | 0.17 |
| version | jitter | 24.83 | 17.23 | -5.65 | 1.13 | 3.48 | 1.76 | 3.47 | 6.71 | 0.23 | 0.14 |

Warm Jitter used 15 reads (12 hits) and four puts in three batches at
all sizes. Warm AOT used ten reads (eight hits) and three puts in two
batches. At 10k, Jitter read and write work totaled about 1.18 ms and
AOT about 0.75 ms. These are nested worker times and can overlap. Jitter
completed in 15.78 ms and AOT in 35.27 ms. The separate final session
exit took 143 and 132 ms respectively, once per session. That includes
teardown of retained compiler state and WAL shutdown. This does not
establish size independence for exit or for arbitrary edits.

For warm Jitter, split child execution and image setup further before
tuning store routing. For warm AOT, linking is the largest cost. In a
fresh Jitter process 415 reads (408 hits) consumed 25.12 ms of work,
with 192.79 ms in loading and checking and 74.74 ms outside the server
phases. Measure grouped reads across independent compiler requests
and isolate startup before changing shard counts. The fresh measurements
give no evidence of a Gravel speedup. Differences across the two 10k
runs also show why absolute times should stay out of CI gates.

Small generated Core control, one run on each revision with
`xtask bench-run --only small --record`. Single-thread check went from
119.88 to 95.22 ms and default from 82.64 to 80.03 ms. This control
does not exercise either store. No checker speedup is inferred.

### M20 — restart, grouped reads and template lifetime

Use a release Jitter driver from M19 (d1567a78d) and M20, with separate
prepared sysroots and cache directories. Both use Gravel. The harness
alternates order and discards sample zero. Run from the repository root
with PROVERB_SYSROOT set for M20.

```sh
measure_pair() {
    name="$1"
    shift
    python3 perf/session.py "$candidate" --baseline "$baseline" \
        --baseline-sysroot "$old_root" --jobs 2 "$@" > "$name.jsonl"
    python3 perf/latency.py < "$name.jsonl"
}
measure_pair fresh --edit-method --fresh --functions 100 --samples 12
measure_pair same --unchanged --functions 10000 --samples 16
measure_pair changed --edit-method --ranges --functions 10000 --samples 16
measure_pair repeat --edit-method --ranges --functions 10000 --samples 48
measure_pair logic --edit-predicates --functions 201 --samples 12
measure_pair large --edit-method --fresh --functions 1000 --samples 6
```

Medians in ms to first result, paired delta M20 minus M19, and pairs
where M20 finished sooner. Read work includes waits, overlaps other
work and is already in the totals. Batches count calls to get_many per
request. Template hits count requests reusing a complete Jitter image.
Fresh and large restart the process with a populated cache. Other rows
retain a session.

| Workload | Mode | M19 | M20 | Paired delta | Wins | Read work M19 → M20 | Batches | Template hits |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| fresh | aot | 264.48 | 198.37 | -72.31 | 11/12 | 17.52 → 4.65 | 16 | — |
| fresh | jitter | 281.17 | 205.90 | -76.82 | 9/12 | 20.36 → 5.76 | 16 | 0 |
| large | aot | 461.97 | 307.50 | -162.90 | 6/6 | 111.45 → 13.80 | 128 | — |
| large | jitter | 516.80 | 304.73 | -163.27 | 6/6 | 124.17 → 13.84 | 128 | 0 |
| same | aot | 10.90 | 10.74 | +0.05 | 8/16 | 0.00 → 0.00 | 0 | — |
| same | jitter | 11.49 | 3.49 | -8.74 | 16/16 | 0.41 → 0.00 | 0 | 16 |
| logic | aot | 29.94 | 29.88 | +0.31 | 5/12 | 0.30 → 0.29 | 0 | — |
| logic | jitter | 29.95 | 22.21 | -8.47 | 10/12 | 0.55 → 0.25 | 0 | 12 |
| changed | aot | 40.84 | 39.39 | -1.55 | 11/16 | 0.55 → 0.53 | 0 | — |
| changed | jitter | 15.79 | 15.06 | -1.11 | 12/16 | 0.99 → 0.76 | 0 | 0 |
| repeat | aot | 40.26 | 41.37 | -0.06 | 24/48 | 0.51 → 0.55 | 0 | — |
| repeat | jitter | 16.54 | 16.46 | -0.24 | 25/48 | 0.73 → 0.82 | 0 | 0 |

At 100 functions the median fresh Jitter run still read 415 keys.
Batching changed how often the workers exchanged messages. Production
load fell from 95.26 to 23.04 ms. Part of this moved into startup, which
overlaps library loading. Outside time rose from 80.36 to 91.58 ms.
At 1,000 functions there were 4,015 reads and loading and checking the
two targets still cost about 200 ms. Restart remains size dependent.
Measure rehydration of the checked program and cross-target sharing next.

On unchanged reruns the median Jitter request went from nine reads
to zero. Children fell from 4.40 to 1.24 ms and template preparation
was avoided. Proof edits reused the image after checking and publishing
the same runtime program. Changing a method required a new image each
time, even when the call edge returned to a cached object.

The small generated Core control used `xtask bench-run --only small
--record`. The initial after run overlapped stress tests and Clippy
and took 133.44/141.07 ms. The idle rerun took 100.46/82.46 ms versus
100.22/85.35 ms before (one thread/default). After deferring the toolchain probe, the control took 109.71/83.06 ms. All four are recorded.
No checker improvement is inferred.

Before deferring the C toolchain probe the 16-pair method edit cost
an extra 0.96 ms in Jitter and the 48-pair repeat cost an extra 2.35 ms
(paired medians). With the probe deferred, the longer comparison is
essentially even. This measures the combined changes and does not
isolate a causal effect of the probe. Retain the structural work gate
and avoid promises about timing improvements for changed code.

### M21 — production candidates and immutable Jitter bases

Release Jitter builds of M20 (36646f390) and M21 with separate prepared
sysroots and cache directories. Both use Gravel. Set PROVERB_SYSROOT for
the candidate and use the following commands from the root.

```sh
measure_pair() {
    name="$1"
    shift
    python3 perf/session.py "$candidate" --baseline "$baseline" \
        --baseline-sysroot "$old_root" --jobs 2 "$@" > "$name.jsonl"
    python3 perf/latency.py < "$name.jsonl"
}
measure_pair fresh --edit-method --fresh --functions 100 --samples 12
measure_pair same --unchanged --functions 10000 --samples 24
measure_pair warm100 --edit-method --ranges --functions 100 --samples 24
measure_pair changed --edit-method --ranges --functions 10000 --samples 24
measure_pair logic --edit-predicates --functions 201 --samples 12
measure_pair large --edit-method --fresh --functions 1000 --samples 6
measure_pair leaf --check-leaf --functions 10000 --samples 24
```

Client medians to first result in ms, paired delta M21 minus M20 and
number of faster M21 requests. Sample zero warms each private store.
Fresh and large restart the process between requests. Reads count
logical keys, including those in batches. The last column counts
inherited functions from a different revision. A dash means the
request did not attempt a transfer.

| Workload | Mode | M20 | M21 | Paired delta | Wins | Reads M20 → M21 | Inherited functions |
|---|---|---:|---:|---:|---:|---:|---:|
| fresh | aot | 256.82 | 264.84 | +2.20 | 6/12 | 410 → 212 | — |
| fresh | jitter | 253.84 | 248.74 | -6.35 | 7/12 | 415 → 217 | 0 |
| large | aot | 296.23 | 283.43 | -8.92 | 4/6 | 4010 → 2012 | — |
| large | jitter | 295.76 | 281.33 | -10.04 | 3/6 | 4015 → 2017 | 0 |
| warm100 | aot | 30.08 | 30.98 | +0.67 | 7/24 | 10 → 10 | — |
| warm100 | jitter | 13.72 | 7.35 | -7.09 | 23/24 | 15 → 6 | 9 |
| changed | aot | 40.19 | 48.51 | +0.61 | 10/24 | 10 → 10 | — |
| changed | jitter | 14.56 | 7.86 | -6.64 | 22/24 | 15 → 6 | 9 |
| leaf | aot | 39.53 | 38.93 | +0.04 | 12/24 | 8 → 8 | — |
| leaf | jitter | 17.26 | 11.22 | -6.43 | 24/24 | 13 → 5 | 8 |
| same | aot | 11.68 | 12.01 | +0.57 | 10/24 | 0 → 0 | — |
| same | jitter | 3.35 | 3.63 | +0.30 | 11/24 | 0 → 0 | — |
| logic | aot | 29.67 | 29.59 | -0.40 | 7/12 | 4 → 4 | — |
| logic | jitter | 21.63 | 20.15 | -2.85 | 8/12 | 4 → 4 | — |

Warm method edits inherited nine linked functions at both sizes. At
10,000 functions median image preparation fell from 3.01 to 0.03 ms
and child time from 6.20 to 2.90 ms. The first incompatible edit can
still require a new image. Transfer visits installed bindings and selected
data, so its cost can grow with the executed working set. The leaf run
also spends about 5.7 ms loading the two targets without explicit ranges.

Fresh Jitter at 1,000 functions used 64 read batches instead of 128.
Median store read time fell from 12.70 to 7.96 ms. Only three of six
restarts improved. Production and test loading and checking still total
about 165 ms by phase medians. Both targets rebuild their environments
and validate proofs independently. Persisting checked revisions would
require stable term identities and validation of all proof dependencies.

Unchanged Jitter reruns still read zero keys but were 0.30 ms slower
by paired median. AOT method edits also trended slower at both sizes.
The 10,000-function AOT difference between medians was 8.32 ms, with
a paired median of +0.61 ms. No general startup or AOT speedup is established.

The small Core control before and after measured 111.17 and 115.17 ms
on one thread, 90.51 and 84.78 ms with automatic parallelism. An interim
run under load measured 132.31 and 177.08 ms. These controls do not
exercise image transfer or sibling reuse.

### M22 — persistent typed revision snapshots

Release builds of M21 (fbde916cc) and M22 with Jitter, prepared
sysroots and separate Gravel stores. Each pair gets the same edit,
alternating which version runs first. Sample zero populates each store
and is excluded. Fresh, large and huge restart both processes between
requests. Warm100 and changed use explicit edit ranges in live sessions.
Set PROVERB_SYSROOT for the candidate and run from the repository root.

```sh
measure_pair() {
    name="$1"
    shift
    python3 perf/session.py "$candidate" --baseline "$baseline" \
        --baseline-sysroot "$old_root" --jobs 2 "$@" > "$name.jsonl"
    python3 perf/latency.py < "$name.jsonl"
}
measure_pair fresh --edit-method --fresh --functions 100 --samples 10
measure_pair large --edit-method --fresh --functions 1000 --samples 8
measure_pair huge --edit-method --fresh --functions 10000 --samples 4
measure_pair warm100 --edit-method --ranges --functions 100 --samples 16
measure_pair changed --edit-method --ranges --functions 10000 --samples 16
measure_pair repeat1000 --edit-method --fresh --functions 1000 --samples 16
measure_pair repeat10000 --edit-method --fresh --functions 10000 --samples 6
```

Client medians to the first result in ms. Paired delta is the median
of M22 minus M21 and wins count faster M22 requests. Store time sums
read durations across workers and can overlap. Reads count logical keys,
including those looked up together. A page carries multiple bodies so
read count alone cannot measure bytes transferred or CPU work.

| Workload | Mode | M21 | M22 | Paired delta | Wins | Reads M21 → M22 | Store ms M21 → M22 |
|---|---|---:|---:|---:|---:|---:|---:|
| fresh | aot | 183.59 | 180.66 | -5.53 | 6/10 | 212 → 17 | 3.10 → 5.95 |
| fresh | jitter | 203.67 | 213.11 | +2.37 | 5/10 | 217 → 22 | 4.71 → 7.99 |
| large | aot | 290.96 | 293.38 | -11.16 | 5/8 | 2012 → 24 | 8.32 → 7.28 |
| large | jitter | 271.52 | 292.21 | +27.04 | 3/8 | 2017 → 29 | 8.16 → 8.97 |
| huge | aot | 1457.78 | 1536.69 | +72.58 | 2/4 | 20012 → 95 | 61.66 → 47.44 |
| huge | jitter | 1517.68 | 1412.78 | -123.18 | 3/4 | 20017 → 100 | 63.10 → 27.33 |
| warm100 | aot | 33.44 | 32.58 | +0.02 | 7/16 | 10 → 10 | 0.47 → 0.48 |
| warm100 | jitter | 7.60 | 7.44 | -0.35 | 9/16 | 6 → 6 | 0.29 → 0.30 |
| changed | aot | 38.48 | 38.11 | -0.72 | 9/16 | 10 → 10 | 0.46 → 0.50 |
| changed | jitter | 7.84 | 8.92 | +0.55 | 6/16 | 6 → 6 | 0.32 → 0.30 |
| repeat1000 | aot | 326.43 | 308.71 | -5.06 | 10/16 | 2012 → 24 | 9.83 → 10.52 |
| repeat1000 | jitter | 321.96 | 322.51 | +1.83 | 8/16 | 2017 → 29 | 9.89 → 11.51 |
| repeat10000 | aot | 1576.92 | 1712.47 | +187.32 | 1/6 | 20012 → 95 | 60.91 → 32.94 |
| repeat10000 | jitter | 1572.35 | 1694.25 | +130.26 | 2/6 | 20017 → 100 | 63.63 → 35.65 |

Pooling all measured restart pairs by size gives the following results.

| Functions | Mode | Pairs | M21 ms | M22 ms | Paired delta | Wins | Reads M21 → M22 |
|---:|---|---:|---:|---:|---:|---:|---:|
| 100 | aot | 10 | 183.59 | 180.66 | -5.53 | 6 | 212 → 17 |
| 100 | jitter | 10 | 203.67 | 213.11 | +2.37 | 5 | 217 → 22 |
| 1000 | aot | 24 | 320.10 | 302.81 | -6.34 | 15 | 2012 → 24 |
| 1000 | jitter | 24 | 296.96 | 314.11 | +7.00 | 11 | 2017 → 29 |
| 10000 | aot | 10 | 1497.07 | 1665.69 | +181.66 | 3 | 20012 → 95 |
| 10000 | jitter | 10 | 1561.09 | 1581.88 | +43.18 | 5 | 20017 → 100 |

A first build queued 1, 8 and 79 production pages respectively. These
duplicate 2,940, 26,340 and 260,340 bytes of portable body payload from
the historical store, plus identities, dependency keys, digests and
encoding overhead. These figures exclude storage-engine overhead.
The measured one-method restarts matched all other candidates and
queued zero replacement pages. At 10,000 functions this still visits
10,002 production jobs. A changed declaration order may invalidate
page grouping, and changes accumulating across many rows increase
historical lookups until the base is refreshed.

Jitter store time at 100 and 1,000 functions increased despite fewer
keys. Repeated process startup remains sensitive to scheduling and
initialization. Live Jitter at 10,000 functions moved from 7.84 to
8.92 ms with a paired delta of +0.55 ms. At 100 it moved from 7.60 to
7.44 ms. Neither live workload visited the snapshot directory.

Both 10,000-function AOT runs regressed end to end. The paired median
across all ten was +181.66 ms despite median combined type checking
falling from 535 to 484 ms. There is no demonstrated end-to-end win.
For Jitter the two runs moved in opposite directions. Combined phase
medians across both production and test targets are below. Individual
medians need not sum to the client median. Store reads occur within
other stages.

| Jitter at 10,000 functions | M21 ms | M22 ms |
|---|---:|---:|
| Session startup | 62.56 | 70.39 |
| Resolve | 47.43 | 46.32 |
| Type checking | 496.60 | 445.63 |
| Chapter 13 frontend | 173.25 | 186.26 |
| Core checking | 334.80 | 339.77 |
| Erasure | 153.70 | 158.04 |
| Jitter preparation | 28.61 | 35.22 |
| Aggregate store reads | 63.63 | 28.89 |

The dominant remaining work scales with declarations. A next experiment
should separate validation of an unchanged dependency set from decoding
and exporting all its members. Reusing numbered terms would require
a stable identity mapping. A typed hit cannot stand in for a proof.

The small Core control took 111.53 and 99.18 ms before and after on one
thread, 87.33 and 70.31 ms with automatic parallelism. It does not exercise
snapshot replay. No Core speedup is inferred.

### M22 follow-up — indexed restart pages

Repeated the 10,000-function AOT method restart comparison with two
workers on this Linux host. Each row compares with the same M21 binary,
uses separate prepared sysroots and stores, alternates execution order
and excludes population. The 12 pairs per run use the AOT half of
`perf/session.py --jobs 2 --edit-method --fresh --functions 10000 --samples 12`
with `--baseline` and `--baseline-sysroot`. The CPU masks below apply to
both processes via `taskset -c`. Times in ms. CPU covers the entire
process tree through exit and is available only after instrumentation.

| Candidate | CPUs | M21 wall | Candidate wall | Paired delta | Wins | M21 CPU | Candidate CPU | Production load M21 → candidate |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| aded194c1 | 0-3 | 1672.92 | 1520.51 | -156.47 | 9 | — | — | 469.18 → 407.02 |
| 19ee95a33 | 0-3 | 1366.05 | 1431.24 | +34.28 | 5 | 2230 | 2240 | 407.10 → 369.12 |
| 19ee95a33 | 1,2 | 1571.46 | 1534.79 | -92.90 | 8 | 2255 | 2215 | 409.88 → 369.54 |

The original result reversed on repetition. Linking medians stayed
within 1 ms. The page initializer serialized content hashing, decoding
and dependency validation across the entire group. A per-row offset
table moves them to individual workers. With the new format, production
load improved in 19 of 24 pairs. Test loading increased from 322.59 to
345.72 ms across both masks. Wall time pooled across both masks was
1483.07 → 1465.18 ms (13 wins) and CPU was 2230 → 2220 ms.
This does not establish a general wall-time win or identify the serialized
work as the sole cause of the original regression.

The small Core control moved from 97.37 to 104.25 ms on one thread
and 77.87 to 92.69 ms with automatic parallelism. The second run
overlapped integration tests. The control does not exercise typed replay.

### M23 — demand-driven typed payloads

Release M22 (f035b73e8) and M23, with Jitter, prepared sysroots and
separate Gravel stores. Each pair gets identical source, alternating
execution order. Sample zero populates the private stores and is excluded.
Set PROVERB_SYSROOT for the candidate and run on Linux from the root.

```sh
measure_pair() {
    name="$1"
    shift
    taskset -c 0-3 python3 perf/session.py "$candidate" --baseline "$baseline" \
        --baseline-sysroot "$old_root" --jobs 2 "$@" > "$name.jsonl"
    python3 perf/latency.py < "$name.jsonl"
}
measure_pair small --edit-method --fresh --functions 100 --samples 8
measure_pair medium --edit-method --fresh --functions 1000 --samples 8
measure_pair big --edit-method --fresh --functions 10000 --samples 6
measure_pair chain --call-chain --fresh --functions 256 --samples 6
measure_pair warm100 --edit-method --ranges --functions 100 --samples 16
measure_pair warm10000 --edit-method --ranges --functions 10000 --samples 16
```

First-result medians with the median paired difference M23 minus M22,
wins for M23 and process CPU through exit on fresh runs. Counts show
the distinct production payloads requested over the payloads available
in restored pages on the first measured edit. They exclude point reads.
The chain control has distinct callee references. Live edits use explicit
ranges and skip persistent page lookup.

| Workload | Mode | M22 ms | M23 ms | Paired delta | Wins | CPU ms M22 → M23 | Payloads loaded / available |
|---|---|---:|---:|---:|---:|---:|---:|
| small | aot | 200.27 | 190.91 | +0.34 | 4/8 | 315 → 300 | 5 / 6 |
| small | jitter | 224.93 | 192.88 | -26.48 | 5/8 | 335 → 305 | 5 / 6 |
| medium | aot | 270.71 | 264.27 | -6.57 | 5/8 | 435 → 420 | 12 / 13 |
| medium | jitter | 283.95 | 285.84 | -5.16 | 5/8 | 435 → 455 | 12 / 13 |
| big | aot | 1547.39 | 1446.31 | -130.00 | 4/6 | 2425 → 2275 | 83 / 84 |
| big | jitter | 1334.09 | 1535.10 | +76.54 | 3/6 | 2165 → 2370 | 83 / 84 |
| chain | aot | 184.28 | 183.77 | -1.72 | 4/6 | 285 → 295 | 254 / 255 |
| chain | jitter | 254.88 | 256.85 | +4.39 | 2/6 | 340 → 340 | 254 / 255 |
| warm100 | aot | 33.97 | 35.14 | +1.35 | 4/16 | — | — |
| warm100 | jitter | 7.79 | 7.29 | -1.11 | 10/16 | — | — |
| warm10000 | aot | 36.22 | 36.59 | +0.67 | 6/16 | — | — |
| warm10000 | jitter | 7.47 | 7.56 | +0.14 | 7/16 | — | — |

The first implementation grouped dependency lists with payloads.
At 1,000 functions, 998 matches restored 998 distinct records because
the declarations had individual read sets. Moving the read sets into
the per-declaration directory left 12 requested payloads on eight pages.
The previous method payload was never opened. Each consumer validates
its own content and dependency answers before requesting the shared bytes.

This benchmark contains many functions with a different name and integer
literal but the same portable typing result. At 10,000 functions 9,998
matches request 83 payloads across 79 pages. The distinct call chain
still requests 254 of 255. Every page is fetched as a whole and every
applicable declaration still consults the directory. The count measures
payload extraction, not declarations checked, bytes read or all allocations.

At 10,000 functions the first six pairs favored AOT and disfavored
Jitter. The Jitter run spent 439 ms in type checking, 235 ms in the
Chapter 13 frontend, 322 ms checking Core and 169 ms in erasure by
combined target medians. Aggregate store read time was 24 ms. The
session still has to reconstruct both targets. Neither a repeated body
nor its template allows skipping proof checking or admitting a program
from disk. The live 10,000-function Jitter comparison was close (paired
median +0.14 ms) with no snapshot traversal.

A separate 12-pair 10,000-function AOT control against M21 used the
same CPU mask, jobs, edit and process options and ran only the AOT
half of the script. M21 → M23 client medians were 1458.54 → 1537.20 ms
(paired +20.50 ms, 5 wins). CPU medians were 2355 → 2425 ms (paired
−80 ms). Type checking fell from 478.93 to 422.50 ms, and production
checking rose from 215.93 to 263.41 ms. The smaller measured type
checking cost does not establish a consistent end-to-end AOT gain.

Repeating just the Jitter half of the big workload for 12 more pairs
gave 1466.36 → 1590.66 ms with four wins. Across all 18 pairs M22 →
M23 was 1437.72 → 1590.66 ms (paired +76.20 ms, 7 wins). CPU was
2320 → 2465 ms (paired +20 ms) and type checking 409.10 → 432.27 ms
(paired +7.17 ms). This is a performance concern. Keep the change
under review. There is no evidence that fewer payloads by themselves
make startup independent of program size.

The small Core control was 192.06 → 98.95 ms on one thread and 143.64
→ 72.70 ms with automatic parallelism. The first measurement ran
alongside a release build. The previous indexed-page control was
104.25 and 92.69 ms. This workload does not use these caches.

### M23 — checked source components on restart

Compared commit `8f011b71b` with `4123201b1` in release mode using
Gravel, CPUs 0–3, two jobs, separate stores and alternating order.
`perf/session.py --edit-method --fresh` starts a new compiler per edit,
changes source width, switches calls between two helpers and checks the
guest result. The chain uses `--call-chain --fresh` with 256 functions.
The live controls use `--edit-method --ranges`. Time in ms to the first
guest result excludes the initial compilation. CPU includes shutdown.

| Functions | Mode | Prior median | Component median | Paired delta | Wins | CPU medians |
|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | 207.43 | 236.15 | +33.91 | 1/5 | 330 → 370 |
| 100 | Jitter | 202.40 | 202.47 | −8.51 | 3/5 | 320 → 310 |
| 1,000 | AOT | 360.15 | 260.61 | −92.69 | 5/5 | 680 → 380 |
| 1,000 | Jitter | 315.56 | 205.96 | −109.60 | 4/5 | 520 → 340 |
| 10,000 | AOT | 1704.97 | 209.21 | −1495.76 | 5/5 | 2570 → 340 |
| 10,000 | Jitter | 1588.22 | 221.54 | −1366.69 | 5/5 | 2530 → 350 |
| chain | AOT | 201.56 | 202.04 | +1.56 | 1/5 | 310 → 310 |
| chain | Jitter | 266.29 | 254.57 | −14.57 | 3/5 | 360 → 340 |
| 100 live | AOT | 32.71 | 31.97 | +0.67 | 4/8 | — |
| 100 live | Jitter | 7.17 | 7.88 | +0.09 | 4/8 | — |
| 10,000 live | AOT | 37.81 | 37.06 | +0.15 | 2/8 | — |
| 10,000 live | Jitter | 13.50 | 11.75 | −1.52 | 6/8 | — |

At all three sizes, the first changed method pulled seven source items
per target including the newly referenced helper. At 10,000 functions,
9,994 private functions required no syntax or semantic reconstruction. Production and test visited
8 and 10 declarations, checked 5 and 7 bodies, and lowered 563 and
570 instances including the fixed library. On Jitter, median combined
target time for resolution fell from 58 to 2 ms, typing from 610 to
11 ms, the Chapter 13 frontend from 223 to 2 ms, Core checking from
356 to 41 ms and erasure from 120 to 13 ms. Median driver peak RSS fell
from 380,740 to 159,924 KiB. The connected chain retained the ordinary
typed page path and requested 254 of 255 payloads.

Source and index reads still scale with file size. Each target read
5,744, 57,932 or 597,920 index bytes including the checked source.
The narrow path covers a single changed body relative to a full,
successful base in a closed library. Public functions, test roots,
types, implementations and their connected components remain active.
A second changed body relative to the same base, unsupported syntax
or a subsequent request in the same session can require a full load.
The index is built on the first full request. This adds work to
initial population. No speedup is claimed for a cache miss.

After adding the standalone check consumer and splitting the check
and test keys (`7d438c300`), repeated the same 100-function control
for 15 pairs against `8f011b71b`. AOT medians were 203.38 → 184.67 ms
(paired −12.03 ms, 10 wins). Jitter was 225.62 → 200.80 ms (paired
−14.45 ms, 10 wins). The initial AOT regression did not reproduce.
The 100-function times have wide tails. Candidate p95 was 298 ms
for AOT and 407 ms for Jitter. The work budgets are the stronger signal.

The corresponding 10,000-function repeat (three pairs) gave AOT
1328.47 → 215.27 ms and Jitter 1662.99 → 228.01 ms, with three wins
each. CPU medians were 2240 → 350 ms and 2540 → 370 ms. This is a
6.2× and 7.3× improvement for this disconnected workload. A 100×
increase in function count still added 31 ms and 27 ms respectively.

The separate small Core control recorded 100.98 → 114.59 → 107.91 ms
on one thread and 86.45 → 82.00 → 79.62 ms with automatic parallelism
for the prior, first component and final builds. This benchmark bypasses
the driver changes. Core checker code did not change in this comparison.

### M23 · cross-module interfaces and paged revisions

Compared e758086bc with the cross-module restart on Linux x86-64, release
compiler, Gravel, two jobs on CPUs 0–3. Used perf/session.py --edit-method
--modules --fresh, alternating three pairs after the initial build. Each
new process changes a method to select a public helper in another file.
Median milliseconds to the guest result follow. The last column is a
separate five-sample candidate run with --ranges against a saved base.

| Functions | Runner | Disk before | Disk after | Pinned edit |
| ---: | --- | ---: | ---: | ---: |
| 100 | AOT | 397.90 | 378.30 | 429.38 |
| 100 | Jitter | 307.67 | 186.77 | 499.54 |
| 10,000 | AOT | 1446.67 | 191.85 | 293.51 |
| 10,000 | Jitter | 1726.87 | 201.24 | 182.42 |

The large disk case improved in all three pairs per runner. Startup noise
dominates the small cases. The pinned runs measure work avoided, with no
reliable latency advantage over disk yet. At 10,000 functions each target
restored seven declarations, skipped 9,995 and made 35 interface lookups.
The pinned request read 164,361 bytes including metadata from a 638,177
byte record and flattened zero files. The directory scales with modules
and page count and lookup can touch more pages as the index grows.
Ordinary disk requests read current inputs to detect unannounced edits.
The independent small Core check control bypasses this driver path.
It recorded 97.65 → 99.58 ms single threaded and 80.78 → 86.01 ms
automatic. No checker code changed.

Separately on e758086bc, ran fresh dev builds with --threads 2 and each
--backend in alternating order, separate persistent Gravel stores. A chain
of N helpers and main returned a new u32 leaf literal each time. Checked
every executable's exit status. Nine edits after one warmup gave these
medians in milliseconds. LLVM sums lowering, verification, optimization and
object generation. Cranelift reports codegen with native reuse, excluding
store I/O. Wall includes process startup and linking.

| Helpers | LLVM stages | Cranelift stage | LLVM wall | Cranelift wall |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 57.8 | 1.1 | 303.3 | 278.7 |
| 100 | 66.3 | 1.8 | 309.2 | 217.7 |

This measures today's compiler integration. LLVM emits a module and
Cranelift reuses individual native objects. The test runner comparison
above uses the ordinary C runner and optional Jitter independently of
the build backend switch.

### M23 · sparse page directory and saved dependency edges

Compared 79ff309e5 with b2bd3c6bd using the same compiler profile,
Gravel, two jobs on CPUs 0–3 and perf/session.py --edit-method --modules
--fresh --ranges. Alternated the order of candidate and baseline across
pairs. Each process received an edit against the original snapshot.
Both targets still restored seven declarations and flattened zero files.

At 10,000 functions the archive grew from 638,175 to 678,532 bytes.
Saving edges alone reduced name probes from 33–35 to 6–7 but increased
bytes read per target from 164,359 to 171,724. Range indexing reduced
that to 122,892–139,276. With 8 KiB pages the final path read 75,052
bytes and used two fewer store reads across the two targets. At 100
functions the entire record fits on one page and grew from 6,495 to
6,940 bytes including the page directory. The new directory tree caps
the root at 128 hashes. Each additional level can load another 4 KiB
of hashes per distinct branch. The module list and root declarations
remain eager. Unchanged edges are conservative source candidates and
still go through normal resolution and checking.

The small Core control uses the same xtask binary throughout. Single
thread and automatic timings were 101.89 / 82.86 ms before, 115.45 /
104.26 ms during integration tests and 91.53 / 75.10 ms after tests.
These driver changes do not run in that control.

The first six pairs gave median AOT 190.56 → 197.57 ms at 100 functions
and 198.99 → 189.89 ms at 10,000. Jitter gave 180.69 → 179.26 ms and
183.51 → 178.02 ms respectively. AOT won two pairs at each size and
Jitter won three. Repeated for another 14 pairs to check the spread.

| Functions | Runner | Before ms | After ms | Median paired Δ ms | Wins |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | AOT | 189.21 | 186.74 | −9.24 | 11/14 |
| 100 | Jitter | 180.14 | 182.07 | −3.58 | 8/14 |
| 10,000 | AOT | 188.47 | 191.05 | +0.84 | 7/14 |
| 10,000 | Jitter | 198.32 | 201.57 | +0.28 | 7/14 |

No consistent latency win at 10,000. Candidate p95 reached 405 ms for
AOT and 332 ms for Jitter. The reproducible improvement is the reduction
in bytes and name probes. The regression suite now caps both for this
larger workload and compares omitted erasures to the matching full run.

### M23 · resolved edges, lazy module records and fixed startup work

Compared 0d1241ab2 with the release build of 3e7e9c791 before a
Clippy-only rewrite of an Option early return. Used the paired protocol
above, two files, 10 alternating pairs per runner and size. Warm medians
use 10 further edits in the candidate process without --fresh. All times
are client milliseconds to results, excluding the initial full run.
The first 10,000-function AOT run was inconclusive (paired median change
−1.37 ms, p95 325 → 441 ms), so we repeated that size for both runners.

| Functions | Runner | Fresh before | Fresh after | Warm after | Fresh wins |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | AOT | 198.93 | 176.09 | 34.26 | 10/10 |
| 100 | Jitter | 233.08 | 170.51 | 7.24 | 9/10 |
| 10,000 | AOT | 231.18 | 240.70 | 54.52 | 5/10 |
| 10,000 | Jitter | 216.14 | 182.47 | 20.31 | 9/10 |
| 10,000 repeat | AOT | 207.16 | 195.09 | 45.35 | 7/10 |
| 10,000 repeat | Jitter | 215.12 | 188.44 | 15.83 | 9/10 |

Pooled 10,000-function medians were 216.49 → 205.90 ms AOT (12/20
wins) and 215.12 → 185.23 ms Jitter (18/20). Warm medians were 51.93
and 17.36 ms. Sharing immutable library definitions when admitting
client inductives saved the most. Across both targets chapter13-check
fell from 39.27 to 12.84 ms AOT and 38.15 to 11.68 ms Jitter. Parallel
initialization alone showed no consistent win. Session startup still
cost 71.18 and 69.43 ms, erasure 13.22 and 12.64 ms, and Jitter
preparation 23.28 ms versus 0.48 warm. Stage medians do not add.

With 128 unrelated sibling modules defining caller, a pinned edit
loaded two of 130 modules and decoded three module records per target.
Unchanged references use resolved edges when available. Required roots
and indirect references remain conservative. Live edits now checked
and erased one body per target in the two-file fixture. They still
rediscover external files to detect unannounced disk edits. Warm module
loading grew from under 0.2 ms to 7.3–7.4 ms. A single-file 10,000
function control before the live change took 36.07 ms warm AOT and
6.71 ms warm Jitter. Fresh pinned reads still depend on page locality.

The small Core control (single thread / automatic in ms) gave 107.15 /
77.15 before, 104.72 / 89.25 after and 101.15 / 85.54 on repeat. The
automatic wall time increased on both runs. This fixture does not
exercise live library rebinding. Check the independent CI instruction
gate before drawing a conclusion about Core throughput.

### M24–M25 · first startup attribution and bundled syntax

See the [plan](fresh-startup.md) and [reproduction steps](../perf/README.md#startup-attribution).
Compared bb71e4fab (attribution only) with 54459ecb4 (also splits the
adapter timers, prebuilds clean module syntax and overlaps decoding
with the prelude check). Release Linux on CPUs 0–3, two jobs, prepared
sysroots, Gravel, two modules, pinned range edit to a method. No OS
cache eviction. Ten alternating pairs per runner and size, excluding
the empty project store. Five subsequent live edits in a separate
process. Times are median milliseconds to result, with initialization
reported separately inside that total.

| Functions | Runner | Init before | Init after | Fresh before | Fresh after | Wins | Warm after |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | AOT | 72.04 | 65.09 | 184.82 | 178.67 | 5/10 | 35.03 |
| 100 | Jitter | 70.42 | 61.44 | 170.35 | 155.57 | 9/10 | 6.56 |
| 10,000 | AOT | 67.20 | 60.64 | 175.78 | 168.68 | 7/10 | 44.80 |
| 10,000 | Jitter | 67.63 | 61.27 | 170.08 | 169.36 | 5/10 | 15.48 |

In the larger Jitter run, resolution including syntax and module loading
took 38.38 ms and type prefix construction 22.91 ms. In parallel,
identity took 23.52 ms, prelude 30.82 ms, program and environment
decoding 30.51 and 27.75 ms, then freezing and admission 15.25 ms.
Opening the frozen terms took 1.00 ms. Overlap increased individual
decoder durations. The executable grew from 53,000,288 to 58,527,416
bytes. Avoiding compilation of embedded source at startup still
leaves the cost of reconstructing resolution and signature tables.

Median uncovered time within initialization was 0.23 ms. Outside both
initialization and the coordinator there was another 16.60 ms including
launch and transport. Exit after completion took 16.75 ms separately.
The lazy database open took 0.40 ms. Of 17.13 ms aggregate read time,
16.84 ms was in Gravel requests and 0.25 ms in adapter validation and
conversion for 183,081 verified payload bytes. These timers do not
separate queueing, first shard access or downstream deserialization.
Measure those before choosing a storage change.

The unchanged xtask small Core control gave 101.71 / 75.46 ms before
and 95.05 / 72.64 ms after (single thread / automatic). It does not
exercise the startup changes. The first 10,000-function run had higher
candidate p95 (AOT 230 → 421 ms and Jitter 223 → 318 ms). With just
ten samples this is the maximum. Repeated for 15 more pairs.

Across all 25 pairs at 10,000 functions, median Jitter initialization
fell from 69.05 to 63.19 ms and AOT from 67.95 to 63.81 ms. Jitter
time to result fell from 178.71 to 167.93 ms (18/25 wins, p95 240.14
→ 201.53 ms). AOT moved from 175.46 to 173.78 ms (14/25 wins, p95
229.64 → 352.92 ms). The two slowest candidate AOT rows spent 127 and
105 ms in aggregate database responses. The third spent 188 ms in
initialization. Investigate these tails separately. No robust AOT win.

### M24–M25 · restoring the shipped frontend and isolating AOT tails

The checked target image now includes the selected syntax, resolved world
and merged signature tables. On this host the 64-bit little-endian image
grew from 2,827,856 to 7,078,176 bytes. Removing the redundant syntax
archive shrank the release executable from 58,527,416 to 53,419,608 bytes.
Each installed target needs its own image. The prepared path still decodes
owned values, repopulates interner lookups and indexes implementations.

Reanalyzed the original 25 pairs with `perf/startup.py --tails`. The 421 ms
request spent 219 ms in production load and the 353 ms request spent
146 ms in test load. Aggregate Gravel response times were 127 and 105 ms,
respectively, nested in the request. Linking took 24.38 and 24.79 ms.

Reran the historical binaries and then compared 670879287 against itself
and against 52b85b88b. Linux release builds, CPUs 0–3, two jobs, prepared
target images, no OS cache flush, independent project stores, alternating
order. Use `perf/session.py` with `--edit-method --modules --ranges --fresh`,
`--baseline`, separate sysroots and `--runner aot` for the isolated runs.
Exclude sample zero. Times below are median / nearest-rank p95, in ms.

| comparison | functions | pairs | initialization before | after | result before | after | wins |
|---|---:|---:|---:|---:|---:|---:|---:|
| Historical AOT bb71e4fab → 670879287 | 10,000 | 40 | 75.61 / 112.81 | 65.36 / 108.77 | 186.89 / 453.05 | 184.38 / 294.24 | 29 |
| Same AOT binary | 10,000 | 40 | 64.68 / 102.46 | 64.02 / 111.70 | 176.95 / 299.37 | 175.55 / 323.28 | 20 |
| Restored AOT | 10,000 | 40 | 65.63 / 108.75 | 46.11 / 58.33 | 183.66 / 475.62 | 160.93 / 192.71 | 34 |
| Restored Jitter | 10,000 | 20 | 64.89 / 76.73 | 43.85 / 50.53 | 175.76 / 359.77 | 149.63 / 189.56 | 19 |
| Restored AOT | 100 | 10 | 66.94 / 93.93 | 44.82 / 68.91 | 174.74 / 480.36 | 139.46 / 189.41 | 9 |
| Restored Jitter | 100 | 10 | 71.11 / 81.53 | 49.52 / 121.11 | 188.60 / 372.70 | 159.02 / 357.49 | 7 |
| Restored AOT repeat | 10,000 | 40 | 62.79 / 75.79 | 44.08 / 55.33 | 171.79 / 340.96 | 153.54 / 369.16 | 34 |
| Both restored AOT runs pooled | 10,000 | 80 | 63.32 / 108.75 | 44.60 / 58.33 | 173.56 / 471.61 | 157.65 / 348.46 | 68 |

Both AOT runs favor the new median. Tail direction varies even for the
historical comparison. The first candidate run included a 537 ms edit
with 269 ms in freezing and admission. The repeat's three slowest edits
included 240 ms in production checking, 165 ms outside session and request
timers, and 225 ms in production load with 170 ms aggregate database
response. Pooled link p95 fell from 37.42 to 28.13 ms. There is no
consistent linker regression. Keep the tail issue open. Separate thread
CPU from wall time, trace first shard activation and queue waits, and
break down admission before changing Gravel.

At 10,000 functions the median frontend fell from 62.79 to 11.74 ms
for pooled AOT and 63.40 to 9.78 ms for Jitter. AOT resolver and type
decoding overlapped at 8.84 and 3.52 ms. Program and elaborator decoding
took 26.86 and 22.63 ms, prelude and identity 20.80 and 21.07 ms, with
14.70 ms for subsequent freezing and admission. These medians do not
add. Full initialization remains above 10 ms. Warm medians at 100 and
10,000 functions (five edits each) were 46.39 and 56.18 ms for AOT,
10.90 and 20.33 ms for Jitter. The unchanged xtask small Core control
gave 102.71 / 83.45 ms before and 91.94 / 82.59 ms after (single thread
/ automatic). This control does not exercise compiler startup.

### M24–M25 · mapped closed definitions and elaboration tables

Compare 482172e3b with 31684c6b9 on Linux, release with Jitter, CPUs 0–3,
two jobs, separate prepared sysroots and project stores, no OS cache flush.
Alternate the binaries on the two-module method edit with explicit ranges.
Sample zero populates the project store and is excluded. Medians and
nearest-rank p95 in ms. Completion includes reporting. Exit is the additional
time from completion to process exit. Small samples are scaling checks.

The 64-bit little-endian image grew from 7,078,176 to 7,084,512 bytes.
The executable grew from 53,419,608 to 53,688,304 bytes. Keep definitions
in admission order and resolve names before reading any payload. Validate
store-dependent IDs eagerly. The five tree-valued elaboration tables and
the definitions have separate checksummed storage in the trusted image.
Indexing still walks every key. Corruption checks read all payload bytes.

The new full-request counters exposed an eager walk on the first predicate
check. Applying a mapping function before skipping a prefix dereferenced
every skipped definition. Moving the skip before the map changed the
predicate workload from 1,039 to 18 definitions in both runners.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 10 | 43.60 / 55.83 | 145.68 / 397.24 | 147.08 / 398.61 | 13.94 / 20.10 |
| 100 | AOT | candidate | 10 | 22.04 / 24.45 | 117.34 / 132.47 | 118.75 / 133.74 | 11.66 / 14.50 |
| 100 | Jitter | baseline | 10 | 42.53 / 86.04 | 157.13 / 408.36 | 158.37 / 409.16 | 16.35 / 118.25 |
| 100 | Jitter | candidate | 10 | 24.09 / 31.22 | 121.66 / 140.16 | 122.79 / 141.33 | 13.33 / 20.88 |
| 10,000 | AOT | baseline | 40 | 44.30 / 81.65 | 158.07 / 398.85 | 159.28 / 400.32 | 18.70 / 35.73 |
| 10,000 | AOT | candidate | 40 | 21.94 / 36.10 | 136.41 / 184.98 | 137.96 / 186.28 | 15.31 / 22.62 |
| 10,000 | AOT | baseline repeat | 40 | 45.19 / 170.30 | 163.87 / 706.11 | 165.70 / 708.54 | 17.29 / 31.65 |
| 10,000 | AOT | candidate repeat | 40 | 22.65 / 33.05 | 137.10 / 168.23 | 138.61 / 169.55 | 15.16 / 33.47 |
| 10,000 | Jitter | baseline | 20 | 47.46 / 86.80 | 159.70 / 347.32 | 161.03 / 348.05 | 18.72 / 25.58 |
| 10,000 | Jitter | candidate | 20 | 21.80 / 28.94 | 133.18 / 164.67 | 134.38 / 165.85 | 16.26 / 25.90 |
| 100,000 | AOT | candidate | 5 | 21.50 / 22.17 | 223.70 / 702.28 | 225.04 / 705.36 | 30.92 / 66.26 |
| 100,000 | Jitter | candidate | 5 | 22.14 / 22.41 | 197.20 / 206.96 | 198.42 / 209.71 | 35.87 / 40.14 |
| 100 | AOT | warm | 5 | — | 32.41 / 39.44 | 33.55 / 39.51 | 13.44 |
| 100 | Jitter | warm | 5 | — | 7.04 / 15.14 | 8.07 / 16.25 | 20.99 |
| 10,000 | AOT | warm | 5 | — | 48.03 / 75.26 | 49.40 / 76.47 | 171.99 |
| 10,000 | Jitter | warm | 5 | — | 17.22 / 42.28 | 18.23 / 43.41 | 156.19 |

Warm exit has one observation per process. The primary 10,000-function
AOT run won 36/40 paired edits and Jitter won 19/20. For AOT, program
decoding fell from 26.34 to 9.94 ms, with another 0.48 ms for the definition
index. Environment decoding fell from 22.21 to 1.78 ms. Freezing and
admission fell from 14.59 to 1.64 ms. The prelude took 18.59 ms and
executable identity 20.40 ms, overlapping the other work. A separate
release probe alternated 40 pairs of BLAKE3 hashes of the identical
executable using update_reader and a fresh mmap on warm OS pages.
Medians were 22.72 and 22.32 ms with identical results. Keep the current
identity check. Mapping alone cannot reach 10 ms initialization.

Both runners decoded 18 of 1,039 definitions and none of 3,093 mapped
elaboration rows after edits at all three sizes. Between 10,000 and
100,000 functions, AOT median reads grew from 44 to 54 with verified
payloads of 170,668 and 201,859 bytes. Aggregate Gravel response time
grew from 19.24 to 81.3 ms. Jitter grew from 50 to 60 reads and 18.67 to
84.0 ms. Production load medians rose from 26.8 to 78.7 ms for AOT and
23.3 to 79.6 ms for Jitter. Aggregate counters overlap the request phases.
Measure first shard activation and queueing before attributing the cost.

The unchanged small Core control measured 96.18 / 79.35 ms before and
100.54 / 83.20 ms after (one thread / automatic). A rebuilt xtask with
shared definition handles measured 99.72 / 79.36 ms. This small check
does not exercise the session loader or cover the stack's instruction
regressions against main in package loading, types and elaboration.

Across both AOT runs the candidate won 75/80 pairs. Pooled median
initialization fell from 44.54 to 21.98 ms, first result from 160.68 to
136.71 ms, and first-result p95 from 589.86 to 184.98 ms. Baseline p95
varied from 399 to 706 ms across trials. The slowest candidate still took
447 ms with 237 ms of startup and 28 ms linking. These trials support
a median improvement and leave tail variability open.

### M25 — Embedded prelude and executable identity

Compare 82906c371 with 39605d6ba. Use release builds with Jitter,
warm OS caches, prepared separate sysroots, Gravel, two jobs and CPUs
0–3. Use the same two-module method range edit for all sizes. Alternate
versions within each paired series. Times are median / nearest-rank p95
in ms. Exit measures the interval after completion. Small samples are
scaling checks. A p95 from five samples is the maximum.


| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 10 | 21.67 / 39.62 | 116.10 / 454.30 | 117.31 / 455.39 | 11.95 / 13.64 |
| 100 | AOT | candidate | 10 | 15.42 / 18.25 | 110.66 / 295.08 | 112.00 / 301.56 | 11.96 / 44.78 |
| 100 | Jitter | baseline | 10 | 22.25 / 31.04 | 117.97 / 147.18 | 119.10 / 148.33 | 13.70 / 16.45 |
| 100 | Jitter | candidate | 10 | 15.69 / 21.58 | 114.77 / 455.44 | 116.05 / 458.73 | 13.54 / 25.50 |
| 10,000 | AOT | baseline | 40 | 22.92 / 38.55 | 139.82 / 267.12 | 141.26 / 269.19 | 14.98 / 20.00 |
| 10,000 | AOT | candidate | 40 | 17.96 / 34.89 | 132.86 / 316.23 | 134.15 / 317.50 | 14.36 / 21.00 |
| 10,000 | AOT | baseline repeat | 40 | 22.33 / 46.99 | 140.17 / 778.66 | 141.51 / 779.70 | 15.56 / 25.72 |
| 10,000 | AOT | candidate repeat | 40 | 16.42 / 19.61 | 127.63 / 146.45 | 129.07 / 147.78 | 13.83 / 18.61 |
| 10,000 | Jitter | baseline | 20 | 22.60 / 29.98 | 137.08 / 423.09 | 138.45 / 426.80 | 17.78 / 39.59 |
| 10,000 | Jitter | candidate | 20 | 16.18 / 19.11 | 127.87 / 145.02 | 129.16 / 146.39 | 15.48 / 18.42 |
| 100,000 | AOT | candidate | 5 | 16.53 / 23.83 | 197.23 / 1107.87 | 198.78 / 1109.22 | 32.36 / 41.82 |
| 100,000 | Jitter | candidate | 5 | 16.03 / 28.09 | 219.49 / 821.79 | 220.70 / 822.76 | 30.47 / 38.55 |
| 100 | AOT | warm | 5 | — | 32.56 / 35.54 | 33.69 / 36.76 | 14.59 |
| 100 | Jitter | warm | 5 | — | 7.93 / 16.21 | 8.95 / 17.23 | 18.39 |
| 10,000 | AOT | warm | 5 | — | 47.09 / 59.52 | 48.50 / 60.75 | 285.90 |
| 10,000 | Jitter | warm | 5 | — | 17.73 / 23.28 | 18.92 / 24.67 | 205.47 |

The embedded Lean prelude took 0.43 ms in both 10K series, down from
18.36 / 18.21 ms (AOT / Jitter). Its 334 definitions are indexed without
decoding any. The header still establishes the exact term numbering of the
original export. Executable identity took 15.02 / 15.33 ms, down from
21.37 / 21.44 ms. Concurrent CPU demand matters here. The AOT frontend
prefix took 13.15 ms and decoding the program took 9.77 ms. These intervals
overlap and cannot be added. Of the remaining 501,015 program bytes,
228,671 encode bodies and 178,602 encode signatures. Any new reader
must preserve store-relative ID validation.

The first 40 AOT pairs had 25 wins but a worse candidate p95. For samples
18 and 24, time outside the session and request clocks was 165.85 and
155.88 ms. Sample 11 took 209.95 ms in production checking. Linking took
21–26 ms for those three edits. The 20 Jitter pairs had 18 wins. The
unchanged small xtask control measured 104.04 / 79.79 ms before and
101.96 / 89.13 ms after (serial / automatic). Those runs exclude startup
and use the same executable. Do not infer a Core speedup from them.

The second AOT series had 32/40 wins. Pooled over 80 pairs the baseline
and candidate measured 139.82 / 438.10 and 129.67 / 171.74 ms to first
result. Tail instability remains open. At 100K the same method still read
18/1,039 library definitions, 0/3,093 elaboration rows and 0/334 embedded
definitions. Median Gravel response grew to 89.87 / 94.25 ms for AOT /
Jitter. The slowest 100K edits spent 957 / 639 ms in Gravel response.

### M26 — Bulk write-ahead log replay

A control opened each cold fixture after its compiler exited, then called
Gravel's eager `ShardedDB::close` once before six fresh edits. At 100K this
cost 254 / 257 ms for AOT / Jitter, including opening the store again.
Median aggregate response dropped from 90 / 94 to 26 / 30 ms. At 10K,
the separate flush cost 158 / 173 ms with little benefit to time to result.
This control was exploratory. The paired comparison below uses ordinary
process shutdown and includes its cost in the exit column.

Compare 60d0892b6 with 8847d60cb using the same release setup as M25.
The candidate flushes open shards to immutable runs at shutdown after at
least 32,768 successfully published rows per owner lifetime. It uses the
same WAL handoff as the baseline below that threshold. The two small
sizes are controls. Both versions return the edited value on every run.
Times are median / nearest-rank p95 in ms. With ten samples, p95 is the
maximum.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 10 | 18.44 / 31.72 | 133.55 / 220.65 | 134.34 / 230.02 | 11.99 / 59.07 |
| 100 | AOT | candidate | 10 | 18.73 / 41.33 | 126.21 / 184.12 | 127.60 / 188.55 | 13.32 / 17.21 |
| 100 | Jitter | baseline | 10 | 15.96 / 22.44 | 122.99 / 243.75 | 124.13 / 247.99 | 13.24 / 31.47 |
| 100 | Jitter | candidate | 10 | 16.34 / 22.58 | 124.71 / 173.13 | 126.00 / 174.38 | 13.40 / 18.84 |
| 10,000 | AOT | baseline | 10 | 17.70 / 23.26 | 132.85 / 332.45 | 134.01 / 337.73 | 15.65 / 55.57 |
| 10,000 | AOT | candidate | 10 | 15.73 / 19.98 | 126.63 / 144.03 | 127.99 / 145.34 | 13.90 / 43.18 |
| 10,000 | Jitter | baseline | 10 | 15.40 / 19.59 | 122.57 / 548.50 | 123.84 / 549.48 | 14.47 / 22.57 |
| 10,000 | Jitter | candidate | 10 | 15.32 / 22.21 | 124.71 / 146.56 | 125.96 / 147.77 | 15.28 / 60.87 |
| 100,000 | AOT | baseline | 10 | 16.06 / 21.72 | 193.39 / 1048.61 | 194.69 / 1050.22 | 31.95 / 37.85 |
| 100,000 | AOT | candidate | 10 | 17.01 / 21.06 | 150.30 / 435.93 | 151.68 / 468.04 | 12.08 / 347.62 |
| 100,000 | Jitter | baseline | 10 | 16.18 / 22.88 | 195.75 / 934.03 | 198.16 / 938.69 | 32.05 / 70.41 |
| 100,000 | Jitter | candidate | 10 | 16.22 / 35.31 | 144.49 / 1045.85 | 145.66 / 1046.11 | 12.35 / 15.04 |

At 100K both runners won 9/10 pairs. Median aggregate Gravel response
fell from 90.36 to 28.93 ms for AOT and from 87.46 to 25.30 ms for
Jitter. Median fresh process-tree CPU fell from 265 ms to 170 and 160 ms.
The AOT outlier spent 253 ms linking. Jitter's worst edit regressed from
934 to 1,046 ms. Production loading took 735 ms on that edit while all
cache reads together took 65 ms. Investigate the unaccounted time.

| 100K cold build | Published rows | Completion before / after (ms) | Exit before / after (ms) |
|---|---:|---:|---:|
| AOT | 202,527 | 20,074 / 21,078 | 1,700 / 1,876 |
| Jitter | 202,534 | 20,606 / 23,698 | 1,847 / 2,078 |

One cold sample per runner and version. Shutdown costs matter. The
checkpoint runs after completion, so it cannot explain the slower cold
completion in this sample. Replicate cold throughput before closing
the integration gate. The 10K controls published 20,270 / 20,277 rows.
The threshold is a heuristic between the observed sizes. It does not
bound WAL growth over many separate small sessions. Remaining work
includes measuring shard setup and reducing response below 3 ms.

### M24 and M25 — Fresh finite instantiation

The M26 100K Jitter tail at 1,046 ms included 309 ms in generic growth
and 209 ms in type checking. Run `python perf/startup.py --tails` on
session JSONL to see these per load. The median growth check across both
targets was about 7 ms at every size. The standard library contributed
the whole generic graph for this workload.

Compare 8ba46bf3a with 27f6c3c05. Use separate prepared sysroots, release
Jitter builds, two jobs, CPUs 0–3, warm filesystem caches and Gravel.
Alternate baseline and candidate on the two-module method range edit.
Median / nearest-rank p95 in ms. The exit column measures shutdown.
Only the 10K fresh runs have 40 pairs. Shorter runs check scaling.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 5 | 15.53 / 20.21 | 115.34 / 382.01 | 115.73 / 391.48 | 10.44 / 43.94 |
| 100 | AOT | candidate | 5 | 14.20 / 15.42 | 100.34 / 106.80 | 101.65 / 108.33 | 11.00 / 12.84 |
| 100 | Jitter | baseline | 5 | 13.24 / 17.59 | 100.32 / 114.65 | 101.59 / 115.76 | 10.83 / 13.26 |
| 100 | Jitter | candidate | 5 | 14.35 / 15.96 | 98.87 / 138.44 | 100.64 / 138.50 | 12.01 / 15.66 |
| 10,000 | AOT | baseline | 40 | 15.85 / 23.29 | 117.38 / 168.28 | 118.30 / 186.01 | 12.71 / 26.54 |
| 10,000 | AOT | candidate | 40 | 15.13 / 18.18 | 113.47 / 295.99 | 114.81 / 300.97 | 12.32 / 22.78 |
| 10,000 | Jitter | baseline | 40 | 15.16 / 19.43 | 118.38 / 144.32 | 119.65 / 145.46 | 13.57 / 16.51 |
| 10,000 | Jitter | candidate | 40 | 14.99 / 18.94 | 109.76 / 361.12 | 111.13 / 362.27 | 13.10 / 16.52 |
| 10,000 | AOT | baseline repeat | 40 | 16.12 / 30.12 | 125.85 / 579.61 | 127.09 / 582.62 | 13.99 / 19.58 |
| 10,000 | AOT | candidate repeat | 40 | 15.82 / 19.70 | 119.17 / 147.53 | 120.38 / 148.77 | 14.47 / 24.57 |
| 10,000 | Jitter | baseline repeat | 40 | 17.16 / 25.51 | 130.80 / 350.34 | 132.67 / 353.84 | 15.17 / 20.75 |
| 10,000 | Jitter | candidate repeat | 40 | 17.02 / 24.27 | 117.69 / 220.18 | 118.81 / 225.14 | 14.57 / 19.01 |
| 100,000 | AOT | baseline | 5 | 18.36 / 22.65 | 136.71 / 180.80 | 138.00 / 182.01 | 10.87 / 17.62 |
| 100,000 | AOT | candidate | 5 | 17.41 / 125.07 | 131.44 / 587.93 | 133.01 / 589.60 | 11.50 / 53.04 |
| 100,000 | Jitter | baseline | 5 | 18.46 / 19.64 | 156.50 / 187.23 | 157.84 / 188.49 | 13.76 / 22.81 |
| 100,000 | Jitter | candidate | 5 | 19.22 / 373.92 | 154.77 / 1047.77 | 156.05 / 1048.74 | 15.29 / 29.33 |
| 10,000 | AOT | baseline warm | 10 | — | 48.88 / 63.91 | 51.75 / 65.69 | 165.19 |
| 10,000 | AOT | candidate warm | 10 | — | 52.85 / 64.19 | 54.04 / 65.47 | 172.09 |
| 10,000 | Jitter | baseline warm | 10 | — | 15.43 / 48.02 | 16.47 / 49.28 | 152.75 |
| 10,000 | Jitter | candidate warm | 10 | — | 15.72 / 44.74 | 16.78 / 46.06 | 155.87 |

Pooled over both fresh 10K series

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline | 80 | 16.03 / 24.21 | 123.22 / 376.29 | 124.51 / 377.59 | 13.52 / 25.30 |
| 10,000 | AOT | candidate | 80 | 15.38 / 19.33 | 116.91 / 295.99 | 118.26 / 300.97 | 13.40 / 24.57 |
| 10,000 | Jitter | baseline | 80 | 16.32 / 22.73 | 124.11 / 171.83 | 125.26 / 173.04 | 13.90 / 19.17 |
| 10,000 | Jitter | candidate | 80 | 15.42 / 24.27 | 115.47 / 277.34 | 116.73 / 277.94 | 14.00 / 19.01 |

The candidate won 56/80 AOT pairs and 60/80 Jitter pairs. Median total
growth checking in both targets fell from 7.40 / 7.08 ms to 0.007 ms,
with 0.123 / 0.121 ms for capturing the frozen inputs at startup. Median
process-tree CPU fell from 170 / 165 to 160 / 160 ms. The new work budget
caught a forced graph rebuild on either target. The 100K controls also
took 0.008 ms for growth. Warm Jitter stayed near 16 ms.

Tail latency remains unresolved. Both p95s worsened in the first run
and improved in the second. Pooled Jitter p95 worsened by 106 ms.
The slowest first-series candidate Jitter edits spent 191 ms in test
checking, 209 ms in test loading and 178 ms in production loading,
respectively. All three used at least 420 ms of process-tree CPU.
The 100K maximum for Jitter also exceeded one second. Do not attribute
the spikes to any one stage from these samples.

### M24 and M29 — Coordinator launch and LLVM loading

Linux monotonic stamps separate time to Rust main from dispatch, first
input and completion delivery. With the old linkage an empty C program
took 0.90 ms to start and exit. The same source linked with
`-Wl,--no-as-needed -lLLVM-19` took 15.28 ms. The original compiler's
`--version` took 16.17 ms (medians, 32 interleaved runs each). The
dynamic linker mapped LLVM in both the compiler and its ORC worker.
The library is now loaded once in each process that constructs ORC.

Compare f1904f0c1 (timers, eager linkage) with 66a89a981 (lazy ORC).
Use two jobs, CPUs 0–3, release builds with Jitter, separate prepared
sysroots, warm OS caches and Gravel. Alternate versions within each
series on the two-module method range edit. Median / nearest-rank p95
in ms. Initialization runs inside the session and excludes process
launch. Exit runs from EOF to shutdown. Short series check scaling.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 5 | 16.83 / 27.19 | 102.76 / 119.85 | 104.02 / 121.10 | 11.64 / 12.46 |
| 100 | AOT | candidate | 5 | 14.50 / 16.55 | 86.01 / 109.54 | 87.33 / 119.65 | 9.11 / 54.80 |
| 100 | Jitter | baseline | 5 | 16.75 / 31.96 | 107.84 / 238.90 | 111.05 / 240.06 | 12.89 / 17.97 |
| 100 | Jitter | candidate | 5 | 16.66 / 17.51 | 90.46 / 130.43 | 91.53 / 131.59 | 10.98 / 15.00 |
| 10,000 | AOT | baseline | 40 | 17.52 / 29.60 | 146.23 / 410.04 | 147.54 / 410.59 | 17.71 / 30.57 |
| 10,000 | AOT | candidate | 40 | 18.99 / 33.72 | 125.91 / 162.28 | 127.32 / 165.61 | 14.87 / 34.42 |
| 10,000 | Jitter | baseline | 40 | 15.83 / 18.72 | 112.64 / 128.96 | 113.75 / 130.04 | 13.48 / 17.47 |
| 10,000 | Jitter | candidate | 40 | 16.45 / 22.77 | 96.02 / 356.23 | 97.14 / 357.29 | 12.90 / 18.14 |
| 10,000 | AOT | baseline repeat | 40 | 16.48 / 23.99 | 121.95 / 560.35 | 123.12 / 565.70 | 14.82 / 30.45 |
| 10,000 | AOT | candidate repeat | 40 | 19.10 / 26.21 | 110.27 / 132.44 | 112.23 / 133.71 | 13.54 / 19.71 |
| 10,000 | Jitter | baseline repeat | 40 | 16.54 / 25.95 | 122.92 / 393.67 | 124.30 / 394.56 | 14.75 / 21.31 |
| 10,000 | Jitter | candidate repeat | 40 | 17.41 / 20.35 | 107.06 / 248.06 | 108.28 / 249.75 | 13.35 / 18.16 |
| 100,000 | AOT | baseline | 5 | 17.74 / 32.26 | 148.19 / 259.39 | 149.60 / 302.20 | 14.50 / 312.75 |
| 100,000 | AOT | candidate | 5 | 18.15 / 38.24 | 130.11 / 174.44 | 131.42 / 175.63 | 10.58 / 12.00 |
| 100,000 | Jitter | baseline | 5 | 22.72 / 32.97 | 167.76 / 356.46 | 169.39 / 397.58 | 16.34 / 323.11 |
| 100,000 | Jitter | candidate | 5 | 19.90 / 23.50 | 129.05 / 155.31 | 130.12 / 158.45 | 15.11 / 16.39 |
| 10,000 | AOT | baseline warm | 10 | — | 44.78 / 58.81 | 45.99 / 60.07 | 205.68 |
| 10,000 | AOT | candidate warm | 10 | — | 45.10 / 53.01 | 46.39 / 54.28 | 172.81 |
| 10,000 | Jitter | baseline warm | 10 | — | 18.26 / 46.36 | 19.32 / 47.62 | 153.28 |
| 10,000 | Jitter | candidate warm | 10 | — | 19.60 / 28.61 | 20.78 / 30.61 | 154.19 |

Pooled fresh 10K series

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline | 80 | 17.06 / 28.19 | 128.93 / 429.01 | 130.15 / 431.80 | 15.13 / 30.57 |
| 10,000 | AOT | candidate | 80 | 18.99 / 28.61 | 116.46 / 162.28 | 117.79 / 165.61 | 14.16 / 34.42 |
| 10,000 | Jitter | baseline | 80 | 16.27 / 22.73 | 117.76 / 153.93 | 118.95 / 155.43 | 14.51 / 19.78 |
| 10,000 | Jitter | candidate | 80 | 16.75 / 20.53 | 102.02 / 323.18 | 103.25 / 324.57 | 13.12 / 18.16 |

The candidate won 67 of 80 AOT pairs and 64 of 80 Jitter pairs.
Median time to main fell from 18.58 to 2.15 ms for AOT and 16.52 to
1.99 ms for Jitter. In the Jitter series median dispatch, first input
and completion gaps were 0.083, 0.015 and 0.120 ms. Process-tree CPU
fell from 170 to 160 ms for AOT and 160 to 140 ms for Jitter. Median
image preparation went from 20.67 to 21.74 ms. The worker still needs
LLVM. Warm Jitter changed from 18.26 to 19.60 ms, with a paired median
difference of −0.17 ms. At 100K both runners won all five pairs.

Pooled Jitter p95 worsened from 154 to 323 ms. Launch p95 improved from
21.87 to 2.81 ms, but image preparation p95 rose from 30.96 to 49.75 ms.
The first series included 244 ms in test loading on sample 8, 186 ms
in test checking on sample 16 and 223 ms in production loading on
sample 24. The repeat improved Jitter p95 over its paired baseline.
Keep the regression open. Session initialization also remains above
target and was slower on these samples despite the earlier entry to main.

### M29 — Overlap blank ORC setup with compilation

Compare 3244d5fd2 with 08aa30430, release with Jitter, same prepared
sysroot, warm OS caches, independent Gravel stores, CPUs 0–3 and two
jobs. Alternate versions on the two-module method range edit. Median /
nearest-rank p95 in ms. Exit measures shutdown. The AOT path is an
unchanged control. Small sets check scaling and have few tail samples.

The first valid session request launches a blank worker for Jitter.
No client, revision, roots, bindings or guest code are sent ahead.
An unused launch consumes CPU and memory even if checking fails. The
factory owns the process and reaps it on drop. On acceptance only a
matching worker can be consumed. The first factory acquisition still
counts as a miss. Only subsequent acquisitions count as factory reuse.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 5 | 16.08 / 17.02 | 87.07 / 90.01 | 88.31 / 91.33 | 9.93 / 12.22 |
| 100 | AOT | candidate | 5 | 15.24 / 20.58 | 87.76 / 104.62 | 89.10 / 106.11 | 10.30 / 11.39 |
| 100 | Jitter | baseline | 5 | 17.48 / 21.35 | 90.88 / 104.40 | 91.99 / 105.48 | 10.86 / 14.87 |
| 100 | Jitter | candidate | 5 | 14.59 / 35.40 | 67.46 / 106.13 | 68.64 / 107.21 | 9.78 / 9.94 |
| 10,000 | AOT | baseline | 40 | 16.72 / 21.33 | 99.73 / 300.86 | 100.72 / 302.09 | 11.85 / 14.90 |
| 10,000 | AOT | candidate | 40 | 16.43 / 21.72 | 100.22 / 113.49 | 101.56 / 114.72 | 11.50 / 14.58 |
| 10,000 | Jitter | baseline | 40 | 16.66 / 21.07 | 97.16 / 228.75 | 98.32 / 229.27 | 12.32 / 18.35 |
| 10,000 | Jitter | candidate | 40 | 16.53 / 28.26 | 80.49 / 106.05 | 81.75 / 107.46 | 12.61 / 15.38 |
| 10,000 | Jitter | baseline repeat | 40 | 17.69 / 31.33 | 111.22 / 609.93 | 112.59 / 610.88 | 13.80 / 19.78 |
| 10,000 | Jitter | candidate repeat | 40 | 17.21 / 24.60 | 89.24 / 117.25 | 90.42 / 118.53 | 13.90 / 20.22 |
| 100,000 | AOT | baseline | 5 | 15.72 / 20.76 | 125.99 / 138.19 | 127.23 / 141.55 | 11.84 / 14.88 |
| 100,000 | AOT | candidate | 5 | 19.78 / 21.07 | 127.83 / 192.81 | 129.15 / 201.84 | 12.31 / 73.50 |
| 100,000 | Jitter | baseline | 5 | 18.62 / 27.05 | 120.30 / 535.67 | 121.40 / 548.61 | 11.29 / 85.06 |
| 100,000 | Jitter | candidate | 5 | 16.26 / 20.58 | 92.87 / 101.38 | 94.21 / 102.70 | 9.85 / 12.23 |
| 10,000 | AOT | baseline warm | 10 | — | 43.81 / 80.00 | 45.08 / 81.46 | 162.04 |
| 10,000 | AOT | candidate warm | 10 | — | 48.58 / 617.70 | 49.94 / 625.70 | 161.18 |
| 10,000 | Jitter | baseline warm | 10 | — | 17.35 / 57.63 | 18.42 / 58.73 | 172.09 |
| 10,000 | Jitter | candidate warm | 10 | — | 15.85 / 28.43 | 16.98 / 29.54 | 159.21 |
| 10,000 | AOT | baseline warm | 40 | — | 45.91 / 71.18 | 47.19 / 71.22 | 162.86 |
| 10,000 | AOT | candidate warm | 40 | — | 46.31 / 68.21 | 47.59 / 69.55 | 165.90 |

Pooled fresh Jitter runs at 10K

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | Jitter | baseline | 80 | 16.95 / 25.20 | 103.27 / 346.32 | 104.36 / 347.44 | 12.86 / 19.16 |
| 10,000 | Jitter | candidate | 80 | 16.85 / 25.26 | 86.32 / 111.26 | 87.48 / 112.53 | 13.37 / 17.99 |

Jitter won 35/40 and 37/40 fresh pairs. Median coordinator preparation
including prestart fell from 21.69 to 4.30 ms (p95 39.74 to 7.10 ms).
Measure this as `jitter.prepare_total` in `perf/startup.py`. The early
send took 0.29 ms and the later preparation call took 3.98 ms at their
individual medians. Worker CPU overlaps the frontend. Total process-tree
CPU was 130 versus 140 ms in the first series and 140 ms for both across
the pooled 80 samples. The preparation medians at 100 and 100K were
4.01 and 4.14 ms. This meets the median timing target in the fixture.
Persistent runtime metadata and the catalog miss path remain open.

The warm AOT maximum of 618 ms included 144 ms in objects and 442 ms
in linking. The repeat of 40 pairs had 20 wins, 0.04 ms median paired
difference and p95 of 71.18 versus 68.21 ms. The 100K AOT control
lost all five pairs by a median of 7.20 ms. Its median cache response
was 29.74 versus 38.34 ms. AOT never requested a worker. These short
controls and the variability across prior runs warrant further sampling.

### M24 and M26 — first shard reads and concurrent recovery

First repeat the prior blank-worker control. Use the release two-module
method edit, two jobs on CPUs 0–3, prepared sysroot, populated Gravel,
ordinary OS cache and alternating pairs. Compare 3244d5fd2 with 90140da5a
at 100K, passing `--runner aot` to isolate the control. All timing cells
are median / nearest-rank p95 in ms. Exit is additional time after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100,000 | AOT | baseline | 40 | 18.20 / 24.34 | 119.91 / 669.86 | 121.13 / 670.81 | 11.09 / 16.14 |
| 100,000 | AOT | candidate | 40 | 17.69 / 22.09 | 120.23 / 154.64 | 121.48 / 156.16 | 11.42 / 15.66 |

AOT split 20/40, with a +0.45 ms paired median. The earlier five losses
did not repeat. Both versions used a median of 140 ms process-tree CPU.
Three baseline samples above 600 ms spent 572 ms checking tests,
627 ms loading tests and 344 ms checking production respectively.
The candidate maximum spent 367 ms loading tests and 152 ms checking
production. These spikes affect several stages. A cause remains open.

Now compare 90140da5a with concurrent shard preparation. Use
`taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --baseline-sysroot SYSROOT --jobs 2 --edit-method --modules --fresh --ranges --functions N --samples COUNT`
with PROVERB_SYSROOT set to the same prepared root. Drop `--fresh` for
warm. The first pass below preceded a diagnostic fast path once all
shards have seen reads and a switch from checking the validated request
spelling to checking the pinned base directly.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 5 | 18.22 / 30.30 | 103.86 / 128.17 | 105.86 / 129.79 | 11.81 / 53.83 |
| 100 | AOT | candidate | 5 | 18.37 / 22.14 | 98.54 / 102.06 | 100.52 / 103.57 | 12.96 / 17.51 |
| 100 | Jitter | baseline | 5 | 16.90 / 17.81 | 75.27 / 162.69 | 76.39 / 169.95 | 12.13 / 154.58 |
| 100 | Jitter | candidate | 5 | 16.49 / 23.25 | 80.31 / 96.51 | 83.36 / 97.80 | 12.45 / 17.58 |
| 10,000 | AOT | baseline | 40 | 18.10 / 28.85 | 111.39 / 432.49 | 112.91 / 433.56 | 13.29 / 23.37 |
| 10,000 | AOT | candidate | 40 | 17.74 / 36.54 | 103.91 / 144.40 | 105.23 / 145.67 | 13.18 / 26.25 |
| 10,000 | Jitter | baseline | 40 | 16.93 / 26.04 | 91.85 / 297.37 | 93.29 / 298.45 | 13.55 / 29.56 |
| 10,000 | Jitter | candidate | 40 | 17.16 / 22.51 | 81.30 / 110.42 | 82.56 / 111.67 | 12.86 / 18.48 |
| 100,000 | AOT | baseline | 5 | 17.80 / 19.56 | 106.37 / 842.74 | 107.70 / 845.18 | 9.08 / 26.86 |
| 100,000 | AOT | candidate | 5 | 16.40 / 21.87 | 96.04 / 111.60 | 97.34 / 112.85 | 9.86 / 12.89 |
| 100,000 | Jitter | baseline | 5 | 17.65 / 21.18 | 99.97 / 116.20 | 101.14 / 117.41 | 11.99 / 13.37 |
| 100,000 | Jitter | candidate | 5 | 18.65 / 21.82 | 96.26 / 732.60 | 97.54 / 737.75 | 10.51 / 35.94 |
| 10,000 | AOT | baseline warm | 10 | — | 50.79 / 97.71 | 52.02 / 131.96 | 150.69 |
| 10,000 | AOT | candidate warm | 10 | — | 50.62 / 460.89 | 51.43 / 461.52 | 186.99 |
| 10,000 | Jitter | baseline warm | 10 | — | 18.67 / 65.12 | 19.88 / 88.45 | 161.58 |
| 10,000 | Jitter | candidate warm | 10 | — | 18.17 / 311.34 | 19.17 / 312.28 | 185.61 |

At 10K, AOT won 28/40 and Jitter 29/40. Median paired changes were
−5.83 and −9.83 ms. Median process-tree CPU was unchanged at 160 and
150 ms respectively. The median request setup grew about 0.6 ms
including runtime and database open. Aggregate response fell from
18.50 to 10.88 ms and 18.60 to 11.45 ms. The candidate spent 9.37 and
9.75 ms of this in requests first reading at least one shard.
Preparation overlapped those waits and took 9.70 and 10.34 ms.
The two runners read 13 and 14 distinct shards at the median and
probed all 16. Aggregate reads including conversion still took 11.24
and 11.75 ms. At 100K both read 16 shards at the median.

Keep the short controls in view. The 732.60 ms Jitter sample spent
397 ms checking tests, 107 ms preparing the worker and 64 ms inside
reads. Both warm candidate maxima were sample seven, including 296
and 162 ms loading production and zero preparation probes.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 40 | 16.43 / 23.78 | 92.25 / 109.84 | 93.44 / 111.34 | 9.49 / 14.60 |
| 100 | AOT | candidate | 40 | 17.15 / 29.20 | 87.91 / 116.84 | 89.47 / 118.05 | 10.18 / 18.03 |
| 100 | Jitter | baseline | 40 | 15.98 / 20.70 | 70.69 / 82.14 | 71.96 / 83.34 | 10.01 / 13.00 |
| 100 | Jitter | candidate | 40 | 16.14 / 31.46 | 68.38 / 268.81 | 69.48 / 269.96 | 10.35 / 17.13 |
| 10,000 | AOT | baseline warm | 40 | — | 46.63 / 58.19 | 47.95 / 59.41 | 145.59 |
| 10,000 | AOT | candidate warm | 40 | — | 46.05 / 58.50 | 47.54 / 59.67 | 154.04 |
| 10,000 | Jitter | baseline warm | 40 | — | 16.21 / 28.55 | 17.37 / 29.98 | 138.26 |
| 10,000 | Jitter | candidate warm | 40 | — | 15.67 / 26.63 | 16.80 / 29.03 | 155.37 |
| 100,000 | AOT | baseline | 40 | 17.51 / 23.00 | 122.35 / 191.96 | 123.85 / 193.39 | 11.32 / 17.20 |
| 100,000 | AOT | candidate | 40 | 18.57 / 36.92 | 113.59 / 335.63 | 115.80 / 337.03 | 11.66 / 24.50 |
| 100,000 | Jitter | baseline | 40 | 17.57 / 21.83 | 104.89 / 587.10 | 106.10 / 589.02 | 11.50 / 19.25 |
| 100,000 | Jitter | candidate | 40 | 17.83 / 22.75 | 97.08 / 114.97 | 98.47 / 116.39 | 11.97 / 18.43 |

The repeat used 885a71c4c against 90140da5a, 40 pairs in each control.
At 100K the candidate won 31/40 AOT pairs and 30/40 Jitter pairs.
The 100K AOT p95 worsened. The 336 ms sample spent 127 ms reaching
main, with 60 ms in startup and 33 ms inside reads. The 813 ms sample
spent 368 ms loading production. Median AOT link also changed from
24.13 to 19.81 ms, so shard preparation alone cannot be credited with
the entire difference. The warm paired medians differed by +0.03 ms
for AOT and −0.15 ms for Jitter.

At 100 functions the repeat used finer process-tree accounting
(`getrusage` instead of `os.times`). Candidate Jitter had a 119.6 ms CPU
median including 52.2 ms system time. The three samples above 200 ms
used 460–527 ms CPU, including 137–216 ms system time and zero major
faults. Their 16,053–16,190 minor faults were close to the overall
median of 16,120. Involuntary switches were higher at 485–675 versus
296. This does not establish a root cause. All times include waited
children and shutdown for CPU, and stop at first result for latency.

### M25 — reduce the bytes in exact executable identity

Keep the exact digest of the running file. Remove the static symbols
when linking the release driver. The dynamic symbol table remains.
Expect less useful panic backtraces in release. See the [profile
override](../perf/README.md#release-executable-identity) for investigations.

First isolate the effect using `strip --strip-all -o candidate baseline`
on the 885a71c4c release driver. The executable shrank from 51,686,128
to 39,961,672 bytes. Same method workload, CPU set, two jobs, sysroot,
alternating pairs, warm OS cache and independent project stores as above.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline | 40 | 19.23 / 41.98 | 106.74 / 218.09 | 108.22 / 219.63 | 13.33 / 25.30 |
| 10,000 | AOT | candidate | 40 | 15.27 / 21.95 | 98.67 / 157.50 | 100.20 / 168.66 | 12.31 / 29.58 |
| 10,000 | Jitter | baseline | 40 | 18.48 / 28.68 | 85.42 / 256.73 | 86.73 / 257.79 | 14.17 / 20.68 |
| 10,000 | Jitter | candidate | 40 | 14.38 / 20.31 | 81.76 / 114.25 | 82.96 / 115.60 | 12.52 / 19.30 |

The smaller binary won 32/40 AOT and 29/40 Jitter pairs. Median
identity time fell from 16.16 to 9.74 ms and 14.88 to 9.42 ms.
Median process-tree CPU fell from 159.8 to 146.9 ms and 152.0 to
143.4 ms respectively. Full startup still exceeded the target.
These timers overlap other work. Jitter's median frontend restoration
was 10.35 ms and program decode 9.01 ms in this experiment.

Then build through Cargo with `cargo build --locked --release -p proverb-driver --features jitter`.
Changing the workspace manifest changes the sysroot stamp. Prepare a
separate sysroot with each build before measurement. Compare the
39,961,864-byte Cargo build against the original unstripped driver.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 5 | 15.64 / 17.85 | 88.79 / 398.79 | 90.53 / 416.85 | 11.11 / 104.04 |
| 100 | AOT | candidate | 5 | 17.07 / 22.41 | 96.37 / 120.45 | 97.99 / 122.01 | 10.32 / 12.99 |
| 100 | Jitter | baseline | 5 | 16.48 / 23.99 | 88.05 / 389.22 | 89.23 / 390.83 | 15.47 / 21.74 |
| 100 | Jitter | candidate | 5 | 19.67 / 20.49 | 80.53 / 94.67 | 82.03 / 97.81 | 12.57 / 18.78 |
| 10,000 | AOT | baseline | 40 | 18.91 / 26.48 | 101.94 / 132.30 | 103.75 / 133.48 | 13.71 / 62.30 |
| 10,000 | AOT | candidate | 40 | 17.07 / 26.86 | 102.35 / 266.27 | 103.79 / 271.01 | 13.75 / 38.13 |
| 10,000 | Jitter | baseline | 40 | 17.70 / 29.34 | 89.46 / 133.84 | 91.36 / 135.15 | 14.05 / 23.55 |
| 10,000 | Jitter | candidate | 40 | 17.69 / 24.78 | 85.92 / 117.77 | 87.57 / 119.00 | 14.48 / 21.13 |
| 100,000 | AOT | baseline | 5 | 16.96 / 21.87 | 106.96 / 768.00 | 108.29 / 770.47 | 9.99 / 18.44 |
| 100,000 | AOT | candidate | 5 | 16.35 / 18.57 | 106.34 / 120.55 | 107.69 / 123.00 | 11.04 / 15.64 |
| 100,000 | Jitter | baseline | 5 | 15.78 / 16.96 | 85.01 / 88.28 | 86.13 / 89.40 | 8.75 / 9.34 |
| 100,000 | Jitter | candidate | 5 | 15.03 / 17.33 | 84.47 / 92.84 | 85.61 / 94.03 | 9.43 / 9.65 |
| 10,000 | AOT | baseline warm | 20 | — | 42.21 / 70.97 | 43.55 / 72.26 | 142.10 |
| 10,000 | AOT | candidate warm | 20 | — | 41.81 / 50.05 | 43.04 / 51.25 | 799.04 |
| 10,000 | Jitter | baseline warm | 20 | — | 15.07 / 19.35 | 16.08 / 20.40 | 232.51 |
| 10,000 | Jitter | candidate warm | 20 | — | 15.83 / 24.30 | 17.08 / 26.11 | 149.08 |

At 10K the Cargo build won 22/40 AOT and 25/40 Jitter pairs.
Median identity fell from 15.24 to 13.27 ms and 15.53 to 12.61 ms,
a smaller improvement than the isolated strip experiment. Median CPU
was 154.31 versus 152.25 ms for AOT and 155.89 versus 154.33 ms for
Jitter. Startup still needs work. The 100 and 100K series have just
five pairs each. Warm AOT took 799 ms to exit once, versus 142 ms
for the baseline. Both published 20,331 rows, below the bulk threshold.
A live series yields only one exit per version.

In the AOT tail at 10K the 266 ms edit used 159 ms linking, the
298 ms edit spent 112 ms loading production and 76 ms checking it,
and the 332 ms edit spent 206 ms loading production including
151 ms in cache reads. Repeat this arm with `--runner aot --samples 80`.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline repeat | 80 | 18.11 / 26.07 | 102.23 / 138.08 | 103.61 / 139.47 | 12.72 / 20.78 |
| 10,000 | AOT | candidate repeat | 80 | 16.34 / 24.81 | 101.04 / 148.97 | 102.56 / 176.59 | 13.00 / 52.26 |

Median identity improved from 15.02 to 13.05 ms and median CPU from
155.93 to 152.56 ms. The repeat won 37/80 pairs with a +1.46 ms median
paired change. AOT p95 was still higher, though by a smaller margin.
Keep the smaller release image for the consistent identity savings.
These results establish no reliable AOT end-to-end gain.

The incremental suite initially reported a rebuilt library while an
older xtask used the same sysroot. The two stamps replaced each other.
The isolated run passed all 35 workloads on both runners. Use distinct
roots for every stamp, including concurrent repository checks. The
Linux static symbol check rejected the previous binary as expected.

### M26 — recovery policy controls

Starting from d7d0a2e56, first change only the checkpoint threshold
from 32,768 to 8,192 successful publications over the owner lifetime
in `jitter/store/src/gravel.rs`. Use the prepared root, normal OS cache,
release, two jobs, CPUs 0–3 and alternating independent databases with
`perf/session.py --edit-method --modules --ranges --fresh --functions 10000 --samples 40`.
Timing cells are median / nearest-rank p95 in ms.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline | 40 | 16.13 / 21.28 | 93.74 / 136.69 | 95.04 / 138.49 | 12.01 / 13.70 |
| 10,000 | AOT | candidate | 40 | 15.56 / 19.23 | 101.88 / 389.94 | 103.23 / 391.03 | 10.19 / 12.48 |
| 10,000 | Jitter | baseline | 40 | 16.37 / 21.21 | 80.91 / 114.11 | 82.29 / 115.89 | 13.68 / 18.14 |
| 10,000 | Jitter | candidate | 40 | 16.57 / 25.78 | 91.38 / 217.62 | 92.72 / 243.04 | 12.05 / 16.71 |

Reject the earlier checkpoint. Median CPU fell from 140.60 to
128.70 ms for AOT and from 145.78 to 131.20 ms for Jitter. Median
reads grew from 9.99 to 18.31 and 12.90 to 22.75 ms. The candidate
won only 9/40 and 11/40 pairs respectively. Cold exit grew from
150 to 218 and 153 to 262 ms (one sample each). Recovering immutable
tables can cost more elapsed time than replaying a modest WAL.

Next keep the original 32,768 threshold. Compare four logical shards
at 16 MiB each with sixteen at 4 MiB each. Both configurations have
two owners, eight partitions per shard and the same total active
WAL rotation budget. This changes layout, so measure only independent
databases populated by each executable.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 16.66 / 25.94 | 95.93 / 114.25 | 97.33 / 130.99 | 10.42 / 25.89 |
| 100 | AOT | candidate | 8 | 18.09 / 30.53 | 90.28 / 406.97 | 91.71 / 407.56 | 8.42 / 9.32 |
| 100 | Jitter | baseline | 8 | 16.34 / 29.74 | 79.17 / 336.03 | 81.30 / 336.86 | 13.08 / 21.51 |
| 100 | Jitter | candidate | 8 | 16.51 / 20.54 | 73.29 / 82.76 | 75.34 / 84.03 | 9.68 / 14.38 |
| 10,000 | AOT | baseline | 40 | 17.51 / 24.01 | 101.70 / 398.23 | 103.02 / 405.74 | 12.62 / 18.95 |
| 10,000 | AOT | candidate | 40 | 16.94 / 22.86 | 99.10 / 113.06 | 100.34 / 114.52 | 10.78 / 13.97 |
| 10,000 | Jitter | baseline | 40 | 16.63 / 21.43 | 79.71 / 333.95 | 81.00 / 342.86 | 13.33 / 32.55 |
| 10,000 | Jitter | candidate | 40 | 15.97 / 19.91 | 78.46 / 87.33 | 79.63 / 88.62 | 10.95 / 14.53 |
| 100,000 | AOT | baseline | 8 | 14.84 / 21.97 | 94.85 / 101.19 | 96.12 / 102.43 | 8.73 / 9.22 |
| 100,000 | AOT | candidate | 8 | 15.00 / 28.21 | 78.65 / 93.12 | 80.07 / 94.36 | 7.77 / 8.45 |
| 100,000 | Jitter | baseline | 8 | 14.53 / 15.55 | 84.97 / 95.96 | 86.16 / 97.17 | 10.15 / 12.98 |
| 100,000 | Jitter | candidate | 8 | 14.56 / 19.47 | 71.30 / 696.98 | 72.62 / 713.73 | 9.21 / 42.55 |

At 10K four shards won 27/40 AOT pairs and 30/40 Jitter pairs.
Median reads fell from 10.68 to 9.60 ms and 13.56 to 11.31 ms. At
100K the same change won 8/8 and 7/8 pairs. Median preparation fell
from 14.89 to 1.27 ms and 18.39 to 1.88 ms, with aggregate reads
falling from 18.37 to 4.18 ms and 22.62 to 7.03 ms. The 697 ms Jitter
outlier spent 1.63 ms preparing shards, 225 ms preparing execution
and 303 ms in children. The initial cold 100K builds took 18.74 versus
20.81 s for AOT and 19.51 versus 17.92 s for Jitter to first result.

With four shards, compare 32,768 versus 8,192 publications, keeping
the same total active WAL rotation budget. The latter restores the
previous ratio of 2,048 publications per logical shard.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline | 40 | 16.72 / 25.21 | 93.89 / 131.76 | 95.09 / 132.98 | 10.07 / 15.54 |
| 10,000 | AOT | candidate | 40 | 14.45 / 17.76 | 82.51 / 103.45 | 84.74 / 105.12 | 8.66 / 13.85 |
| 10,000 | Jitter | baseline | 40 | 14.27 / 20.51 | 73.23 / 238.53 | 74.44 / 240.35 | 10.71 / 16.50 |
| 10,000 | Jitter | candidate | 40 | 14.80 / 18.42 | 67.71 / 88.73 | 68.92 / 89.91 | 8.33 / 11.37 |

Earlier checkpointing now won 34/40 and 31/40 pairs. Median reads
fell from 8.83 to 4.25 ms and 10.96 to 4.72 ms. Median CPU fell from
135.45 to 115.81 ms and 131.48 to 113.08 ms respectively. Cold exit
increased from 137 to 182 ms and 125 to 183 ms. One cold sample per
arm, followed by 40 fresh edits. The initial checkpoint is a cost
for projects with few subsequent edits.

Finally compare the driver's separate four-shard directory and
8,192-publication checkpoint against d7d0a2e56 with the same sysroot.
The general-purpose Jitter store retains its existing directory, 16
shards and threshold. The driver starts cold once on upgrade.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 10 | 18.48 / 25.09 | 98.74 / 140.87 | 100.21 / 142.51 | 11.71 / 15.31 |
| 100 | AOT | candidate | 10 | 18.21 / 22.27 | 98.60 / 379.33 | 99.90 / 385.73 | 9.52 / 41.92 |
| 100 | Jitter | baseline | 10 | 18.10 / 21.90 | 84.08 / 111.01 | 85.29 / 112.62 | 11.53 / 14.89 |
| 100 | Jitter | candidate | 10 | 16.89 / 33.00 | 76.53 / 108.75 | 77.76 / 109.93 | 10.18 / 12.87 |
| 10,000 | AOT | baseline | 40 | 15.92 / 26.62 | 95.48 / 167.68 | 96.94 / 174.31 | 12.65 / 42.02 |
| 10,000 | AOT | candidate | 40 | 16.85 / 26.08 | 90.52 / 122.13 | 91.93 / 123.39 | 8.68 / 16.79 |
| 10,000 | Jitter | baseline | 40 | 15.57 / 20.73 | 80.70 / 105.44 | 82.04 / 106.68 | 13.32 / 16.03 |
| 10,000 | Jitter | candidate | 40 | 15.89 / 20.42 | 72.93 / 89.56 | 74.18 / 90.90 | 9.48 / 15.48 |
| 100,000 | AOT | baseline | 10 | 15.20 / 21.95 | 93.98 / 735.29 | 95.21 / 740.40 | 9.47 / 50.48 |
| 100,000 | AOT | candidate | 10 | 14.96 / 19.88 | 79.61 / 101.63 | 80.78 / 102.88 | 7.49 / 8.70 |
| 100,000 | Jitter | baseline | 10 | 16.26 / 62.92 | 91.36 / 733.18 | 92.65 / 734.62 | 11.57 / 16.79 |
| 100,000 | Jitter | candidate | 10 | 16.24 / 25.83 | 72.94 / 86.67 | 74.52 / 87.91 | 9.08 / 13.94 |
| 10,000 | AOT | baseline warm | 20 | — | 42.92 / 50.31 | 44.18 / 51.56 | 140.23 |
| 10,000 | AOT | candidate warm | 20 | — | 41.96 / 90.42 | 43.14 / 157.81 | 150.77 |
| 10,000 | Jitter | baseline warm | 20 | — | 14.73 / 17.98 | 15.80 / 19.49 | 125.59 |
| 10,000 | Jitter | candidate warm | 20 | — | 15.16 / 25.81 | 16.26 / 26.91 | 163.48 |

At 10K the compact layout won 28/40 AOT and 32/40 Jitter pairs.
Median aggregate read time fell from 10.16 to 4.33 ms and 12.91
to 4.95 ms. Preparation now took 1.16 and 1.26 ms, overlapping
other work. First reads took 0.91 and 0.94 ms. Median CPU fell from
144.13 to 125.05 ms and 142.42 to 124.73 ms. The remaining cost
includes 44 and 50 reads at the median. Unchanged payload sizes and
sub-millisecond envelope conversion suggest prioritizing request
round trips. The 3 ms aggregate read gate remains open.

At 100K both runners won 10/10. Median aggregate reads fell from
15.93 to 4.39 ms and 25.28 to 5.79 ms. Repeat with the executables
in reverse order. The table below labels the versions by layout
as above. The compact layout is still the candidate.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100,000 | AOT | baseline repeat | 10 | 15.80 / 24.73 | 105.06 / 725.74 | 106.31 / 734.52 | 11.74 / 58.79 |
| 100,000 | AOT | candidate repeat | 10 | 15.40 / 28.71 | 94.62 / 121.57 | 95.98 / 122.85 | 7.95 / 26.60 |
| 100,000 | Jitter | baseline repeat | 10 | 18.24 / 98.89 | 97.84 / 224.76 | 99.16 / 225.70 | 12.30 / 17.38 |
| 100,000 | Jitter | candidate repeat | 10 | 15.23 / 20.51 | 80.60 / 166.40 | 81.97 / 175.43 | 10.98 / 174.78 |

Both won 9/10 in reverse order. For both orders combined, median
cold completion plus exit at 100K fell from 23.92 to 23.11 s for AOT
and 23.26 to 21.77 s for Jitter (two cold samples per version).

At 10K repeat six additional cold builds per runner, swapping the
executable order each time and following each with one fresh edit.
The first seven pairs had median cold completion plus exit of
1,699 versus 2,098 ms for AOT and 1,882 versus 1,912 ms for Jitter.
An additional 12 AOT pairs with `--runner aot` measured 1,788 versus
1,936 ms. Pooled over 19 AOT pairs the median paired change was
+111 ms through exit, including a +24 ms median paired exit change.
Median paired CPU grew 109 ms. The compiler reached first result
81 ms later at the paired median, before the checkpoint. The seven
Jitter pairs had median paired changes of −90 ms through exit and
+48 ms at exit alone. The differences of marginal medians and the
median of paired differences need not agree.

This trades more cold work for faster subsequent edits at 10K.
Retain the layout for now and keep the M31 cold throughput gate open.
Measure cold publication, scheduling and shutdown independently before
closing it. A cold-only project may never recover this cost. The
threshold still cannot bound WAL replay over many short processes.

The 20-pair warm series showed a higher p95. Repeat at two sizes.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline warm | 60 | — | 32.78 / 52.09 | 34.30 / 53.25 | 12.53 |
| 100 | AOT | candidate warm | 60 | — | 33.81 / 71.47 | 35.13 / 72.96 | 10.65 |
| 100 | Jitter | baseline warm | 60 | — | 8.20 / 13.57 | 9.36 / 14.70 | 18.01 |
| 100 | Jitter | candidate warm | 60 | — | 8.22 / 18.25 | 9.38 / 19.36 | 17.34 |
| 10,000 | AOT | baseline warm | 60 | — | 44.25 / 55.05 | 45.42 / 56.18 | 176.32 |
| 10,000 | AOT | candidate warm | 60 | — | 44.80 / 60.61 | 46.21 / 61.76 | 176.12 |
| 10,000 | Jitter | baseline warm | 60 | — | 16.32 / 20.83 | 17.51 / 22.41 | 165.83 |
| 10,000 | Jitter | candidate warm | 60 | — | 16.68 / 22.83 | 17.78 / 24.01 | 198.29 |

The warm 10K repeat had paired changes of +0.94 ms for AOT and
−0.13 ms for Jitter. Both runners still pay for selecting and checking
unchanged external module syntax in live filesystem discovery.

All 35 workloads passed on both runners. The previous layout tripped
the new four-shard limit for each. All 52 selected driver and 13 store
tests passed, including reopens with a different owner count.

### M30 — unchanged external syntax in live module discovery

In the two-module fixture, production and test loads both repeated
configuration selection, declaration ordinal collection and visibility
validation on all helper declarations. Save the previous checked
projection for ordinary external leaves. Refresh module registration
including current parent visibility and declaration positions even on
a hit. Share ordinal slices across clones and copy on position changes.
No filesystem metadata shortcut. Live calls must still read and compare
unannounced disk changes. The pinned fresh path uses its existing
component records.

Compare c0dc0ea8e with the new loader on CPUs 0–3. Prepare separate
sysroots and independent stores. Use
`taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --baseline-sysroot BASE_ROOT --jobs 2 --edit-method --modules --ranges --functions N --samples COUNT`
with PROVERB_SYSROOT set to the candidate root. Add `--fresh` for the
10K fresh control. Each row gives median / nearest-rank p95 in ms.
Live series have one exit after the last request.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline warm | 60 | — | 30.46 / 40.06 | 31.68 / 41.24 | 11.63 |
| 100 | AOT | candidate warm | 60 | — | 30.46 / 41.83 | 31.74 / 49.80 | 11.45 |
| 100 | Jitter | baseline warm | 60 | — | 7.12 / 10.63 | 8.12 / 11.71 | 14.48 |
| 100 | Jitter | candidate warm | 60 | — | 7.33 / 12.52 | 8.38 / 13.56 | 17.47 |
| 10,000 | AOT | baseline warm | 60 | — | 42.92 / 56.24 | 44.06 / 57.45 | 221.77 |
| 10,000 | AOT | candidate warm | 60 | — | 37.03 / 44.60 | 38.25 / 55.25 | 187.01 |
| 10,000 | Jitter | baseline warm | 60 | — | 13.82 / 21.32 | 14.91 / 22.39 | 157.95 |
| 10,000 | Jitter | candidate warm | 60 | — | 8.02 / 10.13 | 9.04 / 11.31 | 167.91 |
| 100,000 | AOT | baseline warm | 20 | — | 153.58 / 178.49 | 154.83 / 178.88 | 1741.70 |
| 100,000 | AOT | candidate warm | 20 | — | 76.93 / 100.27 | 79.02 / 101.56 | 1701.92 |
| 100,000 | Jitter | baseline warm | 20 | — | 91.67 / 117.40 | 92.96 / 118.56 | 1801.82 |
| 100,000 | Jitter | candidate warm | 20 | — | 13.58 / 18.24 | 14.60 / 19.23 | 1798.84 |
| 10,000 | AOT | baseline | 40 | 16.96 / 27.03 | 91.13 / 143.46 | 92.44 / 144.98 | 8.75 / 17.09 |
| 10,000 | AOT | candidate | 40 | 16.74 / 23.77 | 89.50 / 152.75 | 90.77 / 154.06 | 9.11 / 15.82 |
| 10,000 | Jitter | baseline | 40 | 17.16 / 24.11 | 77.89 / 100.13 | 79.79 / 105.87 | 10.50 / 17.44 |
| 10,000 | Jitter | candidate | 40 | 16.55 / 24.04 | 72.71 / 93.46 | 73.91 / 96.84 | 10.12 / 15.31 |

At 100 functions paired changes were −0.11 ms AOT and +0.40 ms
Jitter. At 10K warm AOT won 54/60, Jitter 60/60. Median total module
loading fell from 6.42 to 0.26 ms for AOT and 6.25 to 0.22 ms for
Jitter. Both won all 20 pairs at 100K. Module loading fell from
76.77 to 1.08 ms and 77.76 to 1.10 ms. At 100K Jitter median peak
driver RSS was 2,272 versus 2,273 MiB. The two check phases together
still grew about 4 ms from 10K to 100K, despite similar inner checker
times. AOT object preparation took 43.91 ms at 100K. In particular
`cranelift_objects` still indexes all declaration locations and hashes
the complete function ABI directory. The 10K warm Jitter timing gate
is met in this run. The scaling gate remains open.

The fresh control uses the pinned path. AOT won 23/40 with a higher
p95, Jitter 28/40. Median process-tree CPU changed from 131.13 to
126.97 ms and 132.59 to 128.30 ms. The new leaf cache has no prior
generation on fresh requests. These variations do not establish a
fresh improvement. Median Jitter checking and erasure across targets
were 12.07 and 12.49 ms versus 0.84 and 0.11 ms warm.

The package fixture exhausted disk space while creating 200 copies
of the corpus. Recorded `xtask bench --record --only small` on both
sides after cleaning Cargo outputs. The single and parallel Chapter 13
check times were 107.43 / 89.05 and 93.73 / 84.88 ms. This control
does not exercise package discovery. All 69 syntax and resolver tests
and 35 incremental workloads for both runners passed. Both old traces
failed the new external projection work check as expected.

### M28 — sibling erasure over identical concrete layouts

The method fixture adds a struct and an enum. Previously either one
disabled all sharing between the production and test links. Validate
the ordered extension of each table against the exact publication
being consumed. Reject store-relative types, type parameters, own models,
custom drop methods, new traits and new implementations. Keep the
existing frozen prefix, target, specialization, argument and import
checks. Copy only the two client declaration suffixes at publication.
A failed link cannot publish. Each target still checks Core and relocates
every reachable import independently.

Compare b29521db7 with this change on CPUs 0–3, two jobs, same prepared
sysroot, independent populated Gravel stores, warm OS caches. Run
`taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --jobs 2 --edit-method --modules --ranges --fresh --functions N --samples COUNT`.
Omit `--fresh` for live controls. Times in ms, median / nearest-rank
p95. Exit is separate from completion and occurs once per live series.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 17.16 / 28.43 | 91.00 / 101.32 | 92.31 / 102.80 | 8.71 / 21.13 |
| 100 | AOT | candidate | 8 | 16.15 / 39.64 | 90.93 / 540.55 | 92.44 / 542.23 | 9.15 / 16.72 |
| 100 | Jitter | baseline | 8 | 17.71 / 19.25 | 76.72 / 92.74 | 78.08 / 93.91 | 10.95 / 15.72 |
| 100 | Jitter | candidate | 8 | 18.40 / 21.91 | 76.16 / 103.56 | 77.68 / 105.02 | 9.64 / 13.18 |
| 10,000 | AOT | baseline | 40 | 16.63 / 20.84 | 90.50 / 126.14 | 91.81 / 136.13 | 9.00 / 36.64 |
| 10,000 | AOT | candidate | 40 | 16.32 / 22.84 | 89.43 / 112.38 | 90.96 / 117.78 | 8.55 / 11.69 |
| 10,000 | Jitter | baseline | 40 | 17.89 / 32.19 | 79.99 / 102.55 | 81.27 / 105.91 | 9.78 / 20.14 |
| 10,000 | Jitter | candidate | 40 | 17.52 / 24.34 | 78.01 / 104.11 | 79.18 / 105.50 | 9.47 / 16.97 |
| 100,000 | AOT | baseline | 8 | 16.54 / 21.68 | 88.05 / 103.58 | 89.38 / 104.90 | 8.30 / 9.43 |
| 100,000 | AOT | candidate | 8 | 16.70 / 233.19 | 94.77 / 515.06 | 96.24 / 516.06 | 8.71 / 43.72 |
| 100,000 | Jitter | baseline | 8 | 14.79 / 16.23 | 70.39 / 74.90 | 71.67 / 76.15 | 8.54 / 10.39 |
| 100,000 | Jitter | candidate | 8 | 15.18 / 17.76 | 65.66 / 68.84 | 67.30 / 70.34 | 7.91 / 8.63 |
| 100 | AOT | baseline warm | 30 | — | 30.63 / 42.23 | 31.79 / 43.53 | 9.82 |
| 100 | AOT | candidate warm | 30 | — | 30.09 / 48.66 | 31.21 / 50.58 | 10.94 |
| 100 | Jitter | baseline warm | 30 | — | 6.80 / 12.97 | 7.73 / 14.19 | 9.06 |
| 100 | Jitter | candidate warm | 30 | — | 6.84 / 14.22 | 7.90 / 14.52 | 9.29 |
| 10,000 | AOT | baseline warm | 30 | — | 37.10 / 49.40 | 38.45 / 50.76 | 216.34 |
| 10,000 | AOT | candidate warm | 30 | — | 37.66 / 484.37 | 39.32 / 489.71 | 151.81 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.62 / 20.83 | 9.70 / 22.01 | 139.48 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.82 / 44.12 | 10.07 / 45.28 | 184.88 |

At 10K the projected test target lowered 11 instead of 569 instances.
The 558 hits left production at 561 lowerings. Both baseline traces
failed the new budget of 16, and all 40 candidate revisions per runner
passed. Across both targets, median erasure fell from 12.83 to 11.51 ms
for Jitter and 12.66 to 11.33 ms for AOT. Process tree CPU went from
132.64 to 127.00 and 125.83 to 120.88 ms respectively. Peak driver
RSS rose by about 0.8 MiB in both cases. Jitter checking alone still
cost 12.25 ms. The median paired change in first result was −3.42 ms
for Jitter (28/40 faster) and −0.88 ms for AOT (24/40 faster).

The 8-pair p95 is the maximum. Several fresh outliers exceeded 350 ms
on both binaries at 10K across different phases, including production
load, object generation and linking. Two warm candidate AOT requests
spent over 410 ms in object generation. Retain these observations and
repeat the warm control for 100 pairs.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline warm | 100 | — | 35.77 / 46.71 | 37.00 / 47.86 | 135.75 |
| 10,000 | AOT | candidate warm | 100 | — | 35.50 / 44.87 | 36.84 / 46.11 | 159.93 |
| 10,000 | Jitter | baseline warm | 100 | — | 7.45 / 11.26 | 8.49 / 12.56 | 167.67 |
| 10,000 | Jitter | candidate warm | 100 | — | 7.77 / 11.67 | 8.86 / 13.20 | 171.00 |

The large AOT p95 difference did not recur. Paired median changes
were +0.28 ms AOT and +0.02 ms Jitter. No warm speedup established.
Cold 10K controls were single observations per binary and runner.
First result plus exit was 1,937 + 182 to 1,860 + 186 ms for AOT and
1,573 + 205 to 1,633 + 175 ms for Jitter. Cold throughput remains open.

The before and after small benchmark controls used
`xtask bench --record --only small` given limited disk space.
Serial and parallel erasure took 4.09 / 2.88 and 3.68 / 2.14 ms.
This fixture does not exercise sibling reuse.

### M28 — keep the admitted library under client inductives

A temporary release probe before this change split the time within
`check_program_bodies` and `link_with`. On the fresh two-module method
case at 100 functions, the per-target median for admitting inductives
was about 1 ms, followed by 0.5–0.6 ms rebuilding the checked definition
directory. Declaration checks and local jobs cost another 1.2–1.3 ms
each. Erasure discovery and relocation together took about 5 ms in
production and 3.4 ms in tests. The probe included clock and logging
overhead. The comparisons below use uninstrumented binaries.

After exact prefix and store validation, start with just the admitted
inductive namespace. Check new blocks before making any definitions
visible. Restore reservations and probe the checked directory for the
names introduced by those blocks, including constructor and auxiliary
recursor names. Only collisions require scanning for the first error in
declaration order. Share the checked directory across forks. Loaded terms
and proof caches remain local. Copying the existing inductive tables is
still a fixed cost. Sharing the definition list also requires certificate
identity to include the inductives and reservations.

Compare e717578d7 against this revision on CPUs 0–3 with two jobs, warm
OS caches, independent populated Gravel stores and separate prepared
sysroots. Run
`taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --baseline-sysroot BASE_ROOT --jobs 2 --edit-method --modules --ranges --fresh --functions N --samples COUNT`
with PROVERB_SYSROOT set to the candidate root. Omit `--fresh` for live
controls. Median / nearest-rank p95 in ms. Exit follows completion, once
per live series.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 17.21 / 23.68 | 90.57 / 103.93 | 92.06 / 106.75 | 7.97 / 14.25 |
| 100 | AOT | candidate | 8 | 18.13 / 39.01 | 82.73 / 737.79 | 84.18 / 738.80 | 8.03 / 10.84 |
| 100 | Jitter | baseline | 8 | 16.60 / 55.81 | 70.77 / 580.96 | 72.11 / 583.39 | 9.47 / 13.51 |
| 100 | Jitter | candidate | 8 | 16.71 / 19.60 | 68.16 / 106.84 | 69.63 / 108.08 | 9.77 / 14.39 |
| 10,000 | AOT | baseline | 40 | 16.28 / 29.00 | 82.50 / 134.24 | 83.77 / 135.44 | 7.90 / 11.41 |
| 10,000 | AOT | candidate | 40 | 15.88 / 21.70 | 79.16 / 123.84 | 80.50 / 125.58 | 7.86 / 12.84 |
| 10,000 | Jitter | baseline | 40 | 15.38 / 22.11 | 68.77 / 298.69 | 70.16 / 299.67 | 8.72 / 12.35 |
| 10,000 | Jitter | candidate | 40 | 15.93 / 19.60 | 67.15 / 80.16 | 68.43 / 81.46 | 8.52 / 11.02 |
| 100,000 | AOT | baseline | 8 | 17.70 / 221.62 | 87.32 / 818.38 | 88.76 / 819.20 | 8.57 / 11.90 |
| 100,000 | AOT | candidate | 8 | 17.34 / 26.25 | 85.75 / 109.15 | 87.11 / 116.45 | 7.73 / 83.32 |
| 100,000 | Jitter | baseline | 8 | 17.68 / 181.44 | 79.76 / 365.51 | 80.95 / 366.21 | 10.07 / 13.21 |
| 100,000 | Jitter | candidate | 8 | 17.34 / 21.96 | 77.92 / 186.78 | 79.33 / 193.67 | 9.33 / 88.79 |
| 100 | AOT | baseline warm | 30 | — | 34.12 / 47.44 | 35.24 / 71.79 | 10.76 |
| 100 | AOT | candidate warm | 30 | — | 33.60 / 57.34 | 35.01 / 57.40 | 10.30 |
| 100 | Jitter | baseline warm | 30 | — | 6.56 / 10.23 | 7.64 / 11.08 | 11.77 |
| 100 | Jitter | candidate warm | 30 | — | 6.81 / 8.27 | 7.92 / 9.34 | 15.64 |
| 10,000 | AOT | baseline warm | 30 | — | 38.25 / 49.73 | 39.65 / 55.13 | 824.59 |
| 10,000 | AOT | candidate warm | 30 | — | 38.72 / 81.24 | 40.28 / 82.98 | 187.75 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.11 / 10.91 | 9.35 / 12.38 | 171.78 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.50 / 11.01 | 8.61 / 12.67 | 636.61 |

At 10K median combined Core checking fell from 11.51 to 8.05 ms
for fresh Jitter and 10.47 to 7.23 ms for AOT. Median first-result
paired changes were −3.34 and −2.77 ms respectively. Process tree
CPU fell from 121.32 to 116.56 and 115.42 to 113.02 ms. All 40 paired
revisions per runner respected the existing work budgets. At 100K,
Core checking took 8.62 ms for Jitter and 7.29 for AOT. The Jitter
10K to 100K growth includes Gravel reads from 5.29 to 8.61 ms and
erasure from 10.67 to 12.74 ms. Large tails remain on both binaries,
including three baseline Jitter outliers above 290 ms at 10K. The
warm AOT p95 increased, with two successive candidate requests over
80 ms, the first spending 316 ms on objects. The 30-pair warm AOT
median paired change was −0.24 ms. Exit outliers affected both builds.

Cold first result plus exit at 10K was 1,588 + 164 to 1,774 + 172 ms
for AOT and 1,586 + 155 to 1,431 + 162 ms for Jitter. At 100K it was
20.25 + 1.76 to 20.53 + 1.71 seconds for AOT and 20.41 + 1.89 to
21.62 + 1.69 seconds for Jitter. Single cold observations do not
establish throughput parity. Keep the M31 gate open.

With limited disk space, recorded the small control on both sides with
`xtask bench --record --only small`. Serial and parallel Core checking
took 109.88 / 113.92 ms before and 104.31 / 91.19 ms after. The paired
session benchmark exercises the library extension path directly.

### M25 — split Core restore and budget image hashing

The prepared 64-bit image stored a single 501,015-byte Core program.
Keep the same postcard representation of ordinary bodies but move them
out of the declaration table. Use the frontend's two-part envelope for
both pairs of tables. A checksum covers the boundary and contents.
Validate each table against the frozen terms independently, reject
trailing bytes and join both before admission. No raw Rust object
layouts or change to what the toolchain trusts. A changed stamp triggers
a one-time rebuild. This still constructs the entire runtime program.

The first experiment put declarations and closed definition indexing
on one worker and bodies with the elaborator on the other. Over 40 pairs
at 10K, Jitter initialization fell from 16.39 to 15.81 ms, yet median
paired first result rose 1.01 ms and p95 went from 79.46 to 157.15 ms.
The worker handling ordinary bodies took about 5.75 ms on bodies alone
and 1.52 ms on elaboration. Decoding the header took 2.73 ms.
The second experiment groups the smaller tables together.

A separate release probe launched a fresh process for each observation
and raced standard prefix and library loading against a hash of the same
driver binary. Randomize worker counts in each of 40 rounds. On CPUs 0–3
median elapsed times with one through four hashing workers were
15.75, 16.80, 16.21 and 17.82 ms. A repeat gave 15.76, 15.49, 15.35
and 16.24. A diagnostic run omitting the hash took 11.46 and 10.70 ms.
Every real driver run hashes the complete executable.

Compare a88fd5d4c with the second experiment on CPUs 0–3. Use separate
prepared sysroots and independent populated stores, warm OS caches.
Run `taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --baseline-sysroot BASE_ROOT --jobs 2 --edit-method --modules --ranges --fresh --functions N --samples COUNT`
with PROVERB_SYSROOT pointing to the candidate's root. For warm controls
omit `--fresh`. Median / nearest-rank p95 in ms. Exit is measured
after completion and occurs once per live series.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 15.23 / 17.51 | 81.62 / 86.82 | 82.96 / 88.14 | 7.71 / 10.83 |
| 100 | AOT | candidate | 8 | 17.38 / 26.89 | 92.26 / 505.63 | 93.85 / 511.88 | 9.33 / 27.07 |
| 100 | Jitter | baseline | 8 | 18.12 / 36.73 | 84.29 / 584.84 | 85.66 / 589.96 | 10.75 / 28.74 |
| 100 | Jitter | candidate | 8 | 14.90 / 22.67 | 71.53 / 81.84 | 72.82 / 83.06 | 11.01 / 19.09 |
| 10,000 | AOT | baseline | 40 | 16.43 / 25.09 | 85.08 / 98.36 | 86.43 / 99.66 | 8.06 / 10.53 |
| 10,000 | AOT | candidate | 40 | 15.69 / 27.86 | 85.72 / 334.65 | 87.64 / 335.54 | 8.30 / 12.46 |
| 10,000 | Jitter | baseline | 40 | 18.10 / 25.18 | 81.27 / 126.79 | 82.92 / 128.67 | 10.85 / 39.99 |
| 10,000 | Jitter | candidate | 40 | 16.59 / 24.87 | 80.29 / 170.44 | 81.76 / 178.61 | 10.35 / 39.65 |
| 100,000 | AOT | baseline | 8 | 17.51 / 30.24 | 88.64 / 151.30 | 89.95 / 152.60 | 8.19 / 9.79 |
| 100,000 | AOT | candidate | 8 | 15.13 / 65.56 | 90.62 / 369.57 | 92.11 / 369.63 | 8.18 / 49.16 |
| 100,000 | Jitter | baseline | 8 | 19.62 / 23.24 | 81.86 / 102.75 | 83.13 / 104.00 | 10.77 / 21.51 |
| 100,000 | Jitter | candidate | 8 | 17.20 / 113.63 | 87.55 / 313.46 | 88.87 / 313.89 | 12.12 / 84.81 |
| 100 | AOT | baseline warm | 30 | — | 35.43 / 65.94 | 37.00 / 67.65 | 30.89 |
| 100 | AOT | candidate warm | 30 | — | 38.12 / 187.81 | 39.57 / 204.24 | 98.03 |
| 100 | Jitter | baseline warm | 30 | — | 7.10 / 15.11 | 8.32 / 16.05 | 11.87 |
| 100 | Jitter | candidate warm | 30 | — | 7.55 / 13.54 | 8.93 / 17.23 | 9.39 |
| 10,000 | AOT | baseline warm | 30 | — | 39.74 / 65.29 | 40.89 / 66.44 | 177.89 |
| 10,000 | AOT | candidate warm | 30 | — | 41.05 / 69.53 | 42.32 / 70.16 | 181.39 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.50 / 15.77 | 8.59 / 28.74 | 170.71 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.69 / 46.20 | 8.64 / 47.25 | 191.39 |

The 40-pair run improved initialization but median paired first result
rose 2.57 ms for AOT and 1.18 ms for Jitter. Repeat with 100 pairs,
swapping both executables and sysroots on the command line to reverse
the first launch. Labels below follow the binaries.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 10,000 | AOT | baseline repeat | 100 | 15.56 / 22.90 | 78.92 / 121.05 | 80.26 / 122.53 | 7.44 / 17.84 |
| 10,000 | AOT | candidate repeat | 100 | 14.54 / 24.78 | 78.32 / 138.78 | 79.70 / 152.46 | 7.49 / 19.27 |
| 10,000 | Jitter | baseline repeat | 100 | 16.39 / 29.44 | 68.88 / 171.04 | 70.36 / 172.21 | 8.96 / 13.07 |
| 10,000 | Jitter | candidate repeat | 100 | 14.33 / 23.73 | 64.53 / 98.64 | 65.75 / 100.05 | 8.50 / 11.71 |

Across all 140 pairs, Jitter median initialization went from 16.99 to
15.09 ms, with 99 wins. Identity took longer (12.61 to 13.63 ms) while
frontend restoration took less time (11.93 to 9.76 ms). First result
went from 73.54 to 71.26 ms, p95 from 171.04 to 112.45 ms and median
time through exit from 85.13 to 82.32 ms. Median process tree CPU went
from 126.79 to 121.98 ms. AOT initialization went from 15.93 to 14.84 ms
with 86 wins. First result held at 80.68 ms. Median through exit rose
from 89.39 to 90.51 ms and CPU from 112.88 to 112.96 ms. Keep AOT p95
open. It rose from 114.93 to 150.93 ms. The two binaries had spikes
in different phases including production load, checking and linking.
The 95th percentile of AOT linking alone was 29.12 to 29.39 ms.

Cold 10K controls varied with launch order. AOT first result plus exit
went from 1,991 + 170 to 2,161 + 186 ms and in the repeat from
1,760 + 154 to 1,408 + 168 ms. Jitter went from 1,423 + 198 to
1,695 + 244 ms and in the repeat from 1,314 + 152 to 1,579 + 143 ms.
These cold Jitter observations warrant more pairs before closing M31.
At 100K the cold Jitter result went the other way, from 24.08 + 2.11
to 21.36 + 1.85 seconds. AOT took 21.63 + 1.75 to 21.73 + 2.10 seconds.

Recorded `xtask bench --record --only small` due to limited disk space.
Serial and parallel Core checks were 128.35 / 164.53 ms before,
135.52 / 94.23 in the first experiment and 100.56 / 85.18 in the
second. This control does not isolate the loader.

Twelve additional 10K cold Jitter pairs used the same command with
`--runner jitter --samples 1`, measuring sample zero and swapping the
first binary each pair. First result median / p95 was 1,620 / 2,002
to 1,489 / 1,853 ms. Through exit it was 1,791 / 2,173 to 1,797 / 2,033
ms. Median paired cost through exit increased 50 ms with only 4/12
wins. Median paired process tree CPU increased 36 ms. There is no
demonstrated cold improvement.

### M28 — replay retained instances before dispatch

Compare 27c5da703 with replay after priority selection. Both use the
same entries, dependencies and relocation. Misses still go to workers.
The new scheduler test checks that hits can discover further hits and
misses, including a promoted child. The existing sibling tests change
real inputs and check fallback. The incremental suite limits lowering
in the projected test target to 16 instances.

Release driver with Jitter, prepared sysroots per binary, separate
populated Gravel stores and warm OS caches. Use the M25 command above
with two jobs on CPUs 0–3, two modules, method and range edits. Run
eight fresh pairs for the endpoints and 40 at 10K, then another 100
at 10K with the binaries reversed. Warm runs omit `--fresh`. Cells
show median / p95 ms. Exit is additional time after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 15.77 / 18.68 | 86.19 / 94.83 | 88.41 / 96.12 | 8.24 / 17.75 |
| 100 | AOT | candidate | 8 | 16.58 / 20.00 | 83.10 / 537.48 | 84.43 / 538.59 | 8.69 / 13.87 |
| 100 | Jitter | baseline | 8 | 15.78 / 18.69 | 65.47 / 70.29 | 66.91 / 71.65 | 9.57 / 12.35 |
| 100 | Jitter | candidate | 8 | 15.80 / 33.71 | 67.92 / 430.40 | 69.23 / 431.31 | 8.74 / 11.01 |
| 10,000 | AOT | baseline | 40 | 15.62 / 22.22 | 84.50 / 313.21 | 85.23 / 319.31 | 8.00 / 12.54 |
| 10,000 | AOT | candidate | 40 | 15.72 / 20.41 | 84.38 / 108.52 | 85.74 / 109.80 | 8.70 / 11.87 |
| 10,000 | Jitter | baseline | 40 | 15.48 / 20.34 | 68.94 / 83.46 | 70.02 / 84.63 | 9.15 / 13.22 |
| 10,000 | Jitter | candidate | 40 | 15.38 / 18.86 | 70.02 / 96.19 | 71.33 / 97.48 | 9.12 / 11.97 |
| 10,000 | AOT | baseline repeat | 100 | 15.32 / 22.61 | 81.26 / 125.33 | 83.10 / 142.95 | 8.03 / 10.94 |
| 10,000 | AOT | candidate repeat | 100 | 15.03 / 20.76 | 79.70 / 97.77 | 81.24 / 100.59 | 7.88 / 15.39 |
| 10,000 | Jitter | baseline repeat | 100 | 14.82 / 18.09 | 66.64 / 84.77 | 68.02 / 85.90 | 8.63 / 12.24 |
| 10,000 | Jitter | candidate repeat | 100 | 15.27 / 19.07 | 64.81 / 85.05 | 66.11 / 86.31 | 8.63 / 12.15 |
| 100,000 | AOT | baseline | 8 | 17.44 / 26.96 | 87.94 / 118.68 | 89.38 / 120.59 | 7.60 / 11.49 |
| 100,000 | AOT | candidate | 8 | 16.88 / 18.08 | 89.37 / 555.59 | 90.73 / 567.50 | 9.43 / 155.49 |
| 100,000 | Jitter | baseline | 8 | 14.50 / 16.52 | 69.69 / 106.77 | 71.45 / 109.68 | 9.46 / 54.56 |
| 100,000 | Jitter | candidate | 8 | 14.20 / 16.80 | 66.24 / 68.95 | 67.67 / 70.79 | 8.88 / 11.62 |
| 100 | AOT | baseline warm | 30 | — | 32.97 / 63.57 | 34.29 / 64.70 | 11.14 |
| 100 | AOT | candidate warm | 30 | — | 32.88 / 57.00 | 34.50 / 57.06 | 11.85 |
| 100 | Jitter | baseline warm | 30 | — | 6.93 / 7.83 | 7.95 / 8.96 | 11.02 |
| 100 | Jitter | candidate warm | 30 | — | 6.80 / 8.67 | 7.83 / 9.73 | 12.75 |
| 10,000 | AOT | baseline warm | 30 | — | 36.22 / 40.63 | 37.58 / 41.99 | 178.71 |
| 10,000 | AOT | candidate warm | 30 | — | 37.31 / 54.10 | 38.52 / 55.16 | 154.68 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.35 / 9.16 | 8.43 / 10.44 | 166.40 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.59 / 11.11 | 8.87 / 12.21 | 164.62 |

Across both launch orders, median combined erasure fell from 10.53
to 9.14 ms for AOT (105/140 wins) and 10.95 to 9.39 for Jitter
(119/140). The production pass remains a full miss. Median test check
including erasure fell from 9.06 to 7.53 ms for AOT and 8.93 to
7.49 for Jitter. The pooled AOT first result was 82.31 to 80.56 ms,
p95 154.24 to 101.82. Median through exit was 92.55 to 90.07 and
process tree CPU 115.05 to 112.98 ms.

Jitter first result was 67.80 to 66.22 ms with just 74/140 wins.
Median through exit was 78.30 to 76.72 and CPU 117.85 to 116.74 ms.
First result p95 rose from 84.77 to 91.62 even as erasure p95 fell
from 13.69 to 12.68. Within the slowest eight Jitter results, median
image time rose from 4.92 to 29.61 ms, children from 10.27 to 16.38
and test check from 11.74 to 24.89. The samples include large
outliers on both binaries. Keep tail and warm AOT regressions open.

Cold 10K first result plus additional exit in ms went from 1,783 + 200
to 1,692 + 205 for AOT and 1,701 + 169 to 1,306 + 168 for Jitter.
The repeat went from 1,786 + 169 to 1,837 + 174 for AOT and
1,527 + 176 to 1,542 + 157 for Jitter. Two pairs cannot establish
cold throughput. With limited disk space, recorded the small xtask
control only. Serial / parallel Core check was 108.91 / 101.98 to
109.09 / 77.15 ms and erase 3.45 / 2.68 to 3.30 / 3.29 ms.

### M26 — retain validated archive pages

The store now returns a slice of the response buffer after checking
the key, size and checksum. Directory and page hashes are still checked
before use. The archive can lend contiguous ranges directly to the
reader. Spanning reads and owned strings can still allocate. A view can
keep the larger backing allocation alive. The store tests cover pointer
identity, misplaced records, replacement and shutdown. The driver tests
cover single and split pages, missing branches and damage. Both runners
rejected a one-byte deficit injected into the new pinned-byte counter.

The initial 40-pair 10K comparison used different-length project paths.
The baseline read 158,518 bytes and the candidate read 166,714. Reversing
the tools for 100 pairs reversed the difference. The two modules store
absolute paths in each target. A byte per module shifted one additional
8 KiB page into the lookup set. This can affect prior comparisons of
paged archives on this branch. Treat small timing deltas with caution.
Commit 6bfa77a35 fixes the fixture and checks path lengths.

The following runs compare d995cbba6 and the new driver using the fixed
harness, separate stores, prepared sysroot and warm OS caches. Use
`taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --baseline-sysroot BASE_ROOT --jobs 2 --edit-method --modules --ranges --fresh --functions N --samples COUNT`
with release builds, omitting `--fresh` for warm runs. Cells are
median / p95 ms. Exit measures additional time after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 15.55 / 20.40 | 83.22 / 131.41 | 84.53 / 133.21 | 8.73 / 9.63 |
| 100 | AOT | candidate | 8 | 16.21 / 25.69 | 97.04 / 104.73 | 98.41 / 106.76 | 8.54 / 11.53 |
| 100 | Jitter | baseline | 8 | 17.34 / 26.51 | 74.63 / 91.79 | 75.90 / 93.59 | 11.15 / 21.81 |
| 100 | Jitter | candidate | 8 | 15.28 / 21.46 | 67.99 / 97.66 | 69.34 / 98.70 | 9.39 / 18.70 |
| 10,000 | AOT | baseline | 100 | 16.35 / 24.85 | 89.99 / 238.03 | 91.27 / 239.50 | 9.74 / 28.24 |
| 10,000 | AOT | candidate | 100 | 16.62 / 29.67 | 92.06 / 131.03 | 93.86 / 132.50 | 8.90 / 12.41 |
| 10,000 | Jitter | baseline | 100 | 15.51 / 22.09 | 67.29 / 203.55 | 68.65 / 213.03 | 9.41 / 13.76 |
| 10,000 | Jitter | candidate | 100 | 15.66 / 22.01 | 68.70 / 85.16 | 69.99 / 86.67 | 9.50 / 13.98 |
| 100,000 | AOT | baseline | 8 | 15.38 / 20.69 | 85.97 / 107.98 | 87.74 / 109.35 | 7.95 / 12.14 |
| 100,000 | AOT | candidate | 8 | 17.75 / 29.42 | 93.10 / 1113.22 | 94.60 / 1114.33 | 8.75 / 11.02 |
| 100,000 | Jitter | baseline | 8 | 14.50 / 19.79 | 66.17 / 72.78 | 67.33 / 74.06 | 8.85 / 13.36 |
| 100,000 | Jitter | candidate | 8 | 15.30 / 20.30 | 66.92 / 79.16 | 68.19 / 80.48 | 8.39 / 10.84 |
| 100 | AOT | baseline warm | 30 | — | 35.70 / 47.66 | 36.90 / 49.04 | 12.68 |
| 100 | AOT | candidate warm | 30 | — | 36.76 / 107.69 | 38.63 / 121.08 | 13.50 |
| 100 | Jitter | baseline warm | 30 | — | 8.75 / 13.33 | 9.88 / 14.48 | 11.23 |
| 100 | Jitter | candidate warm | 30 | — | 8.72 / 12.87 | 9.88 / 14.88 | 19.28 |
| 10,000 | AOT | baseline warm | 30 | — | 40.09 / 119.88 | 42.10 / 121.23 | 197.29 |
| 10,000 | AOT | candidate warm | 30 | — | 40.88 / 56.32 | 42.66 / 57.88 | 793.61 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.27 / 22.07 | 9.49 / 23.18 | 171.87 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.63 / 17.28 | 9.67 / 23.35 | 206.67 |

At 10K both drivers read 166,714 archive bytes on each edit. Median
point counts held at 44 AOT and 50 Jitter. All archive bytes in the
new driver came from pinned responses. Median envelope decoding and
conversion fell from 0.204 to 0.148 ms AOT and 0.231 to 0.180 Jitter.
Peak driver RSS stayed near 68.5 MiB. Median aggregate read time rose
from 4.92 to 5.05 ms AOT and 5.43 to 5.87 Jitter. Waiting for responses
alone took 4.86 and 5.63 ms respectively. Reduce round trips next.

This is a copy reduction. Median first result regressed by 2.07 ms AOT
and 1.41 Jitter, with 48 and 41 wins in 100 pairs. Median times through
exit went from 103.34 to 102.58 and 79.08 to 80.62 ms. Median process
tree CPU went from 127.01 to 125.18 and 117.35 to 119.29 ms. Keep
latency and tail gates open despite lower p95 in this comparison.
Cold 10K first result plus exit went from 2,004 + 171 to 2,349 + 200
ms AOT and 1,877 + 188 to 2,172 + 176 ms Jitter. Each cold result is
a single observation. Limited local space allowed the small xtask
control. Serial / parallel Core check went from 125.09 / 95.03 to
110.83 / 97.03 ms and erase from 3.77 / 2.03 to 3.21 / 2.54 ms.

Archive byte counts matched per pair across all three sizes. The
100K candidate AOT maximum of 1,113 ms included 672 ms production
check and 204 ms test load. Aggregate cache reads took 55 ms. No major
faults or store errors were recorded. The cause remains unresolved.

### M26 — reuse resident source archive leaves

Compare b0aea027d to v7. Put the target-dependent edges last. The test
root still names its own directory and source revision. A same-position
production page can supply bytes only after independent traversal of
the test directory, matching the exact leaf digest and length. A probe
of the production archive never loads a branch. Unit tests cover changed
contents in the same slot, no read of a missing sibling branch, retained
storage after release and fallback after sibling expiration.

Use the preceding pinned archive command with the same prepared sysroot,
separate projects and populated stores. Release runs on CPUs 0–3 with
two jobs, warm OS caches and equal project path lengths. Cells show
median / p95 ms. Exit is additional time after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 14.38 / 16.04 | 76.44 / 150.95 | 77.88 / 159.77 | 7.98 / 128.37 |
| 100 | AOT | candidate | 8 | 14.56 / 33.56 | 74.81 / 134.77 | 76.13 / 136.03 | 7.68 / 8.61 |
| 100 | Jitter | baseline | 8 | 14.55 / 19.03 | 62.75 / 80.20 | 64.08 / 81.41 | 8.46 / 10.17 |
| 100 | Jitter | candidate | 8 | 14.80 / 15.74 | 59.66 / 67.78 | 60.82 / 69.40 | 8.03 / 14.03 |
| 10,000 | AOT | baseline | 100 | 15.17 / 25.90 | 80.82 / 132.64 | 82.39 / 134.02 | 8.16 / 30.23 |
| 10,000 | AOT | candidate | 100 | 15.17 / 25.77 | 79.62 / 118.04 | 81.12 / 119.56 | 7.92 / 10.98 |
| 10,000 | Jitter | baseline | 100 | 14.54 / 21.30 | 65.02 / 101.66 | 66.39 / 105.12 | 8.69 / 15.45 |
| 10,000 | Jitter | candidate | 100 | 14.75 / 20.62 | 64.68 / 97.47 | 65.86 / 98.91 | 8.47 / 13.16 |
| 100,000 | AOT | baseline | 8 | 15.09 / 19.02 | 89.88 / 161.01 | 91.21 / 166.25 | 7.61 / 87.28 |
| 100,000 | AOT | candidate | 8 | 14.97 / 212.00 | 84.34 / 713.89 | 85.71 / 714.41 | 8.68 / 13.60 |
| 100,000 | Jitter | baseline | 8 | 17.13 / 27.92 | 80.99 / 160.17 | 82.27 / 161.66 | 9.55 / 13.14 |
| 100,000 | Jitter | candidate | 8 | 16.17 / 136.10 | 75.47 / 573.62 | 76.86 / 574.69 | 12.01 / 40.05 |
| 100 | AOT | baseline warm | 30 | — | 33.22 / 148.87 | 34.49 / 161.06 | 15.09 |
| 100 | AOT | candidate warm | 30 | — | 34.78 / 47.36 | 35.86 / 48.53 | 13.19 |
| 100 | Jitter | baseline warm | 30 | — | 11.62 / 49.68 | 12.79 / 51.14 | 19.65 |
| 100 | Jitter | candidate warm | 30 | — | 11.43 / 57.88 | 12.72 / 59.39 | 18.97 |
| 10,000 | AOT | baseline warm | 30 | — | 38.50 / 60.70 | 40.43 / 62.02 | 161.74 |
| 10,000 | AOT | candidate warm | 30 | — | 38.86 / 224.29 | 40.18 / 225.07 | 199.39 |
| 10,000 | Jitter | baseline warm | 30 | — | 11.45 / 20.30 | 12.89 / 22.05 | 511.49 |
| 10,000 | Jitter | candidate warm | 30 | — | 11.03 / 18.25 | 12.36 / 19.54 | 261.38 |

Each 10K pair saved nine point reads. Seven leaves (57,344 bytes) came
from the production archive. The changed offsets also reduced the pages
needed in this fixture. Pinned response bytes fell from 166,714 to
93,008. Aggregate read medians fell from 4.30 to 3.78 ms AOT and 5.33
to 4.88 Jitter. Median paired first result improved by 1.75 ms AOT
(59/100 wins) and 0.25 ms Jitter (54/100). Median through exit went
from 90.62 to 90.29 ms AOT and 75.72 to 74.30 Jitter. Jitter through
exit p95 rose from 113.51 to 115.88 ms. Process tree CPU medians
went from 114.79 to 112.61 ms AOT and 114.02 to 114.41 Jitter.

Cold 10K first result plus additional exit went from 1,701 + 160 to
1,918 + 173 ms AOT and 1,558 + 166 to 2,026 + 242 Jitter. Repeat
eight times with fresh stores and `--samples 1`, reversing binary order
each time and measuring sample zero separately.

In these eight controls AOT median through exit went from 1,891 to
1,916 ms with a median paired change of −68 ms (five wins). Jitter
went from 1,778 to 1,939 ms with a median paired increase of 104 ms
(two wins) and 84 ms more paired CPU. Median paired store writes rose
4 ms for Jitter. Individual paired first-result changes ranged from
−414 to +315 ms, with large changes in both load and checking. Keep
the cold regression open. Small xtask control only due to local disk
space. Serial / parallel Core check went from 130.68 / 100.24 to
123.16 / 104.36 ms and erase from 4.77 / 2.79 to 4.29 / 2.73 ms.

At 100 functions both graphs fit in separate single pages and saved
no reads. At 100K every pair saved eight or nine reads. Jitter read
time still rose from 8.01 to 8.46 ms. The two highest first results
on the candidate included 133 ms launch and 212 ms initialization AOT,
150 and 136 ms Jitter, before opening either archive. Both 10K warm
Jitter medians exceeded the 10 ms target in this run. Warm AOT p95
also regressed. Neither case uses sibling page sharing.

### M28 — index library bodies with type admission work

On the first check against an exact library prefix, use the ordinary
admission visitor to record which ordinary and inline bodies write
trait values or tuples with proof fields. Later targets examine just
those library bodies plus every client body. Keep the original order
of ordinary library, ordinary client, inline library, inline client.
Both targets still normalize types in their own context, check tuple
structure and generate the declarations. The index belongs to the
admitted kernel and contains only positions. There is no persisted
judgment and no added work at image load. The new test compares sparse
and complete traversal including the malformed tuple case, with a
budget of four visited bodies for a 132-body example.

Compare eff31bae1 with the new driver. Use separate prepared sysroots
and stores, warm OS caches, release builds on CPUs 0–3 and two jobs.
`taskset -c 0-3 python3 perf/session.py CANDIDATE --baseline BASELINE --baseline-sysroot BASE_ROOT --jobs 2 --edit-method --modules --ranges --fresh --functions N --samples COUNT`.
Omit `--fresh` for warm runs. Cells are median / p95 ms. Exit is the
additional time after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 18.46 / 22.89 | 93.34 / 102.45 | 95.23 / 104.21 | 9.33 / 10.91 |
| 100 | AOT | candidate | 8 | 17.77 / 20.72 | 91.10 / 560.17 | 92.58 / 562.83 | 10.11 / 22.30 |
| 100 | Jitter | baseline | 8 | 17.73 / 19.93 | 73.62 / 505.02 | 75.08 / 507.08 | 10.09 / 14.04 |
| 100 | Jitter | candidate | 8 | 17.52 / 19.21 | 71.90 / 80.47 | 73.50 / 82.07 | 10.12 / 12.17 |
| 10,000 | AOT | baseline | 100 | 16.39 / 22.89 | 88.11 / 109.31 | 89.57 / 115.14 | 9.08 / 17.45 |
| 10,000 | AOT | candidate | 100 | 16.07 / 24.00 | 86.86 / 174.76 | 88.40 / 183.44 | 8.73 / 13.54 |
| 10,000 | Jitter | baseline | 100 | 15.58 / 25.08 | 69.34 / 119.14 | 70.68 / 120.99 | 9.39 / 15.58 |
| 10,000 | Jitter | candidate | 100 | 16.00 / 24.81 | 69.70 / 119.44 | 71.28 / 126.17 | 9.31 / 16.09 |
| 100,000 | AOT | baseline | 8 | 14.41 / 15.19 | 81.37 / 85.34 | 82.75 / 86.68 | 7.37 / 9.91 |
| 100,000 | AOT | candidate | 8 | 17.72 / 36.19 | 87.38 / 1012.18 | 88.63 / 1013.06 | 9.91 / 14.46 |
| 100,000 | Jitter | baseline | 8 | 16.50 / 31.59 | 69.65 / 88.96 | 70.90 / 90.22 | 9.10 / 15.56 |
| 100,000 | Jitter | candidate | 8 | 15.24 / 22.61 | 78.45 / 864.78 | 79.84 / 873.07 | 9.50 / 21.92 |
| 100 | AOT | baseline warm | 30 | — | 34.80 / 160.06 | 36.24 / 173.58 | 10.66 |
| 100 | AOT | candidate warm | 30 | — | 34.67 / 59.97 | 35.97 / 62.04 | 15.12 |
| 100 | Jitter | baseline warm | 30 | — | 8.38 / 26.73 | 9.60 / 27.88 | 13.95 |
| 100 | Jitter | candidate warm | 30 | — | 9.00 / 45.02 | 10.14 / 46.32 | 17.15 |
| 10,000 | AOT | baseline warm | 30 | — | 40.80 / 370.87 | 42.14 / 371.42 | 150.89 |
| 10,000 | AOT | candidate warm | 30 | — | 40.11 / 66.48 | 41.34 / 78.04 | 154.95 |
| 10,000 | Jitter | baseline warm | 30 | — | 9.81 / 17.80 | 11.41 / 19.10 | 191.63 |
| 10,000 | Jitter | candidate warm | 30 | — | 12.11 / 18.88 | 13.58 / 19.35 | 225.23 |

At 10K median production / test Core check went from 4.12 / 4.19
to 4.14 / 3.52 ms AOT and 4.41 / 4.01 to 4.54 / 3.35 Jitter.
Combined Core check medians fell from 8.42 to 7.72 ms AOT (79 of 100
wins) and 8.71 to 8.15 Jitter (68 wins). Combined check p95 went
from 11.89 to 11.30 AOT and 11.47 to 12.45 Jitter. First result
gains were mixed. Through exit medians went from 99.59 to 97.83 ms
AOT and 80.48 to 81.81 Jitter. Median process tree CPU went from 123.75
to 121.75 ms AOT and 122.38 to 122.59 Jitter. Keep the AOT tail, warm
Jitter and 100K regressions open. The sparse warm body path normally
bypasses this index. Cold 10K first result plus exit went from 1,769
+ 199 to 2,011 + 193 ms AOT and 1,965 + 206 to 1,962 + 204 Jitter.
One pair per runner cannot establish cold throughput.

Local disk space limited the recorded xtask control to small.
Serial / parallel Core check went from 116.09 / 116.85 to
128.45 / 86.45 ms, erase from 3.23 / 3.12 to 3.94 / 1.70 ms.

A 50-pair warm Jitter repeat at 10K with the executables and sysroots
reversed went from 9.29 / 13.79 to 8.13 / 12.40 ms median / p95.
The new build won 32 pairs. The first 30 pairs and this repeat disagree
on both direction and whether the new build meets the warm target.

### M24 — periodic delays during AOT comparisons

The six slowest candidate AOT edits at 10K spent their longest intervals
in different stages, including linking (235 ms), production checking
(232 ms) and test loading (307 ms). Requests over 175 ms recurred about
every 2.2 seconds in multiple comparisons, on both binaries and in both
runners. Repeat 100 AOT pairs with the binaries reversed and a separate
[probe on CPU 4](../perf/README.md#diagnosing-periodic-host-slowdowns).
Keep this experiment separate from the timings above.

Of 200 fresh edits, nine exceeded 175 ms. Each overlapped a probe using
at least three times its median thread CPU (159 µs). The median peak in
these nine was 10.94 times the median. Of 191 faster edits, 19 overlapped
a probe that slow and the median peak was 1.60 times the median. The
repeat went from 82.89 / 169.30 ms on eff31bae1 to 82.73 / 135.99 on
the new compiler. The observation is consistent with a shared host
slowdown. It cannot distinguish scheduling, frequency and other causes
or explain all differences. No sample was dropped or corrected.

### M28 — restore closed library roots with the checked source projection

Compare 17f098f68 with the new collector. Use the same prepared
sysroot, release compiler with Jitter, warm OS cache, two jobs and
CPUs 0–3. Alternate equal-length independent project paths. Run
`perf/session.py` with `--baseline`, `--edit-method --modules --ranges`
and the indicated function and sample counts, adding `--fresh` for
new processes. Each executable populates its own Gravel store. Figures
are median / p95 in ms. Exit measures the additional wait after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 17.88 / 21.52 | 93.55 / 115.82 | 95.29 / 117.32 | 9.80 / 12.46 |
| 100 | AOT | candidate | 8 | 20.80 / 25.32 | 94.36 / 640.04 | 95.57 / 641.55 | 8.36 / 11.58 |
| 100 | Jitter | baseline | 8 | 13.19 / 17.55 | 67.61 / 193.50 | 68.93 / 197.62 | 8.26 / 14.80 |
| 100 | Jitter | candidate | 8 | 16.97 / 26.36 | 62.12 / 85.86 | 63.43 / 87.26 | 6.54 / 8.35 |
| 10,000 | AOT | baseline | 100 | 16.26 / 28.37 | 89.51 / 166.89 | 90.74 / 169.00 | 9.53 / 15.03 |
| 10,000 | AOT | candidate | 100 | 15.88 / 21.31 | 77.26 / 99.27 | 79.01 / 100.61 | 7.36 / 12.96 |
| 10,000 | Jitter | baseline | 100 | 15.72 / 22.22 | 71.43 / 115.10 | 73.07 / 121.49 | 9.86 / 13.47 |
| 10,000 | Jitter | candidate | 100 | 15.28 / 21.36 | 61.74 / 87.90 | 63.05 / 89.45 | 8.09 / 12.49 |
| 100,000 | AOT | baseline | 8 | 15.91 / 23.69 | 88.65 / 989.76 | 89.99 / 990.24 | 9.17 / 15.92 |
| 100,000 | AOT | candidate | 8 | 16.07 / 19.13 | 73.98 / 86.65 | 75.60 / 87.88 | 7.30 / 13.26 |
| 100,000 | Jitter | baseline | 8 | 14.71 / 44.14 | 68.44 / 979.11 | 69.97 / 980.27 | 8.77 / 14.79 |
| 100,000 | Jitter | candidate | 8 | 18.02 / 22.00 | 61.49 / 76.06 | 62.74 / 77.30 | 6.57 / 9.01 |
| 100 | AOT | baseline warm | 30 | — | 36.59 / 324.75 | 38.26 / 332.11 | 24.00 |
| 100 | AOT | candidate warm | 30 | — | 35.97 / 158.78 | 37.23 / 166.81 | 156.03 |
| 100 | Jitter | baseline warm | 30 | — | 7.94 / 9.60 | 9.19 / 10.68 | 11.29 |
| 100 | Jitter | candidate warm | 30 | — | 7.96 / 12.15 | 9.00 / 13.33 | 11.45 |
| 10,000 | AOT | baseline warm | 30 | — | 39.64 / 51.02 | 41.02 / 51.44 | 210.45 |
| 10,000 | AOT | candidate warm | 30 | — | 39.89 / 54.63 | 41.17 / 56.31 | 208.16 |
| 10,000 | Jitter | baseline warm | 30 | — | 9.78 / 14.68 | 11.06 / 16.51 | 180.55 |
| 10,000 | Jitter | candidate warm | 30 | — | 10.88 / 13.60 | 12.41 / 14.89 | 203.07 |

At 10K the candidate won 88 AOT and 80 Jitter pairs. Combined erasure
fell from 10.71 to 3.45 ms AOT and 10.70 to 3.57 Jitter, winning 98
pairs for each. Production and test linked 3 and 14 instances instead
of 561 and 569. The test target lowers three more functions locally
after losing the production graph. Both still collect newly reachable
library instances. Combined Core checking took 7.63 and 8.03 ms.
The benchmark checks total instance counts across erasure, linking
and verification, including reused entries.

Through process exit, AOT went from 101.27 / 181.28 to 87.11 / 108.50 ms,
Jitter from 83.15 / 281.08 to 72.36 / 98.11. Process-tree CPU went from
127.89 to 106.83 ms AOT and 124.10 to 107.91 Jitter. Peak driver RSS was
about 68.5 MiB for both. Median aggregate cache reads were 3.60 and
5.34 ms. The initial cold runs went from 1,751 to 1,634 ms AOT and
2,396 to 2,143 ms Jitter. A single cold run per binary is inconclusive.

Warm Jitter at 10K missed the 10 ms gate. Median paired difference was
+0.28 ms with 15 of 30 wins. The projected path is inactive there.
Warm exit is one observation per session. At 100 functions AOT had
a 640 ms candidate outlier and lost 4 of 8 pairs. At 100K both baseline
p95s exceeded 970 ms. These eight-pair controls use the maximum for
p95. Keep the outliers and avoid conclusions about tail scaling.

The recorded small xtask control went from 113.88 / 91.92 to
111.19 / 88.38 ms serial / parallel checking. Erasure went from
4.35 / 4.17 to 3.49 / 1.68 ms. Available storage precluded a larger
xtask control.

### M25 — read ordinary library statements on demand

Compare 5889d1c68 with the indexed body image. Keep the release build,
two jobs and CPUs 0–3. Each binary has a matching prepared sysroot,
an independent project at an equal-length path, a warm OS cache and its
own populated Gravel store after sample zero. Use the previous M28
method-edit command with `--baseline-sysroot`. Alternate order for each
pair. Times are median / p95 in ms. Exit is the additional wait after
completion. Each warm series has one exit.

The producer runs the normal visitor for admission inputs. It stores
bodies with such inputs for eager decoding. For every other row it saves
the exact call targets and address requests used in generic ABI selection
and the store-relative term and shape references. The same digest covers
declarations, projections and payloads. Opening the directory checks
the IDs against the validated frozen term layer. Reading a statement
checks the IDs again and memoizes it across forks. A mutation detaches
the row. The optimization is confined to the stamped toolchain image.
Ordinary Core inputs, source edits and interchange still supply complete
statements. Full verification can demand them all.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.73 / 49.28 | 74.43 / 529.68 | 75.76 / 531.88 | 8.85 / 43.42 |
| 100 | AOT | candidate | 8 | 11.96 / 15.71 | 64.09 / 82.35 | 65.41 / 83.74 | 5.80 / 21.77 |
| 100 | Jitter | baseline | 8 | 15.83 / 19.61 | 61.16 / 77.96 | 62.47 / 79.38 | 7.99 / 13.86 |
| 100 | Jitter | candidate | 8 | 14.48 / 19.86 | 60.50 / 71.11 | 62.34 / 72.30 | 10.59 / 30.18 |
| 10,000 | AOT | baseline | 100 | 14.86 / 24.00 | 69.67 / 117.95 | 71.02 / 119.25 | 6.01 / 10.29 |
| 10,000 | AOT | candidate | 100 | 13.13 / 17.80 | 66.23 / 101.15 | 67.56 / 102.56 | 5.98 / 10.36 |
| 10,000 | Jitter | baseline | 100 | 14.84 / 20.43 | 57.66 / 81.43 | 58.97 / 82.73 | 7.25 / 9.82 |
| 10,000 | Jitter | candidate | 100 | 13.10 / 20.11 | 52.60 / 71.56 | 54.03 / 73.90 | 6.85 / 13.40 |
| 100,000 | AOT | baseline | 8 | 15.76 / 20.18 | 72.69 / 91.64 | 74.05 / 92.82 | 6.47 / 10.03 |
| 100,000 | AOT | candidate | 8 | 13.86 / 20.29 | 72.12 / 919.65 | 73.45 / 921.26 | 6.08 / 16.83 |
| 100,000 | Jitter | baseline | 8 | 15.12 / 15.91 | 63.76 / 71.06 | 65.10 / 72.37 | 7.78 / 9.32 |
| 100,000 | Jitter | candidate | 8 | 14.91 / 16.19 | 57.50 / 60.31 | 58.78 / 61.62 | 8.71 / 10.79 |
| 100 | AOT | baseline warm | 30 | — | 33.53 / 190.04 | 35.32 / 202.52 | 14.79 |
| 100 | AOT | candidate warm | 30 | — | 35.02 / 360.00 | 36.42 / 361.76 | 28.27 |
| 100 | Jitter | baseline warm | 30 | — | 8.62 / 22.30 | 9.82 / 23.44 | 9.64 |
| 100 | Jitter | candidate warm | 30 | — | 8.67 / 13.58 | 9.99 / 14.92 | 12.12 |
| 10,000 | AOT | baseline warm | 30 | — | 39.40 / 53.83 | 40.87 / 55.00 | 216.75 |
| 10,000 | AOT | candidate warm | 30 | — | 40.62 / 62.68 | 41.68 / 64.14 | 249.73 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.41 / 10.39 | 9.58 / 11.58 | 167.44 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.52 / 11.71 | 9.55 / 13.24 | 167.03 |

All 200 fresh edits at 10K read six of 463 library statement trees.
Median body restoration went from 6.27 to 0.45 ms AOT and 6.55 to
0.45 Jitter. Declaration decoding and executable identity overlap that
work. Identity still took 12.59 and 12.26 ms. Combined checking went
from 6.72 to 5.99 ms AOT and 7.45 to 6.57 Jitter. Combined erasure fell
from 2.59 to 1.77 and 3.06 to 1.86 ms. Peak driver RSS fell from about
68.4 to 64.9 MiB. Aggregate store reads were 3.04 and 4.71 ms.

The candidate won 71 of 100 AOT and 72 of 100 Jitter pairs. Time through
exit went from 77.06 / 130.64 to 73.30 / 108.74 ms AOT and 66.60 / 96.34
to 60.69 / 81.43 Jitter. Median process-tree CPU went from 96.48 to
88.93 ms AOT and 102.14 to 93.30 Jitter. Cold first results at 10K took
1,736 vs 1,993 ms AOT and 1,596 vs 1,772 Jitter. One cold pair each
leaves a possible regression open.

An earlier prototype with boxed client rows showed worse 10K tails.
In 100 fresh pairs its AOT median / p95 went from 67.13 / 89.02 to
65.98 / 104.07 ms and Jitter from 52.93 / 69.13 to 50.49 / 107.28.
The biggest delays in that run included linking and test loading.
The final implementation shares client rows until mutation. Its AOT
link p95 still went from 27.71 to 33.83 ms. Both runs kept all samples.
The comparisons cannot isolate the effect of row ownership on tails.

The 100K AOT maximum of 920 ms includes 151 ms of production loading
and 488 ms of test loading. Store reads consumed 139 ms across both,
initialization 20 ms. The sample is included in p95, which is the
maximum of these eight edits. Warm AOT regressed at 100 and 10K. At
10K the paired median difference was +1.13 ms with 10 of 30 wins.
Warm Jitter was 8.52 ms with a paired difference of −0.19 ms.

Repeat the 10K fresh command six times with one edit each, new project
stores and both prepared sysroots, swapping executable roles on alternate
runs. Compare sample zero separately. Cold median first result went from
1,642 to 1,626 ms AOT and 1,574 to 1,444 Jitter. Median CPU went from
2,597 to 2,560 and 2,543 to 2,439 ms. The initial slowdown did not
repeat consistently. These controls do not establish cold throughput
on real packages.

The small recorded xtask control went from 140.08 / 135.21 to
105.58 / 91.19 ms serial / parallel checking and 3.59 / 3.13 to
3.59 / 2.36 ms erasure. Disk space limited xtask to small.

### M25 — share the startup workers

Compare 16fe4e6ef with a single mapped library and at most four scoped
workers. Both readers still check the stamp and target. All workers exit
before publication or a cold rebuild. Linux still hashes every executable
byte. Use the same release, affinity, prepared sysroots, warm OS caches,
independent Gravel projects and alternating pairs as above. Reproduce
from the repository root with matching images and two jobs.

```sh
taskset -c 0-3 python3 perf/session.py "$compiler" --baseline "$base" --baseline-sysroot "$base_root" --jobs 2 --edit-method --modules --ranges --fresh --functions 10000 --samples 100
```

Repeat with 8 pairs at 100 and 100K, then omit `--fresh` for 30 warm
pairs. The second 10K fresh series adds the CPU 4 host probe from
[the guide](../perf/README.md#diagnosing-periodic-host-slowdowns).
Cells are median / p95 milliseconds. For eight pairs p95 is the maximum.
Exit is additional time after completion, once per warm process.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.18 / 18.37 | 68.78 / 74.52 | 70.09 / 76.04 | 5.87 / 13.10 |
| 100 | AOT | candidate | 8 | 14.29 / 17.17 | 71.47 / 77.92 | 73.04 / 79.61 | 5.74 / 8.95 |
| 100 | Jitter | baseline | 8 | 13.91 / 17.08 | 55.20 / 63.57 | 56.38 / 64.89 | 6.59 / 7.82 |
| 100 | Jitter | candidate | 8 | 14.06 / 27.53 | 55.06 / 575.49 | 56.52 / 577.01 | 6.48 / 11.98 |
| 10,000 | AOT | baseline | 100 | 12.49 / 16.19 | 60.89 / 81.34 | 62.29 / 82.61 | 5.18 / 7.99 |
| 10,000 | AOT | candidate | 100 | 11.16 / 15.74 | 60.54 / 120.04 | 62.01 / 121.40 | 5.03 / 8.19 |
| 10,000 | Jitter | baseline | 100 | 12.20 / 15.35 | 49.43 / 66.17 | 50.61 / 68.38 | 6.15 / 10.40 |
| 10,000 | Jitter | candidate | 100 | 11.70 / 14.66 | 46.69 / 58.90 | 47.84 / 60.19 | 5.30 / 8.44 |
| 10,000 | AOT | baseline repeat | 100 | 13.57 / 25.31 | 72.73 / 130.72 | 74.10 / 132.13 | 6.81 / 24.86 |
| 10,000 | AOT | candidate repeat | 100 | 13.32 / 20.43 | 70.09 / 114.85 | 71.45 / 116.80 | 6.30 / 17.88 |
| 10,000 | Jitter | baseline repeat | 100 | 13.24 / 19.37 | 54.08 / 68.65 | 55.23 / 69.86 | 6.99 / 12.05 |
| 10,000 | Jitter | candidate repeat | 100 | 12.71 / 17.88 | 53.32 / 73.16 | 54.50 / 78.63 | 6.62 / 15.01 |
| 100,000 | AOT | baseline | 8 | 13.20 / 16.06 | 65.92 / 80.68 | 67.31 / 81.96 | 5.48 / 18.90 |
| 100,000 | AOT | candidate | 8 | 13.61 / 22.09 | 67.03 / 491.48 | 68.47 / 502.82 | 5.17 / 29.50 |
| 100,000 | Jitter | baseline | 8 | 12.30 / 22.35 | 58.51 / 828.02 | 59.99 / 839.13 | 7.54 / 34.25 |
| 100,000 | Jitter | candidate | 8 | 12.19 / 20.26 | 53.43 / 73.78 | 54.71 / 75.08 | 6.71 / 8.18 |
| 100 | AOT | baseline warm | 30 | — | 31.82 / 52.91 | 33.03 / 54.23 | 11.14 |
| 100 | AOT | candidate warm | 30 | — | 32.17 / 61.07 | 33.49 / 62.58 | 10.53 |
| 100 | Jitter | baseline warm | 30 | — | 7.39 / 12.41 | 8.56 / 13.34 | 10.29 |
| 100 | Jitter | candidate warm | 30 | — | 7.85 / 11.15 | 9.02 / 12.50 | 10.76 |
| 10,000 | AOT | baseline warm | 30 | — | 39.44 / 53.80 | 40.82 / 55.25 | 168.93 |
| 10,000 | AOT | candidate warm | 30 | — | 39.80 / 95.18 | 41.04 / 96.58 | 191.20 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.93 / 14.22 | 8.47 / 15.77 | 181.84 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.89 / 11.43 | 8.89 / 12.61 | 179.77 |

Pooling both 10K runs, initialization improved in 118 of 200 pairs
per runner. Median / p95 went from 13.04 / 22.61 to 12.32 / 19.88 ms
for AOT and 12.71 / 18.50 to 12.12 / 17.66 for Jitter. In the first
series executable identity fell from 11.81 to 10.39 and 11.77 to
10.40 ms respectively. The resolved reader fell from 6.24 to 4.68
and 6.12 to 4.58 ms. Both targets together still decoded six of
463 library bodies. The first series used 69.1 MiB median peak driver
RSS, up from 64.9. More of the mapped executable can now be resident
at the same time as the decoded tables.

Across the 200 pairs, first result improved in 116 pairs per runner.
Median time through exit went from 73.15 to 72.42 ms AOT and 60.02
to 57.15 Jitter. Process-tree CPU **increased** from 87.59 to 90.12
and 90.06 to 90.62 ms respectively. This is a modest latency win
with additional CPU cost. It does not reach the initialization target.
Median candidate Gravel reads in the first series rose from 1.66 to
2.66 to 3.87 ms AOT and 2.11 to 3.65 to 4.92 Jitter across sizes.

The first series saw worse AOT p95, including five candidate edits
above 200 ms across several phases. In the repeat, all seven AOT
edits over 175 ms (five baseline and two candidate) overlapped probe
CPU time at least 6.47 times its median. Across both runs pooled AOT
p95 was 114.82 vs 115.40 ms and Jitter 67.22 vs 71.61. Warm AOT p95
also increased. Retain the noisy tails. The host probe only covers
the second fresh run. Cold sample zero in the first 10K series rose
from 1246 to 1889 ms AOT and 1476 to 1601 Jitter. At 100K it rose
from 19.53 to 21.82 seconds AOT and 20.73 to 21.33 Jitter. These
single samples cannot establish a change in throughput.

Six more 10K cold pairs (one fresh edit per invocation, reversing the
binaries and sysroots on odd runs) had median sample-zero time to
result of 1592 to 1685 ms AOT and 1549 to 1517 Jitter. CPU went from
2543 to 2593 and 2459 to 2402 ms respectively. Keep cold AOT open
for remeasurement. The recorded small xtask control, which does not
start a session, went from 111.28 / 99.70 to 124.63 / 110.56 ms for
serial / parallel checking and 5.52 / 2.30 to 4.09 / 2.73 ms for
erasure. Storage limited this control to small.

### M27 — retain organized library imports

Compare 4d117dd3a with extending the resolved import index. The old
manifest path appended library import uses to already resolved files.
A clean resolution reported three uses in file 1, the prefix path six.
The organized resolver test now compares clean and prefix names,
diagnostics and trait imports for a successful use, a forward alias,
a missing name and a clash. It requires exactly one or two new leaves
and retention of every library leaf. The pass still clones the world.

Use the [M25 command](#m25--share-the-startup-workers) with matching
prepared sysroots, warm OS cache, CPUs 0–3 and two jobs. Alternate
independent Gravel projects, 100 pairs at 10K and eight at each other
fresh size. The repeat adds the CPU 4 host probe. Omit `--fresh` for
30 warm pairs. Cells show median / p95 in ms. Exit is additional time
after completion, once per warm process.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.63 / 14.47 | 68.77 / 181.71 | 70.32 / 194.83 | 6.15 / 75.44 |
| 100 | AOT | candidate | 8 | 14.97 / 69.17 | 71.46 / 214.73 | 73.21 / 216.19 | 6.30 / 7.74 |
| 100 | Jitter | baseline | 8 | 13.82 / 86.58 | 55.36 / 204.64 | 56.62 / 205.40 | 6.79 / 102.35 |
| 100 | Jitter | candidate | 8 | 12.46 / 14.54 | 48.73 / 58.22 | 50.02 / 59.47 | 6.23 / 7.13 |
| 10,000 | AOT | baseline | 100 | 13.88 / 19.23 | 73.83 / 111.91 | 75.21 / 120.19 | 6.31 / 12.47 |
| 10,000 | AOT | candidate | 100 | 13.21 / 20.56 | 72.67 / 97.97 | 74.54 / 104.89 | 6.37 / 12.48 |
| 10,000 | Jitter | baseline | 100 | 13.49 / 18.42 | 56.62 / 69.82 | 58.17 / 71.58 | 7.37 / 11.75 |
| 10,000 | Jitter | candidate | 100 | 13.46 / 17.97 | 56.69 / 92.91 | 57.98 / 99.15 | 7.11 / 13.36 |
| 10,000 | AOT | baseline repeat | 100 | 13.26 / 17.86 | 69.14 / 93.38 | 70.59 / 94.75 | 5.75 / 9.70 |
| 10,000 | AOT | candidate repeat | 100 | 13.11 / 17.50 | 67.50 / 107.82 | 68.91 / 111.25 | 5.67 / 13.13 |
| 10,000 | Jitter | baseline repeat | 100 | 12.86 / 17.58 | 53.45 / 70.72 | 55.00 / 73.56 | 6.51 / 9.77 |
| 10,000 | Jitter | candidate repeat | 100 | 13.07 / 17.09 | 52.73 / 75.04 | 54.39 / 76.49 | 6.36 / 11.28 |
| 100,000 | AOT | baseline | 8 | 11.81 / 15.04 | 71.49 / 84.55 | 73.02 / 85.81 | 6.09 / 17.00 |
| 100,000 | AOT | candidate | 8 | 12.61 / 16.03 | 69.15 / 86.08 | 70.82 / 87.37 | 5.89 / 6.48 |
| 100,000 | Jitter | baseline | 8 | 12.25 / 14.95 | 57.25 / 58.99 | 58.50 / 60.33 | 6.88 / 10.88 |
| 100,000 | Jitter | candidate | 8 | 14.31 / 18.23 | 56.68 / 71.41 | 57.98 / 72.91 | 6.21 / 10.75 |
| 100 | AOT | baseline warm | 30 | — | 35.84 / 48.63 | 37.06 / 49.85 | 9.99 |
| 100 | AOT | candidate warm | 30 | — | 34.97 / 60.55 | 36.70 / 61.89 | 11.57 |
| 100 | Jitter | baseline warm | 30 | — | 8.52 / 15.56 | 9.52 / 18.08 | 13.50 |
| 100 | Jitter | candidate warm | 30 | — | 8.47 / 14.90 | 10.06 / 16.50 | 15.37 |
| 10,000 | AOT | baseline warm | 30 | — | 45.60 / 114.44 | 47.09 / 116.22 | 185.75 |
| 10,000 | AOT | candidate warm | 30 | — | 43.87 / 282.36 | 45.11 / 294.66 | 227.43 |
| 10,000 | Jitter | baseline warm | 30 | — | 9.86 / 20.01 | 11.46 / 21.24 | 214.31 |
| 10,000 | Jitter | candidate warm | 30 | — | 9.63 / 20.61 | 10.92 / 21.57 | 190.73 |

At 10K the combined median resolution time for production and tests
fell from 2.16 to 1.19 ms AOT and 2.28 to 1.19 Jitter. The repeat
gave 2.02 to 1.07 and 2.17 to 1.16. Type checking rose from 5.32
to 5.72 and 5.39 to 5.90 in the first run and 4.72 to 4.90 and
5.07 to 5.42 in the repeat. The cause remains open. At 100K both
candidate resolution medians were 1.19–1.20 ms.

Across both series at 10K, median time through exit went from 79.11
to 79.57 ms AOT and 63.93 to 62.77 Jitter. Process-tree CPU went
from 99.53 to 99.16 and 99.26 to 99.14. Jitter first result p95
rose from 70.72 to 83.27 ms and warm AOT also had a worse tail.
All ten repeat samples over 175 ms coincided with at least 4.4 times
median CPU time on the independent probe. Retain the full sample.
Six extra cold pairs, with binary order reversed on alternate runs,
gave median first results of 1692 to 1806 ms AOT and 1763 to 1753
Jitter. Cold CPU went from 2621 to 2782 and 2773 to 2748 ms.

Disk space limited the recorded xtask control to small. Serial /
parallel checking went from 127.90 / 104.99 to 104.78 / 99.78 ms,
erasure from 4.45 / 3.77 to 5.17 / 3.19 ms.

### M26 — bound the item search for edits in large files

Compare e591805eb with version 9 of the checked component archive.
Use the [M25 command](#m25--share-the-startup-workers) with release
drivers, the same prepared sysroot, warm OS caches and independent
Gravel projects, on CPUs 0–3 with two jobs. Alternate order, using
100 pairs at 10K and eight at 100 and 100K. Repeat at 10K with the
CPU 4 host probe. Drop `--fresh` for 30 warm pairs. Drop `--modules`
from the fresh command for 60 pairs with the helpers in the edited
file. Cells are median / p95 ms. Exit is the additional wait after
completion, once per warm process.

The two-module fixture edits a short root file. The helper module is
large but its offsets do not participate in locating that edit. A
trial with samples before the item table shifted the page boundaries.
It added one physical read at 10K and 100K for both runners. At 10K
median / p95 went from 62.48 / 74.63 to 63.25 / 135.70 ms AOT and
52.65 / 95.93 to 52.96 / 92.47 Jitter. Discard that layout. Append
samples after the variable-length edges and bound edge reads at the
start of the samples. A short root that fits within a single block
needs no sample probe.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 11.20 / 18.63 | 65.31 / 70.01 | 66.86 / 71.35 | 5.51 / 8.35 |
| 100 | AOT | candidate | 8 | 12.30 / 47.82 | 67.06 / 643.55 | 68.55 / 649.09 | 5.76 / 22.15 |
| 100 | Jitter | baseline | 8 | 11.39 / 14.50 | 46.19 / 48.82 | 47.34 / 49.98 | 5.68 / 6.46 |
| 100 | Jitter | candidate | 8 | 13.71 / 23.82 | 48.51 / 62.74 | 49.88 / 64.52 | 6.42 / 10.67 |
| 10,000 | AOT | baseline | 100 | 11.79 / 17.08 | 63.77 / 82.25 | 65.16 / 83.56 | 5.52 / 9.02 |
| 10,000 | AOT | candidate | 100 | 12.28 / 16.74 | 65.71 / 373.95 | 67.11 / 379.54 | 5.65 / 10.64 |
| 10,000 | Jitter | baseline | 100 | 12.38 / 16.99 | 52.43 / 65.53 | 53.92 / 66.69 | 6.69 / 10.25 |
| 10,000 | Jitter | candidate | 100 | 13.04 / 17.14 | 52.48 / 77.44 | 53.95 / 79.15 | 6.67 / 9.29 |
| 10,000 | AOT | baseline repeat | 100 | 12.18 / 17.67 | 64.27 / 84.03 | 65.96 / 85.31 | 5.34 / 7.83 |
| 10,000 | AOT | candidate repeat | 100 | 12.25 / 15.87 | 63.90 / 135.54 | 65.35 / 136.86 | 5.64 / 10.58 |
| 10,000 | Jitter | baseline repeat | 100 | 12.31 / 17.38 | 49.44 / 71.50 | 50.80 / 72.70 | 6.08 / 8.71 |
| 10,000 | Jitter | candidate repeat | 100 | 11.86 / 16.75 | 48.72 / 78.85 | 49.91 / 78.91 | 6.05 / 11.76 |
| 10,000 | AOT | baseline one file | 60 | 13.89 / 34.96 | 72.45 / 366.19 | 75.02 / 367.43 | 6.49 / 18.75 |
| 10,000 | AOT | candidate one file | 60 | 13.46 / 17.57 | 73.23 / 97.32 | 74.80 / 98.83 | 6.81 / 15.16 |
| 10,000 | Jitter | baseline one file | 60 | 12.10 / 17.45 | 49.18 / 59.33 | 50.38 / 61.33 | 6.00 / 8.36 |
| 10,000 | Jitter | candidate one file | 60 | 11.99 / 16.00 | 48.68 / 68.27 | 49.93 / 69.65 | 6.12 / 9.49 |
| 100,000 | AOT | baseline | 8 | 14.40 / 20.72 | 70.84 / 122.93 | 72.18 / 122.99 | 5.52 / 7.51 |
| 100,000 | AOT | candidate | 8 | 11.79 / 22.11 | 67.78 / 104.67 | 69.10 / 106.43 | 5.67 / 8.39 |
| 100,000 | Jitter | baseline | 8 | 12.09 / 14.48 | 51.35 / 54.36 | 52.73 / 55.55 | 6.22 / 11.55 |
| 100,000 | Jitter | candidate | 8 | 11.38 / 13.06 | 47.79 / 54.93 | 49.10 / 56.26 | 5.82 / 7.03 |
| 100 | AOT | baseline warm | 30 | — | 32.91 / 123.62 | 34.42 / 133.46 | 59.44 |
| 100 | AOT | candidate warm | 30 | — | 36.80 / 114.30 | 38.18 / 120.56 | 10.04 |
| 100 | Jitter | baseline warm | 30 | — | 6.17 / 12.17 | 7.21 / 13.25 | 10.39 |
| 100 | Jitter | candidate warm | 30 | — | 6.67 / 12.63 | 7.81 / 14.28 | 10.94 |
| 10,000 | AOT | baseline warm | 30 | — | 39.65 / 381.58 | 40.89 / 383.23 | 192.37 |
| 10,000 | AOT | candidate warm | 30 | — | 37.03 / 51.33 | 38.86 / 52.90 | 209.46 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.84 / 18.50 | 9.92 / 19.98 | 194.64 |
| 10,000 | Jitter | candidate warm | 30 | — | 9.13 / 12.89 | 10.16 / 14.01 | 213.01 |

In the one-file run the edit read four fewer keys (median 36 to 32
AOT, 41 to 37 Jitter). Pinned bytes fell from 127,022 to 94,566 in
every sample. Median aggregate reads went from 3.37 to 3.39 ms AOT
and 4.04 to 3.94 Jitter. First-result times were mixed. The benefit
here is a deterministic reduction in work. The 8,193-row test limits
the additional reads to three pages, including the offset samples.
The second module in the homonym test starts partway through a block.
Check the lookup at every declaration and one byte before it.

In the two-module fixture, median reads stayed at 35 AOT and 41 Jitter
at 10K and 45 and 51 at 100K. The final pages include 312 additional
bytes across both archives at 10K and 3,120 at 100K. The first 10K
series saw aggregate reads of 2.85 to 2.98 ms AOT and 4.32 to 4.58
Jitter. At 100K these went from 4.11 to 3.80 and 4.59 to 4.24 ms.
Six additional cold 10K pairs (binary order reversed on alternate
invocations) went from 1554 to 1617 ms AOT and 1735 to 1432 Jitter.
CPU went from 2453 to 2560 and 2772 to 2311 ms respectively.

Across both 100-pair series at 10K, AOT median / p95 went from
63.93 / 84.03 to 65.06 / 197.28 ms and Jitter from 50.75 / 67.02
to 50.92 / 78.68. Median time through exit went from 71.38 to 72.57
and 58.42 to 58.60 respectively. CPU went from 88.89 to 89.79 and
93.71 to 93.72. The first series had six candidate AOT edits over
370 ms across loading, checking and linking. In the repeat all six
AOT edits over 175 ms (five candidate and one baseline) coincided
with independent probe CPU times at least 2.22 times the median.

A separate 150-pair run with the binary arguments reversed and
`--runner aot` showed the opposite direction. Initialization median /
p95 went from 12.75 / 18.47 to 12.13 / 17.10 ms. First result went
from 67.48 / 102.08 to 65.74 / 92.86 ms, completion from 68.91 /
103.87 to 67.33 / 94.92 and exit from 5.72 / 16.87 to 5.82 / 11.76.
Five baseline and two candidate samples exceeded 175 ms. Across all
350 AOT pairs, first result went from 65.47 / 96.41 to 65.35 / 117.96.
Keep the tail regression open. No end-to-end speedup established.
Using the preceding commit's after line as the before control,
small xtask checking went from 104.78 / 99.78 to 103.61 / 115.18 ms
serial / parallel and erasure from 5.17 / 3.19 to 4.39 / 1.84 ms.
Available storage limited the control to small.

### M26 — retain exact snapshot name lookups

Compare d8261341c with version 10 of the component directory. The
producer samples at most 64 references during the existing dependency
walk of ordinary functions and impls. For each distinct hash it searches
the complete sorted table. Save an empty result or the one target
slot. Multiple matches always use the ordinary search. Both paths
work on the same generation as the selected source. This filters the
conservative candidate set only. The selected items still undergo
normal resolution, typing and checking.

An earlier experiment issued the first comparison in each nonempty
bucket as one pinned Gravel batch. At 10K it still needed 93,322
bytes per edit and 35 AOT / 41 Jitter reads. Across 100 pairs per
runner, median / p95 AOT went from 69.01 / 92.29 to 69.85 / 235.17
ms and Jitter from 54.36 / 83.52 to 55.13 / 79.10. Median aggregate
reads went from 3.29 to 3.39 and 4.91 to 4.87 ms. Discard the extra
API and scheduling code.

An initial directory experiment sampled the first 64 declarations
without regard to kind. Across 200 pairs at 10K, AOT went from
73.30 / 110.55 to 72.83 / 137.89 ms and Jitter from 56.04 / 96.32
to 56.11 / 129.53. The 128-sibling control used the whole sample
for module names, leaving all six or seven searches. The final
version skips those declarations and avoids a second syntax walk.

Use the [M25 command](#m25--share-the-startup-workers) with release
drivers, two jobs, CPUs 0–3, the same prepared sysroot, warm OS cache
and independent Gravel stores. Alternate order for 100 pairs at 10K
and eight pairs at the smaller and larger scales. The repeat adds
the CPU 4 probe. Omit `--fresh` for 30 warm pairs. Cells are median /
p95 ms. Exit is extra time after completion, once per warm process.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 11.70 / 16.94 | 71.65 / 81.39 | 73.81 / 91.95 | 5.99 / 55.90 |
| 100 | AOT | candidate | 8 | 14.65 / 91.56 | 73.48 / 505.17 | 75.26 / 509.65 | 6.85 / 8.77 |
| 100 | Jitter | baseline | 8 | 13.85 / 17.82 | 56.81 / 62.22 | 58.04 / 63.35 | 6.62 / 11.57 |
| 100 | Jitter | candidate | 8 | 14.16 / 19.79 | 54.20 / 66.86 | 55.51 / 67.98 | 6.69 / 10.12 |
| 10,000 | AOT | baseline | 100 | 12.84 / 18.97 | 69.83 / 111.98 | 71.28 / 115.17 | 6.10 / 13.56 |
| 10,000 | AOT | candidate | 100 | 13.54 / 19.70 | 69.85 / 99.37 | 71.64 / 100.99 | 6.29 / 10.27 |
| 10,000 | Jitter | baseline | 100 | 12.85 / 16.45 | 51.17 / 86.05 | 52.34 / 89.92 | 6.40 / 11.59 |
| 10,000 | Jitter | candidate | 100 | 12.68 / 19.13 | 51.60 / 74.06 | 52.99 / 75.42 | 6.44 / 10.53 |
| 10,000 | AOT | baseline repeat | 100 | 15.14 / 22.16 | 78.77 / 109.87 | 80.42 / 111.49 | 7.07 / 12.41 |
| 10,000 | AOT | candidate repeat | 100 | 15.29 / 24.10 | 79.10 / 124.63 | 81.07 / 125.79 | 7.05 / 21.00 |
| 10,000 | Jitter | baseline repeat | 100 | 12.99 / 18.49 | 54.74 / 86.55 | 56.04 / 90.22 | 6.67 / 9.95 |
| 10,000 | Jitter | candidate repeat | 100 | 13.70 / 18.89 | 56.08 / 74.84 | 57.62 / 76.20 | 7.10 / 9.94 |
| 100,000 | AOT | baseline | 8 | 13.03 / 26.21 | 67.66 / 730.39 | 69.13 / 731.18 | 6.36 / 8.90 |
| 100,000 | AOT | candidate | 8 | 13.87 / 15.89 | 67.54 / 72.40 | 68.80 / 73.99 | 6.34 / 9.52 |
| 100,000 | Jitter | baseline | 8 | 14.86 / 20.43 | 57.74 / 78.33 | 59.09 / 79.43 | 6.39 / 6.97 |
| 100,000 | Jitter | candidate | 8 | 13.52 / 17.02 | 53.10 / 54.76 | 54.39 / 55.93 | 6.94 / 14.18 |
| 100 | AOT | baseline warm | 30 | — | 35.10 / 122.67 | 36.57 / 127.92 | 11.15 |
| 100 | AOT | candidate warm | 30 | — | 34.38 / 303.76 | 36.05 / 327.97 | 16.78 |
| 100 | Jitter | baseline warm | 30 | — | 6.99 / 10.98 | 8.00 / 12.02 | 10.12 |
| 100 | Jitter | candidate warm | 30 | — | 7.06 / 9.86 | 8.04 / 10.92 | 10.64 |
| 10,000 | AOT | baseline warm | 30 | — | 36.97 / 52.16 | 38.64 / 53.64 | 153.18 |
| 10,000 | AOT | candidate warm | 30 | — | 39.15 / 489.74 | 40.56 / 490.91 | 171.67 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.21 / 36.16 | 9.47 / 37.28 | 192.20 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.74 / 22.91 | 10.09 / 24.01 | 203.90 |
| 10,000 | AOT | baseline repeat warm | 60 | — | 41.72 / 55.08 | 43.25 / 56.77 | 216.69 |
| 10,000 | AOT | candidate repeat warm | 60 | — | 42.83 / 65.32 | 44.31 / 67.00 | 169.40 |
| 10,000 | Jitter | baseline repeat warm | 60 | — | 8.80 / 16.56 | 9.83 / 18.59 | 213.67 |
| 10,000 | Jitter | candidate repeat warm | 60 | — | 8.39 / 18.34 | 9.62 / 19.92 | 165.72 |

At 10K, median AOT / Jitter reads fell from 35 / 41 to 32 / 38.
Pinned bytes fell from 93,322 to 52,834 or 69,218 depending on the
body. The six names in the original body required no full searches.
Only two of seven hashes in the alternate body needed them. The
4K run with 128 sibling modules now meets the same search budget.
Check both targets. Require at least two shared pages instead of four
at 10K because skipping five previously shared pages leaves two on
one edit. Also require at most 80 KiB pinned across both targets.
The old reader exceeded that limit. Tests cover an empty answer that
becomes a real binding in another generation, a newly referenced name
and a hash with multiple targets.

Aggregate median reads in the first 10K trial went from 3.25 to 3.05
ms AOT and 4.35 to 4.36 Jitter. At 100K, median reads fell from 45 /
51 to 40 / 46 and pinned bytes from 123,500 to 78,918. Times went
from 4.95 to 4.19 ms AOT and 6.32 to 4.35 Jitter. The eight-pair p95
is the maximum including a 730 ms AOT baseline sample. Six more 10K
cold pairs with alternating order gave 1609 to 1863 ms AOT and 1789
to 1582 Jitter. Process-tree CPU fell from 2861 to 2731 and 2852 to
2574 ms respectively. Cold AOT remains a concern.

Across the 200 fresh pairs per runner at 10K, first-result median /
p95 went from 74.74 / 111.98 to 74.35 / 120.50 ms AOT and 52.82 /
86.55 to 54.03 / 74.84 Jitter. Median time through exit went from
82.89 to 82.54 and 60.54 to 62.59 respectively. Process-tree CPU
went from 103.53 to 103.28 and 95.92 to 96.99. The first warm AOT
run had a 489.74 ms p95. Repeating for 60 pairs with reversed binary
arguments gave 65.32 vs 55.08 ms baseline. Keep both regressions
visible. This change reduces physical reads without establishing an
end-to-end speedup.

The recorded small xtask serial / parallel check times were 103.61 /
115.18 ms before, 128.58 / 87.85 for the initial directory design and
122.03 / 109.70 for the final version. Erasure was 4.39 / 1.84,
3.62 / 2.07 and 4.63 / 2.29 ms respectively. The previous commit's
after measurement provides the baseline. Storage limited this control
to small.

### M27 — share primitive method candidates by receiver

Compare 6450f5249 with copy-on-write overload tables. In a local probe
of the organized library, cloning and dropping all merged signatures
took 208 µs per iteration over 200 iterations. The primitive method
index alone took 185 µs and the interner 4 µs in separate loops.
The table still records its existing dependency on lookup. Clients
clone handles per receiver. Indexing the first method of an added
implementation detaches just that receiver. A module spec fold can
still rebuild the index. No changes to the persistent representation.

Use the [startup worker protocol](#m25--share-the-startup-workers)
with alternating release binaries, separate prepared roots and Gravel
stores, warm OS cache and two jobs on CPUs 0–3. Repeat at 10K with
the host probe. Warm trials use 100 and 10K functions. Cells give
median / p95 ms. Exit is additional time once per process. The
eight-pair p95 is the maximum.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.73 / 19.20 | 66.19 / 88.62 | 68.15 / 90.22 | 7.53 / 11.49 |
| 100 | AOT | candidate | 8 | 13.90 / 24.28 | 72.42 / 703.15 | 73.77 / 711.36 | 5.22 / 13.97 |
| 100 | Jitter | baseline | 8 | 15.44 / 28.63 | 58.07 / 516.35 | 59.46 / 520.27 | 8.35 / 15.67 |
| 100 | Jitter | candidate | 8 | 13.21 / 16.64 | 51.62 / 61.84 | 52.93 / 63.01 | 6.37 / 7.25 |
| 10,000 | AOT | baseline | 100 | 13.47 / 18.31 | 67.42 / 91.75 | 68.73 / 93.52 | 6.38 / 10.54 |
| 10,000 | AOT | candidate | 100 | 12.88 / 19.44 | 65.42 / 96.94 | 66.86 / 101.14 | 5.50 / 8.52 |
| 10,000 | Jitter | baseline | 100 | 12.98 / 16.93 | 51.28 / 71.61 | 52.56 / 72.85 | 6.69 / 10.53 |
| 10,000 | Jitter | candidate | 100 | 12.20 / 16.93 | 49.44 / 63.57 | 50.70 / 64.81 | 5.93 / 8.21 |
| 10,000 | AOT | baseline repeat | 100 | 14.00 / 24.70 | 73.21 / 108.67 | 74.56 / 109.98 | 6.78 / 10.98 |
| 10,000 | AOT | candidate repeat | 100 | 12.84 / 22.84 | 70.71 / 216.03 | 72.21 / 226.14 | 6.00 / 10.08 |
| 10,000 | Jitter | baseline repeat | 100 | 13.18 / 22.99 | 52.53 / 74.99 | 53.93 / 76.16 | 6.86 / 9.34 |
| 10,000 | Jitter | candidate repeat | 100 | 12.75 / 17.88 | 52.10 / 67.80 | 53.45 / 69.42 | 6.37 / 16.19 |
| 10,000 | AOT | baseline repeat reversed | 100 | 12.65 / 18.10 | 66.12 / 113.21 | 67.74 / 114.50 | 6.25 / 10.24 |
| 10,000 | AOT | candidate repeat reversed | 100 | 12.11 / 18.91 | 64.21 / 87.04 | 65.71 / 89.27 | 5.37 / 8.64 |
| 10,000 | Jitter | baseline repeat reversed | 100 | 13.05 / 22.00 | 52.13 / 80.00 | 53.68 / 81.53 | 7.11 / 23.71 |
| 10,000 | Jitter | candidate repeat reversed | 100 | 12.38 / 18.91 | 50.13 / 94.49 | 51.47 / 95.10 | 6.42 / 13.64 |
| 100,000 | AOT | baseline | 8 | 14.20 / 214.51 | 71.71 / 348.30 | 73.12 / 349.06 | 6.35 / 6.88 |
| 100,000 | AOT | candidate | 8 | 13.11 / 16.89 | 68.89 / 76.81 | 70.15 / 78.52 | 5.34 / 6.58 |
| 100,000 | Jitter | baseline | 8 | 13.12 / 33.24 | 67.62 / 95.48 | 68.93 / 96.95 | 6.82 / 18.54 |
| 100,000 | Jitter | candidate | 8 | 16.16 / 29.31 | 65.76 / 1021.33 | 67.81 / 1029.45 | 8.97 / 23.45 |
| 100 | AOT | baseline warm | 30 | — | 33.85 / 54.26 | 35.01 / 55.67 | 9.65 |
| 100 | AOT | candidate warm | 30 | — | 35.30 / 118.99 | 36.92 / 141.24 | 12.40 |
| 100 | Jitter | baseline warm | 30 | — | 6.53 / 13.52 | 7.63 / 14.53 | 11.78 |
| 100 | Jitter | candidate warm | 30 | — | 6.59 / 16.72 | 7.68 / 17.69 | 9.25 |
| 10,000 | AOT | baseline warm | 30 | — | 39.04 / 44.42 | 40.29 / 45.93 | 173.93 |
| 10,000 | AOT | candidate warm | 30 | — | 37.87 / 58.04 | 39.27 / 59.39 | 177.60 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.47 / 14.44 | 9.72 / 15.45 | 169.29 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.71 / 20.88 | 9.99 / 20.99 | 174.84 |

The first two 10K trials gave combined median type checking times of
5.23 to 4.68 ms AOT and 5.35 to 4.67 Jitter across both targets.
Resolution stayed within 0.01 ms and peak driver RSS within 0.1 MiB.
The sharing test requires pointer identity for an unchanged receiver
after a client adds a trait method to another receiver. It checks
candidate order, actual use and isolation from two sibling checks.
Run from `compiler/` with
`cargo test --release --locked -p proverb-types --test types -- extending_one_primitive`.

In the second trial AOT p95 rose from 108.67 to 216.03 ms. The six
slowest candidate edits overlapped independent fixed work on CPU 4
taking 6.04–25.24 times its median CPU time. The slowest three
baseline edits also overlapped slow probes. Keep every observation.
In the eight-pair 100K trial one Jitter edit spent 501 ms running
children, 150 checking the test target including erasure and 115
preparing the image. All other candidate edits were below 75 ms for
that runner. This trial had no probe.

Six cold pairs at 10K alternating argument order gave median first
results of 1620 to 1512 ms AOT and 1671 to 1587 Jitter. Process-tree
CPU went from 2660 to 2488 and 2583 to 2485 ms respectively. Warm
10K Jitter median stayed below 10 ms but p95 rose on both runners.

Reverse binary arguments and corresponding sysroots with the probe
for the third trial. AOT p95 then fell and Jitter p95 rose. Pooling
all 300 pairs per runner, AOT first-result median / p95 went from
68.57 / 107.52 to 66.76 / 108.58 ms and Jitter from 51.88 / 77.34
to 50.88 / 69.54. Median time through exit fell from 76.77 to 74.21
and 60.39 to 58.42 ms. Median process-tree CPU fell from 95.97 to
92.63 and 95.03 to 92.98 ms. Combined type checking went from 5.13
to 4.58 and 5.31 to 4.66 ms. Sharing begins when the client imports
the prefix. Attribute no initialization improvement to this mechanism.

Use the preceding commit's after control as the baseline for
`cargo xtask bench --record --only small`. Limited storage allowed the
small control. Serial / parallel check times went from 122.03 / 109.70
to 110.08 / 91.39 ms and erasure from 4.63 / 2.29 to 3.23 / 1.85.
All 131 type tests, seven sysroot tests, eight restart tests, 52
driver tests and 35 incremental workloads passed.

### M28 — share inductive tables across proof workers

Compare 4b9abc617 with reference-counted maps for admitted inductive
blocks, their types and the constructor directory. The store lineage
checks, definition ordering, reservations, provisional type insertion
and rollback all stay in place. An extension detaches each map before
writing. Workers keep independent telescopes, inference and reduction
caches. This does not change the checked image format or skip any
judgment.

The earlier release binary with temporary stage timers showed repeated
forks around checking. In an isolated probe using the library's 61
inductives, one reservation and no definitions, 1,000 forks with
immediate drop averaged 60 µs before and 22 µs after. This is a guide
to cost only. Compare actual edits using the [startup worker protocol](#m25--share-the-startup-workers)
and release builds without probes in the compiler. Each binary has
a matching prepared sysroot and its own Gravel store. CPUs 0–3,
two jobs, warm OS caches. The second fresh 10K series adds the host
probe on CPU 4. Cells give median / p95 milliseconds. Exit is extra
time after completion, once per process. Eight-pair p95 is the maximum.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.02 / 17.61 | 65.17 / 533.54 | 66.58 / 541.55 | 6.57 / 26.56 |
| 100 | AOT | candidate | 8 | 14.09 / 32.40 | 65.62 / 93.72 | 67.34 / 95.21 | 5.36 / 7.22 |
| 100 | Jitter | baseline | 8 | 12.72 / 20.49 | 50.70 / 505.94 | 52.13 / 516.21 | 6.02 / 27.28 |
| 100 | Jitter | candidate | 8 | 12.94 / 14.94 | 48.65 / 53.19 | 49.91 / 54.35 | 5.42 / 8.78 |
| 10,000 | AOT | baseline | 100 | 13.26 / 18.47 | 69.08 / 300.43 | 70.48 / 302.14 | 6.15 / 10.64 |
| 10,000 | AOT | candidate | 100 | 13.17 / 19.11 | 68.43 / 86.06 | 69.88 / 87.52 | 5.93 / 8.98 |
| 10,000 | Jitter | baseline | 100 | 12.42 / 19.93 | 54.47 / 95.24 | 55.95 / 96.35 | 6.98 / 13.37 |
| 10,000 | Jitter | candidate | 100 | 13.25 / 17.01 | 52.91 / 66.91 | 54.20 / 68.26 | 6.60 / 8.83 |
| 10,000 | AOT | baseline repeat | 100 | 12.85 / 26.30 | 71.29 / 102.94 | 73.00 / 104.24 | 6.31 / 14.51 |
| 10,000 | AOT | candidate repeat | 100 | 13.61 / 21.06 | 72.82 / 108.82 | 74.36 / 111.20 | 6.42 / 10.10 |
| 10,000 | Jitter | baseline repeat | 100 | 12.78 / 18.76 | 52.73 / 83.36 | 53.96 / 85.25 | 6.55 / 11.20 |
| 10,000 | Jitter | candidate repeat | 100 | 12.71 / 16.85 | 51.79 / 71.57 | 53.19 / 74.61 | 6.39 / 11.42 |
| 100,000 | AOT | baseline | 8 | 13.15 / 23.74 | 68.31 / 580.35 | 69.78 / 644.52 | 6.02 / 84.39 |
| 100,000 | AOT | candidate | 8 | 12.73 / 20.51 | 69.81 / 117.28 | 71.13 / 118.60 | 5.76 / 6.66 |
| 100,000 | Jitter | baseline | 8 | 12.69 / 16.10 | 52.08 / 66.44 | 53.29 / 68.52 | 6.98 / 18.04 |
| 100,000 | Jitter | candidate | 8 | 13.61 / 15.90 | 58.21 / 63.61 | 59.60 / 64.73 | 6.26 / 7.52 |
| 100 | AOT | baseline warm | 30 | — | 37.11 / 58.33 | 38.78 / 59.85 | 12.24 |
| 100 | AOT | candidate warm | 30 | — | 36.06 / 339.15 | 37.51 / 343.91 | 17.25 |
| 100 | Jitter | baseline warm | 30 | — | 8.13 / 15.56 | 8.99 / 16.66 | 16.47 |
| 100 | Jitter | candidate warm | 30 | — | 8.30 / 13.92 | 9.52 / 14.98 | 14.13 |
| 10,000 | AOT | baseline warm | 30 | — | 43.13 / 82.10 | 44.76 / 86.90 | 225.07 |
| 10,000 | AOT | candidate warm | 30 | — | 45.86 / 128.70 | 46.85 / 130.56 | 228.22 |
| 10,000 | Jitter | baseline warm | 30 | — | 9.35 / 16.60 | 10.81 / 17.73 | 214.35 |
| 10,000 | Jitter | candidate warm | 30 | — | 9.07 / 28.43 | 10.56 / 29.53 | 249.28 |
| 10,000 | AOT | baseline repeat warm | 60 | — | 38.94 / 51.94 | 40.22 / 53.15 | 198.99 |
| 10,000 | AOT | candidate repeat warm | 60 | — | 38.85 / 46.82 | 40.26 / 49.73 | 163.69 |
| 10,000 | Jitter | baseline repeat warm | 60 | — | 10.26 / 18.19 | 11.43 / 24.37 | 192.01 |
| 10,000 | Jitter | candidate repeat warm | 60 | — | 9.82 / 20.43 | 11.02 / 23.19 | 173.54 |

Across 200 fresh pairs per runner at 10K, median combined Core checking
went from 6.79 to 6.17 ms AOT and 6.90 to 6.31 ms Jitter. First result
median / p95 went from 70.40 / 196.10 to 70.43 / 99.77 ms AOT and
53.18 / 90.34 to 52.26 / 68.56 Jitter. The large baseline AOT tail
did not repeat. Median time through exit went from 78.06 to 78.53
and 61.76 to 60.31 ms respectively. Process-tree CPU went from 97.74
to 97.80 and 95.28 to 95.74 ms. Initialization rose from 13.01 to
13.41 and 12.59 to 13.09 ms. Sharing starts after admission.

Six 10K cold pairs alternating argument order gave median first results
of 1811 to 1810 ms AOT and 1800 to 1878 Jitter. Process-tree CPU went
from 2817 to 2776 and 2808 to 2962 ms respectively. The fresh 100K
Jitter median rose, as did 10K warm AOT and both warm tails. Retain
the reduction in copying without claiming an overall AOT speedup.

The 60-pair warm repeat reversed the binary arguments and corresponding
roots. Warm AOT median / p95 went from 38.94 / 51.94 to 38.85 / 46.82.
Jitter went from 10.26 / 18.19 to 9.82 / 20.43 ms. Two short standalone
CPU 4 probes of the next optimization overlapped the 100K cold setup.
The 10K fresh comparisons ran separately.

The preceding after control and this `cargo xtask bench --record --only small`
gave serial / parallel checking of 110.08 / 91.39 to 119.53 / 101.57 ms
and erasure of 3.23 / 1.85 to 3.34 / 2.42. Lean was running during the
after control. Repeating alone gave 124.93 / 102.91 and 4.15 / 2.07.
Investigate this regression in the next check pass. Storage limited
the control to small.

### M28 — measure implementation goals without cloning their types

Compare 9a9e2b848 with a borrowed measure of the receiver and full
goal. Count type nodes, collect parameter occurrences by reference
and detect associated types together. Compare receiver size and
multiplicity first. If the receiver sizes tie, require the whole
goal to be strictly smaller with no increase in any parameter count.
The checker still visits every implementation. No new trust in a
cached result or in a client-supplied prefix.

An isolated release probe alternated the old and new checks on 462
library implementations, 500 calls each. The original averaged 406
and 515 µs and the candidate 115 and 87 µs. Merely special casing
implementations without bounds or projections did not help. A separate
differential probe compared the complete results on 108,000 combinations
of receiver, head argument, and bound argument, binding or projection.
Each input ranged over two parameters, Bool, two projections and five
wrappers of each of those five types. All 5,323 successes and 102,677
errors matched. These probes used local binaries outside the checkout.

Run `cargo test --release --locked -p proverb-core --lib -- founded::tests`
in compiler and `lake env lean --run CoreSpecKernelTests.lean` in lean.
The four new cases cover both outcomes of a receiver tie, a smaller
goal with an extra parameter occurrence, and a smaller receiver with
a larger argument. Lean passed 575 verdicts and 553 JSON round trips.

Use the [startup worker protocol](#m25--share-the-startup-workers).
Alternating release pairs on CPUs 0–3, two jobs, separate prepared
roots and populated Gravel stores, warm OS caches. The second and third fresh trials
include the CPU 4 host probe. Median / p95 ms. Exit is additional
time once per process. With eight pairs the maximum is p95.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.76 / 20.37 | 67.11 / 74.98 | 68.47 / 76.62 | 5.67 / 6.88 |
| 100 | AOT | candidate | 8 | 13.84 / 65.77 | 67.53 / 266.18 | 68.94 / 268.73 | 9.74 / 78.29 |
| 100 | Jitter | baseline | 8 | 14.25 / 40.58 | 54.67 / 669.03 | 55.92 / 669.98 | 6.84 / 13.95 |
| 100 | Jitter | candidate | 8 | 13.55 / 23.38 | 53.28 / 76.00 | 54.69 / 77.43 | 7.01 / 11.72 |
| 10,000 | AOT | baseline | 100 | 13.11 / 19.49 | 66.74 / 105.09 | 68.54 / 106.54 | 5.79 / 19.02 |
| 10,000 | AOT | candidate | 100 | 13.19 / 20.68 | 66.57 / 170.52 | 68.16 / 249.30 | 6.15 / 37.53 |
| 10,000 | Jitter | baseline | 100 | 12.94 / 23.21 | 48.51 / 81.40 | 50.09 / 82.88 | 6.05 / 11.94 |
| 10,000 | Jitter | candidate | 100 | 12.37 / 16.36 | 48.07 / 70.74 | 49.34 / 71.98 | 6.28 / 12.54 |
| 10,000 | AOT | baseline repeat | 100 | 13.47 / 18.67 | 70.12 / 84.73 | 71.60 / 86.10 | 6.13 / 8.54 |
| 10,000 | AOT | candidate repeat | 100 | 13.60 / 17.62 | 68.94 / 85.12 | 70.89 / 86.91 | 6.10 / 9.43 |
| 10,000 | Jitter | baseline repeat | 100 | 13.36 / 22.92 | 54.57 / 82.52 | 55.81 / 83.92 | 6.61 / 11.33 |
| 10,000 | Jitter | candidate repeat | 100 | 13.74 / 18.74 | 55.10 / 83.83 | 56.40 / 85.01 | 7.10 / 16.62 |
| 10,000 | AOT | baseline repeat reversed | 100 | 13.76 / 17.94 | 68.68 / 87.89 | 70.32 / 89.28 | 6.27 / 10.56 |
| 10,000 | AOT | candidate repeat reversed | 100 | 14.01 / 19.42 | 68.07 / 115.85 | 69.92 / 117.30 | 6.37 / 11.17 |
| 10,000 | Jitter | baseline repeat reversed | 100 | 13.81 / 21.40 | 53.97 / 106.43 | 55.38 / 108.48 | 7.08 / 17.01 |
| 10,000 | Jitter | candidate repeat reversed | 100 | 13.92 / 22.67 | 54.05 / 97.27 | 55.40 / 98.89 | 7.26 / 16.49 |
| 100,000 | AOT | baseline | 8 | 13.55 / 73.63 | 71.79 / 709.53 | 73.16 / 711.07 | 7.41 / 13.32 |
| 100,000 | AOT | candidate | 8 | 14.22 / 26.00 | 70.45 / 97.38 | 72.19 / 98.93 | 6.02 / 7.47 |
| 100,000 | Jitter | baseline | 8 | 14.60 / 86.72 | 65.70 / 1083.60 | 66.92 / 1084.53 | 7.84 / 11.65 |
| 100,000 | Jitter | candidate | 8 | 14.15 / 15.32 | 57.47 / 85.02 | 58.93 / 88.95 | 7.28 / 28.44 |
| 100 | AOT | baseline warm | 30 | — | 36.36 / 124.75 | 37.70 / 126.16 | 14.95 |
| 100 | AOT | candidate warm | 30 | — | 34.25 / 54.89 | 35.45 / 56.03 | 12.67 |
| 100 | Jitter | baseline warm | 30 | — | 8.66 / 46.80 | 10.13 / 48.01 | 14.22 |
| 100 | Jitter | candidate warm | 30 | — | 10.27 / 64.69 | 11.92 / 66.54 | 25.61 |
| 10,000 | AOT | baseline warm | 30 | — | 38.35 / 284.19 | 39.54 / 285.55 | 224.94 |
| 10,000 | AOT | candidate warm | 30 | — | 38.53 / 105.72 | 39.93 / 108.12 | 210.54 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.29 / 33.45 | 9.26 / 34.77 | 170.92 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.93 / 66.37 | 10.03 / 67.54 | 210.47 |

Across 300 fresh 10K pairs per runner including a repeat reversing
both binary arguments and roots, median combined Core checking fell
from 5.98 to 5.29 ms AOT and 6.32 to 5.57 Jitter. Median / p95 first
result went from 68.44 / 96.21 to 67.87 / 110.00 ms AOT and 52.80 /
98.74 to 52.66 / 88.48 Jitter. Time through exit went from 76.38 to
76.07 and 60.70 to 61.08 ms respectively. Median process-tree CPU
went from 96.54 to 96.53 and 96.69 to 96.42 ms. The reduction in
checking work has little effect on overall Jitter time.

Fresh AOT p95 rose in two of the three trials. On the reversed repeat
the six slowest candidate samples overlapped CPU 4 probes taking 1.60
to 19.83 times their median CPU time. Test checking, object handling,
loading and linking each accounted for the largest delay on at least
one sample. Keep the regression open. The 10K warm Jitter median
remained below 10 ms with a worse p95.

The first six cold pairs gave 1531 to 1827 ms AOT and 1710 to 1777
Jitter. Extend to 18 pairs alternating argument order. First result
went from 1633 to 1721 and 1663 to 1684 ms respectively. Median
paired differences were +25 ms and −54 ms, with −96 and −69 ms
in the extra twelve pairs. Median process-tree CPU rose from 2591 to
2720 and 2533 to 2644 ms. Median combined cold Core checking rose by
14 ms on each runner. The first six pairs' rise in production loading
did not persist. Cold throughput remains open.

Storage limited the control to `cargo xtask bench --record --only small`.
From the preceding after control, serial / parallel checking went from
119.53 / 101.57 to 109.44 / 95.77 ms and erasure from 3.34 / 2.42 to
7.03 / 2.83 ms. The previous standalone run had 124.93 / 102.91 and
4.15 / 2.07 ms. Medians of three new standalone repeats were 120.81 /
100.36 and 4.53 / 3.01 ms. The request's median test erasure across
300 pairs stayed near 2 ms. No change to erasure code.

### M28 — Pipeline the test frontend behind production loading

Production and tests select separate feature unions. Wait for the
production frontend to populate its portable type candidates and pinned
source pages. Then split the job budget between production verification
and the test frontend. The latter owns a separate frontend session,
buffers diagnostics and waits for production acceptance before reporting
or proceeding to verification. Both checks still precede guest execution.
Single-job builds, disk discovery, live edits and audit runs keep serial
target order. The new timing interval measures overlap on the request
clock. The coordinator charges only the exposed tail to the test load.

Compare c40416dd5 on CPUs 0–3 with the same prepared sysroot and warm
OS cache. Use release builds, two jobs, Gravel, two modules and explicit
method ranges. Alternate the order within pairs. Repeat 10K with a host
probe on CPU 4. Times are median / p95 ms. Exit measures the additional
wait after completion. Warm exit is once per session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 14.67 / 20.53 | 64.11 / 335.32 | 65.46 / 337.22 | 5.88 / 9.50 |
| 100 | AOT | candidate | 8 | 12.84 / 14.57 | 60.49 / 69.29 | 62.09 / 70.62 | 6.08 / 12.72 |
| 100 | Jitter | baseline | 8 | 13.00 / 17.98 | 49.76 / 286.65 | 51.07 / 287.73 | 7.78 / 12.99 |
| 100 | Jitter | candidate | 8 | 12.15 / 15.18 | 47.96 / 50.83 | 49.26 / 52.22 | 4.51 / 7.78 |
| 10,000 | AOT | baseline | 100 | 13.89 / 20.24 | 68.30 / 101.54 | 69.83 / 102.79 | 6.18 / 10.80 |
| 10,000 | AOT | candidate | 100 | 13.46 / 21.56 | 63.92 / 96.01 | 65.46 / 97.45 | 6.29 / 12.29 |
| 10,000 | Jitter | baseline | 100 | 12.62 / 17.87 | 49.21 / 61.07 | 50.49 / 62.55 | 6.47 / 9.61 |
| 10,000 | Jitter | candidate | 100 | 12.89 / 17.24 | 48.58 / 74.97 | 50.20 / 76.27 | 6.51 / 10.65 |
| 10,000 | AOT | baseline repeat | 100 | 13.23 / 17.52 | 70.06 / 96.93 | 71.48 / 97.93 | 6.32 / 12.49 |
| 10,000 | AOT | candidate repeat | 100 | 13.87 / 20.94 | 69.02 / 104.25 | 70.35 / 107.43 | 6.27 / 10.05 |
| 10,000 | Jitter | baseline repeat | 100 | 13.27 / 19.00 | 52.44 / 69.73 | 53.96 / 71.49 | 6.50 / 9.67 |
| 10,000 | Jitter | candidate repeat | 100 | 13.03 / 21.11 | 49.45 / 100.31 | 50.71 / 101.82 | 6.64 / 9.37 |
| 10,000 | AOT | baseline repeat reversed | 100 | 13.98 / 21.95 | 71.51 / 109.25 | 73.21 / 111.93 | 7.08 / 10.88 |
| 10,000 | AOT | candidate repeat reversed | 100 | 14.52 / 20.19 | 69.00 / 99.46 | 70.86 / 100.95 | 6.95 / 12.50 |
| 10,000 | Jitter | baseline repeat reversed | 100 | 12.62 / 15.94 | 49.24 / 64.56 | 50.54 / 65.76 | 6.35 / 10.01 |
| 10,000 | Jitter | candidate repeat reversed | 100 | 12.60 / 17.92 | 47.89 / 58.91 | 49.28 / 62.41 | 6.65 / 11.04 |
| 100,000 | AOT | baseline | 8 | 13.68 / 166.87 | 66.50 / 516.43 | 67.95 / 518.02 | 5.71 / 7.62 |
| 100,000 | AOT | candidate | 8 | 12.99 / 15.03 | 63.29 / 87.79 | 64.68 / 90.78 | 6.43 / 8.61 |
| 100,000 | Jitter | baseline | 8 | 13.77 / 38.37 | 52.41 / 116.63 | 53.89 / 118.27 | 6.04 / 11.18 |
| 100,000 | Jitter | candidate | 8 | 13.02 / 15.22 | 48.50 / 55.60 | 49.90 / 56.89 | 7.29 / 8.98 |
| 100 | AOT | baseline warm | 30 | — | 32.17 / 80.99 | 33.39 / 82.21 | 24.15 |
| 100 | AOT | candidate warm | 30 | — | 32.85 / 60.76 | 34.15 / 62.59 | 10.65 |
| 100 | Jitter | baseline warm | 30 | — | 7.94 / 33.77 | 9.14 / 35.04 | 15.15 |
| 100 | Jitter | candidate warm | 30 | — | 7.79 / 16.55 | 9.05 / 17.71 | 18.62 |
| 10,000 | AOT | baseline warm | 30 | — | 40.88 / 116.19 | 42.09 / 117.96 | 175.27 |
| 10,000 | AOT | candidate warm | 30 | — | 42.41 / 109.38 | 43.83 / 111.03 | 198.97 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.90 / 22.86 | 10.23 / 23.92 | 204.87 |
| 10,000 | Jitter | candidate warm | 30 | — | 9.03 / 29.53 | 10.33 / 30.55 | 187.13 |

Across all 300 pairs per runner including the reversed trial, median /
p95 first result went from 70.19 / 103.26 to 67.18 / 101.26 ms AOT
and 50.28 / 66.83 to 48.66 / 74.37 Jitter. Paired median differences
were −3.15 and −1.99 ms. Process-tree CPU went from 98.49 / 143.91
to 97.91 / 147.34 and 92.93 / 114.94 to 92.56 / 132.69 ms. Through
exit went from 78.45 / 113.70 to 75.60 / 116.99 and 58.04 / 76.71
to 56.84 / 98.05 ms. Jitter p95 improved in the reversed run only.

The first 200 pairs hid a median 3.10 ms of AOT frontend work and
3.36 ms for Jitter. Production checking through test loading went
from 10.28 to 7.51 ms AOT and 10.29 to 8.23 ms Jitter. Jitter cache
response time summed across both lanes rose from 3.94 to 5.74 ms.
Median reads stayed at 32 AOT and 38 Jitter, with 61,026 pinned bytes.
At 100K both versions alternate between 70,726 and 87,110 bytes,
exceeding the 4,096-function fixture's 80 KiB budget on alternate edits.
At 100 functions both versions read the small source in full. The
4,096-function gate remains unchanged. With 128 sibling modules the
method edit still recomputes 1 / 0 typed bodies, checks 3 / 6 bodies
and erases 3 / 14 instances in production / test. The free function
control checks 2 / 5 and erases 2 / 13.

In the first 200 pairs Jitter first result fell from 50.79 to 48.80 ms
but p95 rose from 68.33 to 85.86. Four of the first trial's six worst
candidate delays came from child execution. The repeat had delays in
initialization, production and test work. The six slowest candidate
edits overlapped CPU 4 probes at 1.37–4.01 times median CPU time.
That correlation cannot explain away the tail.

Six alternating cold pairs gave 1538 to 1668 ms AOT and 1512 to
1477 ms Jitter. Median process-tree CPU went from 2440 to 2581 and
2431 to 2385 ms respectively. The new scheduling path is inactive
on cold builds. Keep cold AOT open. Storage limited the xtask control
to small. From the preceding after control, serial / parallel checking
went from 109.44 / 95.77 to 129.68 / 98.82 ms, erasure from 7.03 /
2.83 to 5.19 / 3.83 ms. Neither checker nor erasure code changed.

### M29 — Leave zeroed image storage demand paged

The template allocated 8 MiB of slot storage and touched every page
before the first fork. Request zeroed bytes from the global allocator
in one fallible operation. Keep the original checked padded length,
alignment and Vec ownership. The optimization depends on the allocator.
Correctness requires zero contents even when reusing dirty storage.

Keep a 100-function method session open after its first test. On Linux
with 4 KiB pages, the isolated template went from 2,507 to 459 minor
faults and 8,612 to 420 KiB private dirty. The blank factory retained
7,676 KiB anonymous in both versions. Process-tree accounting can
miss the auto-reaped template. See the [measurement procedure](../perf/README.md#fresh-process-cpu-control).

Compare f98ca43df with the same prepared sysroot, two jobs on CPUs
0–3, release builds, warm OS cache, Gravel, two modules and explicit
method edits. Alternate order within pairs. Repeat 10K with a probe
on CPU 4. Times are median / p95 ms. Exit measures the additional
wait after completion, once per session on warm runs.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 14.48 / 30.96 | 66.15 / 693.72 | 67.58 / 696.57 | 6.88 / 33.89 |
| 100 | AOT | candidate | 8 | 14.49 / 17.41 | 69.41 / 96.57 | 70.89 / 98.11 | 10.18 / 59.85 |
| 100 | Jitter | baseline | 8 | 13.30 / 17.35 | 51.45 / 57.97 | 53.00 / 59.35 | 7.57 / 11.39 |
| 100 | Jitter | candidate | 8 | 14.81 / 32.85 | 51.92 / 118.24 | 53.29 / 135.44 | 7.52 / 159.04 |
| 10,000 | AOT | baseline | 100 | 14.99 / 23.58 | 75.12 / 368.65 | 77.03 / 369.67 | 7.41 / 21.32 |
| 10,000 | AOT | candidate | 100 | 14.40 / 21.86 | 74.10 / 122.17 | 75.84 / 124.06 | 7.51 / 15.64 |
| 10,000 | Jitter | baseline | 100 | 13.35 / 20.52 | 52.20 / 140.10 | 53.49 / 141.93 | 7.31 / 13.04 |
| 10,000 | Jitter | candidate | 100 | 13.92 / 18.57 | 49.39 / 67.24 | 50.78 / 68.64 | 6.74 / 12.20 |
| 10,000 | AOT | baseline repeat | 100 | 13.80 / 21.41 | 65.96 / 102.18 | 67.48 / 103.58 | 6.20 / 10.75 |
| 10,000 | AOT | candidate repeat | 100 | 13.35 / 18.73 | 64.64 / 89.00 | 66.15 / 90.40 | 6.24 / 9.21 |
| 10,000 | Jitter | baseline repeat | 100 | 12.92 / 18.79 | 50.61 / 98.22 | 51.93 / 100.07 | 6.71 / 12.78 |
| 10,000 | Jitter | candidate repeat | 100 | 12.90 / 17.99 | 46.17 / 61.51 | 47.65 / 65.06 | 6.22 / 8.83 |
| 100,000 | AOT | baseline | 8 | 17.78 / 22.87 | 79.91 / 107.02 | 81.40 / 108.49 | 6.28 / 11.48 |
| 100,000 | AOT | candidate | 8 | 16.48 / 43.32 | 95.94 / 202.05 | 98.91 / 210.36 | 6.82 / 150.83 |
| 100,000 | Jitter | baseline | 8 | 12.15 / 14.55 | 43.53 / 62.30 | 44.92 / 63.65 | 4.58 / 6.45 |
| 100,000 | Jitter | candidate | 8 | 11.26 / 16.11 | 45.61 / 57.43 | 46.91 / 58.87 | 5.61 / 7.72 |
| 100 | AOT | baseline warm | 30 | — | 31.48 / 47.15 | 32.81 / 48.44 | 9.81 |
| 100 | AOT | candidate warm | 30 | — | 30.63 / 36.31 | 32.32 / 37.39 | 11.82 |
| 100 | Jitter | baseline warm | 30 | — | 5.40 / 6.72 | 6.45 / 7.86 | 8.43 |
| 100 | Jitter | candidate warm | 30 | — | 5.43 / 7.50 | 6.43 / 8.76 | 12.63 |
| 10,000 | AOT | baseline warm | 30 | — | 37.86 / 50.79 | 39.25 / 52.55 | 151.26 |
| 10,000 | AOT | candidate warm | 30 | — | 40.54 / 138.18 | 41.86 / 146.24 | 170.35 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.80 / 24.76 | 7.81 / 25.81 | 187.24 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.11 / 11.55 | 8.16 / 12.53 | 185.00 |

Across both 10K trials median Jitter image setup went from 3.89 to
1.14 ms, children from 7.84 to 7.33 ms. First result median / p95
went from 51.43 / 114.81 to 47.58 / 65.52 ms. The median paired
difference was −3.64 ms, faster in 140 of 200 pairs. Initialization
was 13.23 to 13.26 ms. Through exit went from 60.37 / 134.45 to
55.16 / 77.65 and reported process-tree CPU from 95.74 / 158.98 to
95.02 / 125.51 ms. The large baseline outliers make the p95 savings
uncertain. At 100K image setup fell from 3.60 to 0.97 ms but the
first-result paired median difference was +0.16 ms.

AOT never uses the Jitter allocation. Across 200 pairs, first result
went from 69.91 / 154.82 to 68.64 / 115.46 ms, through exit from
79.03 / 181.35 to 77.17 / 139.54 ms and CPU from 100.88 / 198.84
to 99.64 / 149.08 ms. The 100K and 10K warm AOT results worsened.
At 100K the worst candidate stalls included initialization and linking.
Six alternating cold pairs gave 1678 to 1760 ms AOT and 1572 to
1495 ms Jitter, CPU 2649 to 2697 and 2557 to 2477 ms respectively.
Keep AOT tails and cold throughput open. With the same small-only
storage constraint, xtask checking from the previous control went
from 129.68 / 98.82 to 109.83 / 98.81 ms serial / parallel and
erasure from 5.19 / 3.83 to 4.19 / 2.00 ms.

### M27 — Look up pending declarations on binding failure

A missing runtime binding needs the exact source location of a pending
standard library declaration. The test interface was scanning every
library function and formatting paths for all pending declarations on
each fresh executable build. It also cloned that index on live edits.
Keep the resolution and signature snapshots for the lifetime of live
request metadata. Only search them after a missing binding. The search
keeps last-match behavior and strips generic arguments as before.
One-shot builds still discard the full frontend tables before codegen
and keep a compact index. Move that work out of package-interface timing
into `pending-declarations`. Live requests must never run that stage.
A regression alternates a call to an unimplemented primitive between
unreachable and reachable and checks the diagnostic and recovery.

Two scheduling probes preceded this change. In 45 paired 10K edits,
passing source pages, type candidates and the finite generic graph to
a concurrent frontend as each became available cut median production
load through test load from 15.31 to 14.13 ms Jitter. Median paired
first result worsened by 1.74 ms. In another 45 pairs, starting the
blank worker before restoring the compiler improved paired first
result by 2.74 ms but raised median initialization from 13.54 to
16.08 ms. Neither experiment is in the candidate below.

Compare c4123ad42 on CPUs 0–3 with the same prepared sysroot and warm
OS cache. Release, two jobs, Gravel, two modules, explicit method edits,
alternating order within pairs. Repeat 10K with a host probe on CPU 4.
Times are median / p95 ms. Exit is additional time after completion,
once per session on warm runs.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 14.69 / 20.00 | 67.80 / 73.79 | 69.18 / 75.37 | 5.84 / 8.83 |
| 100 | AOT | candidate | 8 | 13.56 / 15.51 | 62.76 / 67.79 | 64.90 / 69.27 | 6.73 / 7.67 |
| 100 | Jitter | baseline | 8 | 14.96 / 17.74 | 47.67 / 177.46 | 49.16 / 186.63 | 5.20 / 23.82 |
| 100 | Jitter | candidate | 8 | 14.84 / 19.60 | 48.05 / 64.90 | 49.35 / 66.35 | 5.82 / 7.47 |
| 10,000 | AOT | baseline | 100 | 12.86 / 19.94 | 64.63 / 99.20 | 66.26 / 100.79 | 6.18 / 12.84 |
| 10,000 | AOT | candidate | 100 | 13.46 / 19.52 | 62.27 / 84.41 | 63.70 / 85.97 | 6.05 / 10.76 |
| 10,000 | Jitter | baseline | 100 | 13.60 / 20.39 | 49.15 / 81.42 | 50.76 / 81.96 | 6.63 / 10.77 |
| 10,000 | Jitter | candidate | 100 | 13.64 / 18.91 | 48.53 / 66.40 | 49.88 / 67.84 | 6.82 / 11.15 |
| 10,000 | AOT | baseline repeat | 100 | 13.48 / 19.30 | 67.01 / 122.06 | 69.14 / 123.32 | 6.39 / 11.95 |
| 10,000 | AOT | candidate repeat | 100 | 13.51 / 18.97 | 66.35 / 79.57 | 68.30 / 84.12 | 6.26 / 11.49 |
| 10,000 | Jitter | baseline repeat | 100 | 13.56 / 18.78 | 47.72 / 76.24 | 48.94 / 77.48 | 5.94 / 11.21 |
| 10,000 | Jitter | candidate repeat | 100 | 12.82 / 20.26 | 45.64 / 66.54 | 46.95 / 68.31 | 5.79 / 13.28 |
| 100,000 | AOT | baseline | 8 | 12.33 / 17.19 | 62.55 / 69.21 | 64.16 / 70.61 | 5.30 / 6.69 |
| 100,000 | AOT | candidate | 8 | 11.62 / 15.04 | 60.36 / 76.95 | 61.71 / 78.37 | 5.45 / 6.64 |
| 100,000 | Jitter | baseline | 8 | 13.40 / 19.86 | 49.31 / 54.97 | 50.65 / 56.13 | 6.94 / 8.66 |
| 100,000 | Jitter | candidate | 8 | 12.64 / 29.76 | 49.21 / 514.64 | 50.36 / 515.80 | 5.93 / 16.68 |
| 100 | AOT | baseline warm | 30 | — | 31.89 / 48.01 | 33.25 / 49.21 | 11.72 |
| 100 | AOT | candidate warm | 30 | — | 31.06 / 51.96 | 32.33 / 53.09 | 20.07 |
| 100 | Jitter | baseline warm | 30 | — | 6.90 / 10.31 | 8.05 / 11.52 | 11.88 |
| 100 | Jitter | candidate warm | 30 | — | 6.92 / 11.05 | 8.04 / 14.62 | 9.92 |
| 10,000 | AOT | baseline warm | 30 | — | 43.00 / 56.96 | 44.43 / 58.63 | 185.57 |
| 10,000 | AOT | candidate warm | 30 | — | 44.14 / 273.28 | 45.57 / 274.98 | 233.31 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.67 / 13.92 | 7.82 / 14.86 | 171.00 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.41 / 17.30 | 8.56 / 18.48 | 191.69 |
| 10,000 | AOT | baseline repeat warm | 60 | — | 38.15 / 45.10 | 39.42 / 46.34 | 208.03 |
| 10,000 | AOT | candidate repeat warm | 60 | — | 37.64 / 47.79 | 38.96 / 48.92 | 164.42 |
| 10,000 | Jitter | baseline repeat warm | 60 | — | 8.08 / 11.72 | 9.26 / 12.88 | 194.57 |
| 10,000 | Jitter | candidate repeat warm | 60 | — | 7.59 / 9.90 | 8.75 / 11.09 | 172.44 |

Across the two 10K trials median combined package-interface work
went from 1.484 to 0.031 ms AOT and 1.598 to 0.034 ms Jitter.
Median exposed test load fell from 3.51 to 1.86 and 5.49 to
3.87 ms respectively. Jitter image preparation after service startup
rose from 1.12 to 1.89 ms. This includes any remaining wait for
the blank worker. Median counts stayed at 32 / 38 reads AOT / Jitter
and 61,026 pinned bytes.

Over 200 pairs per runner median / p95 first result went from
66.11 / 114.95 to 64.93 / 82.68 ms AOT and 48.32 / 81.42 to
47.55 / 66.54 Jitter. Median paired differences were −2.34 ms and
−1.58 ms. Through exit went from 74.35 / 133.38 to 73.39 / 91.94
and 56.20 / 90.23 to 55.70 / 76.30 ms. Process-tree CPU went from
95.10 / 167.37 to 94.17 / 117.00 and 96.53 / 136.14 to 95.30 /
133.44 ms. Initialization remained above 10 ms.

The worst 100K Jitter sample took 515 ms, including 239 ms of test
typing. Gravel recorded 108 ms aggregate response time across
46 reads. These times can overlap. Keep the tail open. Six alternating
cold pairs gave 1925 to 1958 ms AOT and 1716 to 1704 Jitter with CPU
2939 to 2992 and 2661 to 2642 ms respectively. Storage limited xtask
to small. From the preceding control, checking went from 109.83 /
98.81 to 125.17 / 111.43 ms serial / parallel and erasure from 4.19 /
2.00 to 3.30 / 2.41 ms. No checker or erasure source changed.

The warm repeat reverses the binary order. The initial warm regression
did not reproduce at the median. Warm AOT p95 rose in both runs.

### M24 — Separate Jitter worker and object timings

Time ORC initialization in the blank factory and report it once in
the readiness handshake. Split the coordinator's image interval at
factory acquisition. The worker clock can overlap compilation. The
[measurement guide](../perf/README.md#startup-attribution) also describes
the opt-in per-object trace. Tests check the interval partition and a
traced rejection followed by successful worker acquisition.

In a separate 40-edit Jitter trace at 10K, the median test loaded
11 objects. Summed lazy materialization time was 6.54 ms median,
object delivery 4.93 and linking 1.68. Delivery included 1.54 ms
native cache lookups, 0.39 queueing, 0.45 codegen and 0.22 writes.
Promotion took another 2.65 ms overlapping the test. Median total
child time was 8.47 ms with tracing on. These medians are independent.

Two discarded 80-pair Jitter probes at 10K used the instrumented
baseline. Launching the factory when library admission finished cut
median acquisition from 1.04 to 0.08 ms. Startup grew from 13.30 to
16.43 ms and first result from 47.63 to 49.13 ms. Probing native
objects directly before shard dispatch cut child time from 7.19 to
6.78 ms. First result went from 46.92 / 71.39 to 46.34 / 75.62 ms
median / p95, with an extra probe on misses. Keep the existing
coalescing and job limits.

Compare d5c34b511 with object tracing off. Release, two jobs on CPUs
0–3, prepared sysroot, warm OS cache, Gravel, two modules, explicit
method edits, alternating order within pairs. Repeat 10K with a probe
on CPU 4. Times are median / p95 ms. Exit is additional time after
completion, once per session on warm runs.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 15.32 / 31.27 | 64.20 / 102.34 | 65.69 / 103.95 | 6.43 / 9.63 |
| 100 | AOT | candidate | 8 | 15.26 / 22.88 | 66.73 / 324.50 | 68.39 / 341.62 | 7.44 / 110.74 |
| 100 | Jitter | baseline | 8 | 15.24 / 18.36 | 50.78 / 55.97 | 52.23 / 57.20 | 7.56 / 12.65 |
| 100 | Jitter | candidate | 8 | 13.02 / 16.01 | 49.42 / 53.12 | 50.74 / 54.96 | 7.98 / 12.17 |
| 10,000 | AOT | baseline | 100 | 13.69 / 18.67 | 67.76 / 101.48 | 69.23 / 130.31 | 7.05 / 11.31 |
| 10,000 | AOT | candidate | 100 | 14.08 / 20.82 | 67.50 / 101.07 | 68.92 / 102.43 | 6.95 / 11.82 |
| 10,000 | Jitter | baseline | 100 | 13.25 / 18.35 | 47.09 / 63.30 | 48.65 / 64.46 | 6.50 / 12.64 |
| 10,000 | Jitter | candidate | 100 | 13.18 / 19.54 | 47.34 / 64.74 | 48.66 / 66.07 | 6.77 / 10.51 |
| 10,000 | AOT | baseline repeat | 100 | 13.76 / 20.07 | 64.98 / 108.37 | 66.43 / 111.52 | 6.19 / 10.74 |
| 10,000 | AOT | candidate repeat | 100 | 14.05 / 19.69 | 63.78 / 102.74 | 65.51 / 106.00 | 6.22 / 10.94 |
| 10,000 | Jitter | baseline repeat | 100 | 13.52 / 23.77 | 46.91 / 95.18 | 48.33 / 99.27 | 6.70 / 37.61 |
| 10,000 | Jitter | candidate repeat | 100 | 14.20 / 24.25 | 48.17 / 80.02 | 49.67 / 82.21 | 6.60 / 12.32 |
| 100,000 | AOT | baseline | 8 | 15.05 / 19.35 | 71.49 / 85.15 | 73.08 / 86.59 | 6.16 / 9.31 |
| 100,000 | AOT | candidate | 8 | 12.96 / 19.74 | 66.47 / 96.91 | 67.69 / 98.04 | 6.78 / 8.58 |
| 100,000 | Jitter | baseline | 8 | 15.95 / 21.20 | 51.62 / 66.38 | 52.64 / 67.69 | 7.87 / 9.83 |
| 100,000 | Jitter | candidate | 8 | 15.35 / 18.00 | 51.72 / 408.76 | 54.23 / 418.00 | 6.85 / 60.12 |
| 100 | AOT | baseline warm | 30 | — | 34.21 / 335.93 | 35.41 / 343.04 | 12.12 |
| 100 | AOT | candidate warm | 30 | — | 33.90 / 42.30 | 35.13 / 44.84 | 11.64 |
| 100 | Jitter | baseline warm | 30 | — | 7.63 / 11.30 | 8.85 / 12.37 | 18.16 |
| 100 | Jitter | candidate warm | 30 | — | 7.46 / 15.32 | 8.51 / 15.38 | 12.40 |
| 10,000 | AOT | baseline warm | 30 | — | 40.15 / 51.79 | 41.45 / 53.58 | 227.68 |
| 10,000 | AOT | candidate warm | 30 | — | 41.39 / 168.35 | 43.05 / 213.32 | 189.66 |
| 10,000 | Jitter | baseline warm | 30 | — | 8.58 / 13.45 | 9.68 / 14.88 | 225.51 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.91 / 11.26 | 9.94 / 12.22 | 342.74 |

Across 200 pairs at 10K Jitter worker ORC startup took 18.79 / 26.81
ms concurrent with 18.17 / 32.21 ms of production and test loading
and checking. The coordinator spent 0.58 / 6.20 ms acquiring the
factory and 0.87 / 1.50 ms in the rest of image preparation. The
entire image phase took 1.67 / 7.75 ms. Quantiles need not sum.
Children took 7.32 / 11.31 ms. Initialization took 13.50 / 20.49 ms
before the first worker launch. Starting LLVM after initialization
leaves little scope for compiler-only changes to reach 30 ms.

AOT first result went from 66.67 / 108.37 to 65.33 / 102.74 ms,
Jitter from 46.91 / 90.97 to 47.78 / 71.80. Paired median differences
were −1.06 and +0.60 ms respectively. Through exit was 74.59 / 136.11
to 74.05 / 123.11 and 55.03 / 138.71 to 56.00 / 88.68 ms. Reported
process-tree CPU went from 98.62 / 181.74 to 96.59 / 144.58 and
96.13 / 159.93 to 95.97 / 136.27 ms. The 409 ms Jitter sample at
100K included 165 ms in children and 99 ms in test checking. The
worst warm AOT sample spent 117 ms loading production. Keep tails
and the Jitter median increase open.

Six alternating cold pairs gave 1829 to 1757 ms AOT and 1642 to
1607 Jitter, CPU 2827 to 2696 and 2595 to 2590 ms respectively.
Storage limited xtask to small. From the preceding control, checking
went from 125.17 / 111.43 to 103.58 / 110.47 ms serial / parallel,
erasure from 3.30 / 2.41 to 5.42 / 3.40 ms. No change to either pass.

### M29 — Package LLVM for the ORC worker

On Debian 13 x86-64, 50 fresh processes timed only the dynamic load
of system LLVM 19.1.7 at 17.64 / 24.70 ms median / p95. Z3 alone took
1.13 / 1.89. A private library linked with LLD from the corresponding
static archives reduced LLVM loading to 2.57 / 3.29 over 40 processes.
A loader-path experiment using the same release executable on both
sides of 70 pairs reduced 10K fresh Jitter first result from 51.09 to
46.84 ms and CPU from 100.97 to 83.60 ms. ORC mostly overlaps the
compiler, so only part of the CPU saving reaches the user.

The [packaging script](../jitter/README.md#optional-smaller-orc-runtime)
uses GNU ld and checks the exact export list. The runtime is 29,034,048
bytes alongside a 129,673,080 byte system LLVM. It keeps LLJIT, the x86
target and the same ORC APIs. The coordinator, emitted objects,
verification and artifact keys are unchanged. System LLVM remains the
fallback. The measured speedup requires the packaged runtime.

Compare 300eeec6d with the release driver using this runtime. Same two
jobs on CPUs 0–3, two modules, explicit method range edits, prepared
sysroot, warm OS cache, separate Gravel stores. Alternate baseline and
candidate, retain all samples. Times in ms, median / p95. Exit is the
additional wait after completion.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.04 / 15.20 | 56.33 / 66.22 | 57.87 / 67.51 | 5.64 / 6.09 |
| 100 | AOT | candidate | 8 | 13.20 / 15.72 | 55.54 / 69.26 | 56.97 / 70.60 | 5.45 / 6.83 |
| 100 | Jitter | baseline | 8 | 13.11 / 29.67 | 42.91 / 362.07 | 44.22 / 363.21 | 6.56 / 11.01 |
| 100 | Jitter | candidate | 8 | 12.41 / 15.69 | 36.27 / 43.18 | 37.50 / 44.36 | 5.55 / 6.26 |
| 10,000 | AOT | baseline | 100 | 13.04 / 17.01 | 58.68 / 84.22 | 59.99 / 85.75 | 5.77 / 8.99 |
| 10,000 | AOT | candidate | 100 | 13.12 / 20.26 | 59.09 / 234.53 | 60.75 / 235.61 | 5.81 / 11.90 |
| 10,000 | Jitter | baseline | 100 | 13.22 / 20.79 | 45.02 / 72.19 | 46.18 / 73.40 | 6.27 / 10.97 |
| 10,000 | Jitter | candidate | 100 | 12.94 / 18.39 | 40.32 / 58.99 | 41.50 / 61.68 | 5.53 / 10.91 |
| 10,000 | AOT | baseline repeat | 100 | 12.95 / 21.49 | 60.53 / 96.84 | 61.88 / 98.83 | 5.87 / 10.53 |
| 10,000 | AOT | candidate repeat | 100 | 12.71 / 18.75 | 61.21 / 80.65 | 62.50 / 81.85 | 5.87 / 11.02 |
| 10,000 | Jitter | baseline repeat | 100 | 12.00 / 16.95 | 42.93 / 55.04 | 44.25 / 56.44 | 4.65 / 7.47 |
| 10,000 | Jitter | candidate repeat | 100 | 11.95 / 15.60 | 37.54 / 47.86 | 38.79 / 49.15 | 3.88 / 6.67 |
| 100,000 | AOT | baseline | 8 | 18.82 / 31.68 | 81.23 / 570.46 | 82.90 / 573.15 | 6.71 / 19.54 |
| 100,000 | AOT | candidate | 8 | 15.82 / 21.26 | 75.90 / 87.33 | 78.12 / 88.60 | 6.92 / 10.94 |
| 100,000 | Jitter | baseline | 8 | 14.06 / 31.44 | 50.80 / 65.87 | 51.98 / 66.97 | 6.94 / 12.40 |
| 100,000 | Jitter | candidate | 8 | 11.64 / 15.66 | 43.24 / 46.27 | 44.47 / 47.75 | 5.74 / 8.49 |
| 100 | AOT | baseline warm | 30 | — | 35.41 / 72.72 | 37.04 / 74.01 | 10.36 |
| 100 | AOT | candidate warm | 30 | — | 35.26 / 58.37 | 36.64 / 59.65 | 12.02 |
| 100 | Jitter | baseline warm | 30 | — | 6.77 / 8.02 | 7.89 / 8.99 | 12.01 |
| 100 | Jitter | candidate warm | 30 | — | 6.58 / 10.14 | 7.65 / 11.45 | 9.28 |
| 10,000 | AOT | baseline warm | 30 | — | 39.99 / 142.12 | 41.19 / 144.29 | 196.77 |
| 10,000 | AOT | candidate warm | 30 | — | 38.68 / 46.52 | 39.87 / 48.39 | 179.48 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.64 / 22.19 | 8.65 / 24.20 | 182.71 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.67 / 12.28 | 8.65 / 13.57 | 186.30 |

Across 200 10K pairs, Jitter first result fell from 43.84 / 68.21
to 38.81 / 54.66 ms, faster in 156 pairs. Through exit went from
50.73 / 80.84 to 44.73 / 62.88 ms. CPU fell from 88.28 / 131.67
to 71.03 / 93.62 ms, lower in 191 pairs. Median worker ORC went
from 17.63 to 3.60 ms, acquisition wait from 1.57 to 0.07,
compiler loads and checks from 16.09 to 14.65, children from 6.66
to 5.94. Initialization still took 12.36 ms. The fastest
candidate took 28.92 ms. The median remains
above target.

AOT went from 59.50 / 94.31 to 60.23 / 95.99 ms, through exit
66.79 / 100.70 to 68.15 / 105.52, CPU 87.15 / 125.48 to
89.61 / 131.51. First series candidate tails included 256 ms
linking and 111 ms production load on different edits. The repeat
reversed the p95 shift. A separate CPU probe on CPU 4 recorded
3.03–3.97 times its usual CPU cost during the four slowest AOT
edits of the repeat, all baseline. The probe does not explain the
first series. Keep AOT tails open. Neither AOT path loads ORC.

Six alternating 10K cold pairs gave AOT medians of 1596 to 1618 ms
and Jitter 1665 to 1568, CPU 2534 to 2512 and 2569 to 2516.
Storage limited xtask to small. Serial / parallel checking went from
103.58 / 110.47 to 102.82 / 87.25 ms and erasure from 5.42 / 3.40
to 3.35 / 1.44. No changes to either pass.

The demo emitter calls full LLVM directly. Loading the smaller ORC
runtime there initialized the wrong target registry and failed 11
tests. Keep demo builds and unit tests on system LLVM and assert
that both registration pointers agree. With that fix and the runtime
installed, all 26 unit tests and the embedding example passed. A
further 25 release pairs with coordinator mapping checks gave Jitter
45.88 / 90.18 to 43.45 / 61.00 ms and AOT 64.54 / 192.90 to
62.94 / 85.56. The paired median Jitter difference was −5.19 ms.

### M26 — Read compact Gravel runs on the shard owner

Compare 3fc993ecb with Gravel's inline positional reads on the two
dedicated owners of the compact store. The existing automatic path
dispatches file reads to an additional blocking pool on this build.
The wide layout still selects the automatic backend. Keep the same
shard count, independent publications, pinned response buffers, checks
and WAL recovery. A slow file read can stall other requests on that
owner. These trials measure ordinary warm OS caches on local storage.
Cold project measurements start without artifacts. They do not measure
an existing database on cold storage.

Exploratory controls guided the choice. With the smaller LLVM runtime, starting
the test frontend early and sending source readiness, typed candidates
and generic growth across channels saved 0.01 ms paired median Jitter
over 45 pairs. Opening the database on a separate thread before worker
launch saved 0.12 ms and cost 3.47 ms AOT over another 45. Preloading
jemalloc cost 1.48 ms Jitter and 11.03 ms AOT over 38 pairs. A mimalloc
preload did not complete Jitter initialization. Discard all four probes.

In 70 exploratory pairs inline reads reduced aggregate median Gravel
response from 6.23 to 3.18 ms Jitter and 3.32 to 2.18 ms AOT.
First result improved in 41 and 38 pairs respectively, with worse p95
in both runners. Repeat with the same prepared sysroot, packaged ORC
runtime, two jobs on CPUs 0–3 and independent Gravel projects. Alternate
the release binaries, edit a method by explicit range across two modules
and add the host probe on CPU 4 for the second 10K series. Report median
/ p95 ms including all samples. Exit is the additional time after
completion, once per warm session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.03 / 26.91 | 69.33 / 82.08 | 70.73 / 83.47 | 6.63 / 8.79 |
| 100 | AOT | candidate | 8 | 14.61 / 20.36 | 66.44 / 72.48 | 67.82 / 73.83 | 6.74 / 8.69 |
| 100 | Jitter | baseline | 8 | 17.18 / 29.41 | 49.34 / 56.72 | 50.40 / 57.92 | 6.86 / 13.04 |
| 100 | Jitter | candidate | 8 | 17.53 / 22.39 | 49.31 / 293.61 | 50.80 / 311.19 | 6.61 / 25.34 |
| 10,000 | AOT | baseline | 100 | 13.57 / 18.09 | 63.75 / 97.37 | 65.41 / 100.14 | 6.26 / 10.85 |
| 10,000 | AOT | candidate | 100 | 14.12 / 17.96 | 62.52 / 91.01 | 63.83 / 92.48 | 6.05 / 10.38 |
| 10,000 | Jitter | baseline | 100 | 12.28 / 16.07 | 39.01 / 46.03 | 40.29 / 47.27 | 4.40 / 7.50 |
| 10,000 | Jitter | candidate | 100 | 12.71 / 16.59 | 37.91 / 47.49 | 39.22 / 48.72 | 4.88 / 7.53 |
| 10,000 | AOT | baseline repeat | 100 | 12.91 / 23.01 | 62.33 / 107.77 | 63.91 / 109.38 | 5.93 / 16.28 |
| 10,000 | AOT | candidate repeat | 100 | 13.29 / 20.40 | 63.17 / 101.45 | 65.19 / 103.44 | 6.14 / 16.52 |
| 10,000 | Jitter | baseline repeat | 100 | 11.51 / 17.22 | 37.32 / 49.46 | 38.53 / 50.62 | 4.07 / 7.94 |
| 10,000 | Jitter | candidate repeat | 100 | 12.04 / 17.82 | 35.94 / 53.74 | 37.39 / 55.26 | 4.16 / 9.75 |
| 100,000 | AOT | baseline | 8 | 16.53 / 22.16 | 76.73 / 98.18 | 77.98 / 102.16 | 6.16 / 33.82 |
| 100,000 | AOT | candidate | 8 | 15.72 / 111.45 | 68.36 / 269.75 | 69.82 / 270.98 | 6.92 / 15.23 |
| 100,000 | Jitter | baseline | 8 | 14.31 / 16.99 | 45.05 / 58.20 | 46.22 / 59.80 | 6.03 / 9.09 |
| 100,000 | Jitter | candidate | 8 | 15.24 / 31.79 | 45.42 / 483.09 | 46.68 / 495.37 | 6.04 / 86.88 |
| 100,000 | AOT | baseline repeat | 40 | 13.47 / 28.21 | 69.37 / 128.29 | 70.63 / 129.75 | 6.85 / 26.32 |
| 100,000 | AOT | candidate repeat | 40 | 14.24 / 17.64 | 64.38 / 85.65 | 65.90 / 88.89 | 6.40 / 10.30 |
| 100,000 | Jitter | baseline repeat | 40 | 12.58 / 21.05 | 45.35 / 52.46 | 46.63 / 54.03 | 5.45 / 9.05 |
| 100,000 | Jitter | candidate repeat | 40 | 13.04 / 19.43 | 41.79 / 64.77 | 43.32 / 72.87 | 5.96 / 23.95 |
| 100 | AOT | baseline warm | 30 | — | 35.56 / 53.32 | 36.86 / 54.82 | 11.67 |
| 100 | AOT | candidate warm | 30 | — | 34.81 / 90.96 | 36.06 / 92.14 | 11.78 |
| 100 | Jitter | baseline warm | 30 | — | 7.45 / 11.72 | 8.75 / 12.92 | 9.11 |
| 100 | Jitter | candidate warm | 30 | — | 7.33 / 14.31 | 8.68 / 15.82 | 12.12 |
| 10,000 | AOT | baseline warm | 30 | — | 53.25 / 259.22 | 54.46 / 308.53 | 197.41 |
| 10,000 | AOT | candidate warm | 30 | — | 49.78 / 75.54 | 51.23 / 76.98 | 258.10 |
| 10,000 | Jitter | baseline warm | 30 | — | 5.84 / 10.56 | 6.92 / 11.63 | 190.40 |
| 10,000 | Jitter | candidate warm | 30 | — | 6.70 / 8.57 | 7.69 / 9.78 | 204.59 |

Across 200 fresh 10K pairs, median / p95 aggregate read time fell
from 4.99 / 8.85 to 2.77 / 6.87 ms Jitter and 3.01 / 7.85 to
2.35 / 6.70 AOT. Jitter response time fell in 161 pairs, AOT in
139. Jitter's exposed test frontend fell from 2.31 to 0.87 ms.
First result improved in 121 Jitter pairs with a paired median of
−1.84 ms. AOT split evenly with −0.02 ms. Pooled first result
went from 38.07 / 47.65 to 37.36 / 49.91 ms Jitter and
63.27 / 107.77 to 62.57 / 99.20 AOT. Through exit went from
44.18 / 56.03 to 43.33 / 58.24 and 72.28 / 114.79 to
71.09 / 116.54 respectively. CPU went from 70.34 / 84.78 to
70.99 / 94.16 and 93.23 / 135.56 to 93.96 / 143.80. Keep the
higher Jitter p95 open. During the three slowest AOT edits of the
repeat, the unrelated probe took 5.5 to 21.3 times its median CPU.

Six alternating cold pairs gave median first results of 1516 to
1376 ms Jitter and 1650 to 1656 AOT. CPU went from 2464 to 2311
and 2559 to 2567 ms. Jitter's cold exit increased from 188 to
220 ms. Small serial / parallel checking went from 102.82 / 87.25
to 102.98 / 92.86 ms and erasure from 3.35 / 1.44 to 4.50 / 2.16.
Neither stage uses this adapter in the xtask benchmark. Disk space
limited the control to small.

Repeat 100K with 40 pairs after making backend selection explicit
at each constructor and adding the compatibility test. The first
series included 307 ms of child execution in one Jitter sample
and 201 ms of launch plus initialization for one AOT edit. In the
repeat each runner improved in 25 pairs. Median / p95 aggregate
reads fell from 6.91 / 11.65 to 4.00 / 10.50 ms Jitter and
5.18 / 10.89 to 3.32 / 8.19 AOT. Jitter first result p95 rose
from 52.46 to 64.77 ms. The two slowest pairs on both sides were
edits 16 and 32. The next slowest candidate spent 19.2 ms in child
execution. The sub-3 ms read target still needs work at 100K.

### M25 — share resolved uses by file

Compare ea366d4f4 with immutable per-file token references in the
prepared resolver prefix. A temporary release probe decoded the complete
prefix, then its individual fields using postcard. Removing 30,182 uses
from the baseline's 25 files took the name tables from 808 to 27 µs.
In three alternating runs of 51 decodes per binary on CPU 1, the median
of the run medians went from 702 to 148 µs for the name tables and
2117 to 1536 µs for the full prefix. The prefix grows from 3,855,308
to 4,064,307 bytes. Validate all fixed-width rows on load and share
one decoded vector per demanded file across client clones. Keep the
existing stamp, digest and target checks. A writable client detaches.

Use the [startup worker protocol](#m25--share-the-startup-workers)
with separate prepared sysroots, populated Gravel stores and the
packaged LLVM 19 ORC runtime for both binaries. Two jobs, CPUs 0–3,
warm OS caches, alternating first runner. The 10K repeat includes
the host probe on CPU 4. Median / nearest-rank p95 ms. Exit is extra
time after completion, once per live series.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 16.62 / 31.68 | 75.12 / 104.29 | 76.62 / 105.73 | 8.61 / 10.18 |
| 100 | AOT | candidate | 8 | 16.25 / 33.74 | 99.03 / 208.13 | 100.31 / 211.14 | 6.20 / 21.26 |
| 100 | Jitter | baseline | 8 | 14.60 / 25.13 | 48.06 / 69.95 | 49.31 / 71.37 | 7.12 / 12.03 |
| 100 | Jitter | candidate | 8 | 13.52 / 20.55 | 42.32 / 63.01 | 43.64 / 64.91 | 6.92 / 9.63 |
| 10,000 | AOT | baseline | 100 | 14.58 / 21.76 | 66.99 / 100.88 | 69.03 / 103.57 | 6.62 / 13.60 |
| 10,000 | AOT | candidate | 100 | 13.99 / 20.11 | 64.52 / 84.53 | 65.73 / 86.80 | 6.34 / 11.10 |
| 10,000 | Jitter | baseline | 100 | 13.28 / 20.90 | 41.40 / 72.38 | 42.80 / 73.51 | 6.57 / 14.10 |
| 10,000 | Jitter | candidate | 100 | 13.21 / 20.17 | 41.46 / 61.03 | 42.84 / 62.34 | 6.30 / 11.39 |
| 10,000 | AOT | baseline repeat | 100 | 14.44 / 20.08 | 62.56 / 83.57 | 63.97 / 84.96 | 6.22 / 9.23 |
| 10,000 | AOT | candidate repeat | 100 | 13.71 / 19.67 | 60.61 / 82.14 | 61.90 / 83.70 | 6.14 / 11.80 |
| 10,000 | Jitter | baseline repeat | 100 | 13.64 / 17.44 | 41.00 / 52.93 | 42.22 / 54.11 | 5.78 / 8.47 |
| 10,000 | Jitter | candidate repeat | 100 | 12.93 / 16.03 | 38.97 / 45.20 | 40.17 / 46.49 | 4.94 / 8.23 |
| 100,000 | AOT | baseline | 8 | 14.00 / 19.33 | 58.93 / 70.67 | 60.37 / 71.96 | 5.75 / 7.00 |
| 100,000 | AOT | candidate | 8 | 12.50 / 24.46 | 62.11 / 690.95 | 63.84 / 693.47 | 5.47 / 12.16 |
| 100,000 | Jitter | baseline | 8 | 15.53 / 136.04 | 44.67 / 450.28 | 45.81 / 452.59 | 5.64 / 31.47 |
| 100,000 | Jitter | candidate | 8 | 12.41 / 23.61 | 41.59 / 63.26 | 42.99 / 64.80 | 5.20 / 11.12 |
| 100,000 | AOT | baseline repeat | 40 | 12.68 / 17.08 | 55.10 / 64.42 | 56.40 / 65.82 | 5.27 / 6.86 |
| 100,000 | AOT | candidate repeat | 40 | 11.86 / 53.62 | 54.37 / 199.01 | 55.54 / 200.00 | 5.31 / 8.91 |
| 100,000 | Jitter | baseline repeat | 40 | 12.07 / 16.40 | 37.04 / 71.10 | 38.30 / 72.17 | 5.91 / 7.59 |
| 100,000 | Jitter | candidate repeat | 40 | 12.58 / 15.39 | 37.70 / 45.12 | 38.89 / 46.43 | 4.80 / 7.58 |
| 100 | AOT | baseline warm | 30 | — | 31.37 / 52.99 | 32.45 / 53.61 | 10.20 |
| 100 | AOT | candidate warm | 30 | — | 30.19 / 237.40 | 31.47 / 238.53 | 10.61 |
| 100 | Jitter | baseline warm | 30 | — | 5.62 / 8.58 | 6.65 / 9.67 | 10.82 |
| 100 | Jitter | candidate warm | 30 | — | 5.59 / 8.18 | 6.61 / 9.27 | 9.66 |
| 10,000 | AOT | baseline warm | 30 | — | 36.17 / 59.04 | 37.50 / 60.50 | 297.30 |
| 10,000 | AOT | candidate warm | 30 | — | 35.83 / 51.19 | 37.02 / 52.31 | 154.18 |
| 10,000 | Jitter | baseline warm | 30 | — | 5.91 / 17.67 | 6.90 / 18.83 | 152.22 |
| 10,000 | Jitter | candidate warm | 30 | — | 6.36 / 11.09 | 7.25 / 12.00 | 159.81 |

All 200 fresh 10K candidate edits for each runner decoded 210 of
30,182 uses. Median resolver restoration fell from 5.18 to 4.48 ms
Jitter and 5.43 to 4.60 AOT. Preparation overlaps executable identity,
which still took 11.73 and 12.70 ms respectively. Full initialization
went from 13.46 to 12.99 ms Jitter and 14.51 to 13.84 AOT.

Pooled 10K first result went from 41.19 / 66.61 to 39.81 / 53.84 ms
Jitter and 64.32 / 95.70 to 62.26 / 84.53 AOT. Paired differences
had medians of −1.28 and −0.72 ms, with 128 and 113 faster pairs.
Through exit went from 49.08 / 78.27 to 47.18 / 65.30 and 72.38 /
103.48 to 70.48 / 94.84. Process-tree CPU went from 78.92 / 112.93
to 76.75 / 94.99 and 96.34 / 135.69 to 93.77 / 120.87. Compare
within pairs. This host ran the baseline slower than in the previous
section. Warm Jitter median rose from 5.91 to 6.36 ms, with 18 of
30 pairs faster and p95 down from 17.67 to 11.09 ms.

In six alternating cold pairs first result went from 1522 to 1532 ms
Jitter and 1375 to 1501 AOT. CPU went from 2392 to 2455 and 2185 to
2331 ms respectively. Keep cold throughput open.

Repeat 100K because one candidate AOT sample took 691 ms with 172
and 308 ms in the two checking phases. The 40-pair repeat gave
similar medians on both revisions but AOT p95 went from 64 to
199 ms. During the three slowest candidate AOT edits the separate
CPU 4 probe cost 3.86–5.50 times its median CPU. Baseline Jitter
also saw a 603 ms sample with a 14.39× probe. These correlations
cannot attribute the delays. Keep the AOT tail and the 100-function
AOT slowdown open.

Storage limited the xtask control to `bench --record --only small`.
Serial / parallel checking went from 102.98 / 92.86 to 101.73 /
86.19 ms and erasure from 4.50 / 2.16 to 3.38 / 2.01 ms. The
control does not restore a prepared resolver prefix.

### M27 — share standard declaration identities

A temporary timed release build of ca9c8a158 split up the first
type check and Core admission. Across 15 fresh 10K method edits per
runner, building identities and routing the initial requests took
about 0.22 / 0.25 ms in production / tests. Preparing the revision
table took another 0.22 / 0.19 ms. Checking declarations in Core
took 1.26 / 0.77 ms including 0.64 / 0.40 ms checking primitives.
The latter includes conversion in the client's extended environment.
Keep the checks in place. A rule for reusing them needs to establish
that the extension preserves those judgments.

Freeze all seven identity tables together. Files and items select a
layer by position. A reverse lookup checks client insertions first,
as if the two layers had been inserted into the same map. A snapshot
stores only the standard library's index. Use the original byte
sequence for revision keys. Memoize the digest of each standard
source on first use and require the same immutable revision and
generated suffix to share it. A miss hashes the actual input.

Compare with ca9c8a158 without the temporary probes. Use the
[startup worker protocol](#m25--share-the-startup-workers) with
separate prepared sysroots, separate populated Gravel stores, CPUs
0–3 and two jobs, the packaged LLVM 19 runtime and warm OS caches.
Run the 10K repeat with a host probe on CPU 4. Median / nearest-rank
p95 in ms. Exit follows completion once per process.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.22 / 15.13 | 58.58 / 67.63 | 59.94 / 69.14 | 6.33 / 7.47 |
| 100 | AOT | candidate | 8 | 12.68 / 15.29 | 55.15 / 78.41 | 56.51 / 80.14 | 5.33 / 7.84 |
| 100 | Jitter | baseline | 8 | 12.80 / 47.46 | 37.56 / 459.54 | 38.80 / 461.32 | 5.12 / 10.32 |
| 100 | Jitter | candidate | 8 | 13.13 / 19.57 | 37.89 / 67.47 | 39.19 / 68.94 | 5.01 / 6.47 |
| 10,000 | AOT | baseline | 100 | 13.54 / 20.96 | 59.33 / 80.62 | 60.59 / 81.77 | 6.09 / 12.16 |
| 10,000 | AOT | candidate | 100 | 12.89 / 21.99 | 58.48 / 87.90 | 60.34 / 90.16 | 5.36 / 9.19 |
| 10,000 | Jitter | baseline | 100 | 12.86 / 19.63 | 40.07 / 63.40 | 41.61 / 65.38 | 5.77 / 11.74 |
| 10,000 | Jitter | candidate | 100 | 13.29 / 20.68 | 40.70 / 63.47 | 42.10 / 65.73 | 5.93 / 11.72 |
| 10,000 | AOT | baseline repeat | 100 | 14.45 / 22.28 | 62.49 / 88.47 | 64.19 / 96.05 | 6.43 / 14.97 |
| 10,000 | AOT | candidate repeat | 100 | 13.82 / 21.68 | 62.59 / 95.11 | 64.27 / 96.39 | 5.96 / 9.79 |
| 10,000 | Jitter | baseline repeat | 100 | 13.44 / 20.74 | 40.42 / 59.12 | 41.73 / 60.33 | 6.07 / 10.42 |
| 10,000 | Jitter | candidate repeat | 100 | 13.89 / 23.09 | 40.07 / 55.03 | 41.24 / 56.63 | 5.17 / 10.05 |
| 100,000 | AOT | baseline | 8 | 12.09 / 18.49 | 58.30 / 77.63 | 59.65 / 79.19 | 5.56 / 7.82 |
| 100,000 | AOT | candidate | 8 | 14.34 / 30.65 | 62.20 / 406.95 | 63.52 / 418.23 | 5.17 / 74.52 |
| 100,000 | Jitter | baseline | 8 | 12.73 / 29.52 | 42.21 / 666.60 | 43.44 / 668.12 | 6.44 / 33.42 |
| 100,000 | Jitter | candidate | 8 | 10.87 / 17.11 | 38.46 / 48.71 | 39.66 / 49.93 | 6.20 / 17.73 |
| 100 | AOT | baseline warm | 30 | — | 37.32 / 63.16 | 38.77 / 64.41 | 14.23 |
| 100 | AOT | candidate warm | 30 | — | 38.27 / 74.80 | 39.98 / 76.07 | 15.55 |
| 100 | Jitter | baseline warm | 30 | — | 7.59 / 21.32 | 8.42 / 23.10 | 11.06 |
| 100 | Jitter | candidate warm | 30 | — | 7.16 / 21.12 | 8.34 / 22.34 | 12.48 |
| 10,000 | AOT | baseline warm | 30 | — | 44.51 / 67.87 | 46.04 / 69.00 | 195.06 |
| 10,000 | AOT | candidate warm | 30 | — | 43.07 / 58.26 | 44.75 / 59.73 | 186.40 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.63 / 11.62 | 8.52 / 12.65 | 170.43 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.66 / 13.36 | 8.68 / 14.04 | 172.24 |

All 200 candidate 10K edits per runner shared 125 library item
slots with three local production slots and six local test slots.
The same counts held at 100K and with 128 sibling modules. The
free function control used two and five local slots. Combined
median type checking fell from 4.78 to 4.13 ms Jitter and 4.61
to 3.99 AOT. The lanes partially overlap. Keep this change for
bounded client work and lower typing cost. It did not establish
a fresh Jitter latency win.

Pooled first result went from 40.23 / 63.40 to 40.33 / 63.47 ms
Jitter and 60.64 / 86.30 to 60.18 / 95.11 AOT. Paired median
differences were +0.14 and −0.41 ms with 97 and 106 faster pairs
respectively. Through exit went from 47.09 / 76.43 to 48.05 /
77.21 and 68.78 / 122.59 to 67.41 / 102.96. Process-tree CPU
went from 77.21 / 114.06 to 76.25 / 110.63 and 91.08 / 145.95
to 88.79 / 149.81. Warm Jitter median stayed below 10 ms but
p95 increased from 11.62 to 13.36 ms.

Keep the AOT tail open. The first series' three slowest candidate
edits spent 219 ms loading production, 201 ms launching and
initializing, and 177 ms linking respectively. The four slowest
in the repeat had their longest delays in loading or checking.
The independent probe cost 3.00–17.61 times its median CPU during
those edits. The 407 ms 100K AOT edit spent 193 ms linking.
Eight pairs at each scaling endpoint only give a smoke test.
Six alternating cold pairs gave first result medians of 1755 to
1645 ms Jitter and 1580 to 1678 AOT. CPU fell from 2735 to 2569
and 2649 to 2602 ms respectively.

Storage limited the xtask control to `bench --record --only small`.
From the prior control, serial / parallel checking went from
101.73 / 86.19 to 106.14 / 101.47 ms and erasure from 3.38 / 2.01
to 3.48 / 2.63. These timings start from Core and do not exercise
the new source identity path.

Adapting the existing mark test to the two layers changed the
compiler stamp after the benchmark build. In 30 more 10K pairs
with the final stamp, combined type checking went from 5.00 to
3.81 ms Jitter and 4.73 to 3.90 AOT. First result went from 39.37 /
49.71 to 37.87 / 54.78 and 62.30 / 286.86 to 59.93 / 78.48
respectively. Jitter split evenly across pairs.

### M29 — run Jitter shard queues on the host runtime

The isolated Proverb runner already owns a two-worker Tokio runtime.
Use it for the shard queues and preserve the blocking pool limit,
coalescing, priority changes, timeouts and drain on shutdown. Standalone
embedders can keep dedicated threads. A release probe against 0ec18ff9d
over 80 paired fresh 10K two-module method edits with two jobs on CPUs
0–3 and the packaged ORC library reduced service setup from 0.19 to
0.04 ms median, faster in every pair. Median / p95 child time went
from 6.73 / 12.96 to 6.58 / 12.25 ms. First result went from 42.19 /
62.40 to 40.98 / 53.27, evenly split across pairs. Through exit went
from 49.93 / 69.79 to 48.21 / 61.88 and CPU from 79.72 / 102.91
to 76.94 / 96.05. Investigate serial native reads during execution.

### M29 — overlap native reads with image setup

An 80-pair Jitter probe on the host runtime reduced median child
execution from 5.59 to 4.43 ms, faster in 69 pairs. First result
went from 35.50 / 49.29 to 33.42 / 45.28 ms and median CPU from
67.54 to 68.27. Retain one bounded Gravel batch, with ordinary
demand fallback. Only a new image without a base starts the batch.
The hint is disposable. Current instance keys, object validation,
import checks and the frontend acceptance gate remain mandatory.

Release against 0ec18ff9d including the host scheduler change, two
jobs on CPUs 0–3, prepared sysroot, packaged ORC and populated
Gravel, two-module method range edits. Median / p95 milliseconds.
Repeat includes the independent CPU 4 probe. Exit is additional
time after completion, once per warm process.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.05 / 14.58 | 57.00 / 58.18 | 58.47 / 59.62 | 4.83 / 8.33 |
| 100 | AOT | candidate | 8 | 12.27 / 15.90 | 54.04 / 64.69 | 55.48 / 65.98 | 5.20 / 7.57 |
| 100 | Jitter | baseline | 8 | 12.04 / 95.76 | 35.66 / 424.44 | 36.37 / 425.06 | 5.68 / 12.94 |
| 100 | Jitter | candidate | 8 | 12.36 / 16.53 | 36.48 / 75.33 | 37.74 / 79.54 | 6.26 / 18.18 |
| 10,000 | AOT | baseline | 100 | 13.97 / 33.24 | 63.34 / 137.87 | 64.77 / 157.08 | 6.02 / 17.01 |
| 10,000 | AOT | candidate | 100 | 12.98 / 17.77 | 60.94 / 80.33 | 62.41 / 84.73 | 5.71 / 9.37 |
| 10,000 | Jitter | baseline | 100 | 12.85 / 18.00 | 39.89 / 70.47 | 41.07 / 71.83 | 5.81 / 8.35 |
| 10,000 | Jitter | candidate | 100 | 13.20 / 18.83 | 38.81 / 49.47 | 40.10 / 50.78 | 5.83 / 12.65 |
| 10,000 | AOT | baseline repeat | 100 | 13.20 / 18.90 | 57.91 / 85.83 | 59.46 / 88.23 | 5.51 / 10.40 |
| 10,000 | AOT | candidate repeat | 100 | 12.57 / 19.84 | 57.43 / 79.03 | 58.97 / 80.23 | 5.43 / 9.15 |
| 10,000 | Jitter | baseline repeat | 100 | 12.81 / 17.02 | 38.59 / 47.38 | 39.87 / 49.98 | 4.77 / 8.50 |
| 10,000 | Jitter | candidate repeat | 100 | 13.33 / 19.88 | 37.64 / 58.47 | 38.95 / 59.77 | 5.20 / 8.31 |
| 100,000 | AOT | baseline | 8 | 14.53 / 103.61 | 64.68 / 299.83 | 65.52 / 300.70 | 5.98 / 9.49 |
| 100,000 | AOT | candidate | 8 | 15.00 / 24.33 | 70.60 / 86.01 | 72.09 / 92.45 | 6.28 / 29.37 |
| 100,000 | Jitter | baseline | 8 | 14.13 / 20.55 | 45.04 / 62.24 | 46.28 / 63.58 | 5.48 / 5.87 |
| 100,000 | Jitter | candidate | 8 | 12.92 / 14.64 | 37.58 / 45.72 | 38.92 / 47.09 | 5.13 / 7.68 |
| 100 | AOT | baseline warm | 30 | — | 35.95 / 151.23 | 37.01 / 153.65 | 10.46 |
| 100 | AOT | candidate warm | 30 | — | 36.82 / 278.73 | 37.55 / 306.60 | 12.42 |
| 100 | Jitter | baseline warm | 30 | — | 6.44 / 11.65 | 7.50 / 12.83 | 12.62 |
| 100 | Jitter | candidate warm | 30 | — | 6.98 / 12.19 | 8.20 / 13.39 | 12.25 |
| 10,000 | AOT | baseline warm | 30 | — | 38.85 / 53.97 | 40.35 / 56.60 | 211.79 |
| 10,000 | AOT | candidate warm | 30 | — | 39.59 / 65.11 | 40.85 / 66.34 | 189.72 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.48 / 15.67 | 8.61 / 17.29 | 171.39 |
| 10,000 | Jitter | candidate warm | 30 | — | 8.29 / 19.30 | 9.34 / 20.31 | 188.07 |

All 200 candidate 10K fresh edits used nine of eleven requested
objects. Total reads peaked at 46. Median / p95 child execution
went from 6.38 / 10.91 to 5.07 / 8.36 ms, faster in 169 pairs.
First result went from 39.39 / 54.21 to 38.13 / 52.94, faster in
104 pairs with median paired change −0.46 ms. The repeat alone
was evenly split with a higher p95. Through exit went from 46.40 /
64.08 to 45.62 / 61.42 and CPU from 74.20 / 90.93 to 73.35 /
98.10. Candidate initialization took 13.26 ms median and loading
and checking both targets took 13.45 ms. Warm Jitter and AOT
regressed at both sizes. Keep startup, tails and warm costs open.

Pooled fresh 10K AOT first result went from 61.27 / 130.44 to
59.22 / 80.33, through exit from 68.93 / 217.93 to 66.49 / 89.94
and CPU from 90.48 / 229.77 to 88.08 / 121.35. AOT does not use
this path. Its 100K median rose by 5.92 ms across just eight pairs.

Six alternating cold 10K pairs gave median first result of 1756
to 1774 ms Jitter and 1801 to 1794 AOT, CPU 2777 to 2725 and
2823 to 2911 respectively. Storage limited xtask to small. Serial /
parallel checking moved from 106.14 / 101.47 to 126.07 / 113.97 ms
and erasure from 3.48 / 2.63 to 3.44 / 2.23. Neither runs Jitter.

A separate warm Jitter repeat with reversed binary order over 100
10K pairs went from 7.78 / 10.59 to 7.44 / 14.01 ms, faster in 48
pairs. The higher median did not repeat. The higher p95 did.

### M28 — share library implementation and primitive checks

Separate what the client can affect. Termination by form reads one
implementation, so check the exact library prefix once per admitted
library and check each client suffix. Keep the finite-type graph global.
For proved operations, keep the signature and body-presence checks.
The library operand conversions use only concrete integer snapshots,
the fixed signature prefix in the same store lineage and the admitted
logic. Reuse requires identical target width, no extra logical definitions
or reserved names, and equal inductives including constructor types.
Compare owned kernel syntax across stores. Retain one shared immutable
environment per library. Every client primitive still needs its own proof.

The two projections on a pinned edit both added two inductives and
no definitions. A 60-pair probe at 10K reduced median check time
across both targets from 4.67 to 3.99 ms and the test target from
2.18 to 1.54 ms, faster in 54 pairs for that target. Jitter first
result went from 35.84 / 51.92 to 35.60 / 47.50 ms. The final build
shares the inductive suffix and reports conversions separately.

Other probes explain the remaining startup cost. In 80 randomized
rounds on CPUs 0–3, a temporary release driver example measured
`prepare_session` with an empty callback, the executable hash alone
on four scoped workers, and both together. Median internal wall /
whole process CPU was 7.22 / 18.71, 6.08 / 18.82 and 12.37 / 35.55 ms.
A separate pool of two to four hash workers cost 14.00–14.80 ms
against 12.92 shared. A prototype retaining packed syntax after validation
moved full resolver prefix decoding from 2.24 to 2.10 ms across four
alternating runs, each the median of 51 decodes pinned to CPU 1.
Discard both experiments.

Compare the final build against 4acf2f771. Use the [startup worker
protocol](#m25--share-the-startup-workers), two jobs, alternating
release builds, separate matching prepared sysroots, packaged LLVM
19 ORC, populated Gravel projects and warm OS caches. The second
10K run adds the independent CPU 4 probe. Median / nearest-rank p95
milliseconds. Exit is additional time, measured once per warm process.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 14.64 / 18.21 | 60.51 / 486.58 | 61.80 / 495.03 | 5.92 / 19.55 |
| 100 | AOT | candidate | 8 | 12.53 / 15.73 | 57.16 / 63.02 | 58.85 / 64.29 | 5.61 / 6.65 |
| 100 | Jitter | baseline | 8 | 10.88 / 13.82 | 35.91 / 39.32 | 37.27 / 40.65 | 4.22 / 7.22 |
| 100 | Jitter | candidate | 8 | 12.50 / 16.24 | 37.12 / 43.16 | 38.39 / 44.57 | 5.17 / 7.78 |
| 10,000 | AOT | baseline | 100 | 13.69 / 18.26 | 61.16 / 77.49 | 62.60 / 79.00 | 5.84 / 8.36 |
| 10,000 | AOT | candidate | 100 | 12.95 / 21.37 | 59.27 / 90.45 | 60.70 / 92.02 | 5.57 / 9.65 |
| 10,000 | Jitter | baseline | 100 | 12.39 / 16.48 | 36.53 / 44.94 | 37.75 / 46.42 | 5.11 / 8.31 |
| 10,000 | Jitter | candidate | 100 | 12.81 / 21.05 | 38.01 / 51.21 | 39.34 / 52.52 | 5.37 / 8.86 |
| 10,000 | AOT | baseline repeat | 100 | 12.78 / 17.53 | 56.32 / 81.97 | 57.84 / 83.42 | 5.27 / 8.44 |
| 10,000 | AOT | candidate repeat | 100 | 12.88 / 16.97 | 56.08 / 75.10 | 57.46 / 76.66 | 5.36 / 8.44 |
| 10,000 | Jitter | baseline repeat | 100 | 12.35 / 16.68 | 36.21 / 43.32 | 37.56 / 44.76 | 4.57 / 7.77 |
| 10,000 | Jitter | candidate repeat | 100 | 12.43 / 17.46 | 35.61 / 47.06 | 37.01 / 48.40 | 4.62 / 7.89 |
| 100,000 | AOT | baseline | 8 | 13.65 / 18.27 | 63.98 / 531.05 | 65.34 / 547.30 | 5.48 / 73.67 |
| 100,000 | AOT | candidate | 8 | 13.56 / 17.46 | 64.14 / 73.11 | 65.65 / 82.27 | 6.82 / 11.49 |
| 100,000 | Jitter | baseline | 8 | 12.30 / 15.69 | 37.09 / 52.63 | 38.18 / 54.39 | 4.12 / 7.39 |
| 100,000 | Jitter | candidate | 8 | 12.98 / 19.33 | 37.79 / 57.77 | 39.32 / 59.59 | 4.73 / 5.81 |
| 100 | AOT | baseline warm | 30 | — | 31.67 / 53.14 | 32.98 / 54.26 | 9.55 |
| 100 | AOT | candidate warm | 30 | — | 31.04 / 54.15 | 32.39 / 55.66 | 11.23 |
| 100 | Jitter | baseline warm | 30 | — | 5.75 / 104.35 | 6.87 / 106.52 | 11.27 |
| 100 | Jitter | candidate warm | 30 | — | 5.75 / 32.28 | 6.72 / 32.34 | 15.60 |
| 10,000 | AOT | baseline warm | 30 | — | 36.84 / 46.92 | 38.07 / 48.67 | 657.04 |
| 10,000 | AOT | candidate warm | 30 | — | 39.19 / 55.46 | 40.56 / 96.94 | 154.20 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.37 / 8.10 | 7.46 / 9.67 | 157.81 |
| 10,000 | Jitter | candidate warm | 30 | — | 6.85 / 10.41 | 7.93 / 11.60 | 153.06 |

Each of 400 candidate 10K fresh edits across both runners checked
12 primitive bounds on production and reused all 12 in tests. This
also held with 100 and 100K functions and with 128 sibling modules.
Over 200 pairs per runner, combined median Core checking went from
4.63 to 4.13 ms Jitter and 4.86 to 4.17 ms AOT. The test target
improved in 182 Jitter and 176 AOT pairs.

Jitter first result moved from 36.33 / 44.70 to 36.20 / 50.35 ms,
faster in 96 pairs with paired median +0.38 ms. CPU went from
71.13 / 84.49 to 70.56 / 97.69 and time through exit from 43.08 /
52.22 to 43.00 / 59.55. Both runs had higher p95. Initialization
took 12.55 ms and both projections together took 12.59 ms median.
This removes duplicate work without a reliable end-to-end gain.

AOT first result went from 59.08 / 80.02 to 57.54 / 85.29, faster
in 112 pairs. CPU went from 87.11 / 115.82 to 86.00 / 122.61 and
through exit from 65.86 / 89.31 to 64.41 / 97.91. P95 improved in
the repeat. All three edits above 200 ms in that AOT repeat coincided
with independent probes at over three times median CPU cost.

Both warm medians rose at 10K. In 80 more pairs reversing binary
order, Jitter went from 6.83 / 10.78 to 6.52 / 10.14 and AOT from
38.94 / 57.98 to 39.08 / 56.64. Six alternating cold pairs gave
median first result of 1579 to 1580 ms Jitter and 1605 to 1864 AOT.
Median CPU rose from 2515 to 2613 and 2641 to 2889 respectively.
Keep the cold AOT regression and both fresh tails open.

Available disk space limited the recorded xtask control to small.
Serial / parallel checking went from 125.98 / 112.90 to 109.12 /
100.43 ms. Erasure went from 3.85 / 2.81 to 3.36 / 2.34. This
control does not exercise reuse across targets.

### M24 — Check cold AOT and scheduling alternatives

Repeated the preceding M28 cold 10K AOT comparison with the same two
binaries and matching images, alternating which ran first. The six
original pairs had median first result 1,605 → 1,864 ms. In 16 more
pairs this was 1,634 → 1,640 ms (eight wins), CPU 2,559 → 2,553 ms
and production loading 514 → 499 ms. The original production loading
spike did not repeat. Across all 22 pairs first result was still
1,634 → 1,736 ms, median paired difference +36 ms, and CPU 2,559 →
2,712 ms. Keep cold AOT open.

Against d422712be, tried three schedules with 50 alternating pairs
each on the prepared, populated, two-module 10K method edit above.
All times below are median ms to first result. None shipped.

| Schedule | Jitter | Jitter CPU | AOT |
| --- | --- | --- | --- |
| Read first request and prepare Gravel during initialization | 36.32 → 39.59 | 71.57 → 72.73 | 58.36 → 62.21 |
| Also give executable identity the full pool first | 32.60 → 37.47 | 64.60 → 70.87 | 52.69 → 55.09 |
| Full pool first, ordinary request reader | 33.76 → 37.39 | 65.53 → 69.63 | 55.61 → 57.43 |

In the last trial nominal initialization fell from 11.93 to 6.68 ms,
but the first request waited for library restoration. Initialization,
request and production loading together went from 18.41 to 21.23 ms.
In a separate 40-edit Jitter trace, lazy object delivery took 2.62 ms
including 0.47 ms code generation, ORC linking 1.39 ms, and concurrent
promotion 2.10 ms. Promotion overlaps execution.

### M28 — Keep small restored passes on the current lane

Compared 5756a6ad1 (same driver as d422712be) with a per-pass worker
budget on restored session projections of up to eight top-level items.
The ordinary two-module edit restores six and seven. Production checks
and the test frontend still overlap. The test checker applies the
decision to its own budget after joining. Larger closures, complete
loads and verification runs keep the configured budgets. Item count
is a scheduling heuristic. One item can still contain a large proof
or trigger many generic instances.

A 50-pair probe running all passes serially within each lane reduced
Jitter test checking from 3.18 to 2.40 ms but AOT p95 rose from 76 to
136 ms. The narrowed policy cut Linux clone calls from 31/32 to 22/20
in two separate traced edits (threads and processes combined). A
50-pair pilot still saw AOT p95 rise from 91 to 445 ms, including
112 ms for objects and 196 ms linking in the 445 ms sample.

Release, prepared image, packaged LLVM, two jobs, CPUs 0–3, populated
Gravel, same paired session.py method edit as above. Repeat includes
the host probe on CPU 4. Median / p95 ms. Completion includes the
summary. Exit is additional time and occurs once per warm series.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.40 / 18.83 | 61.18 / 76.92 | 62.53 / 78.38 | 5.71 / 11.60 |
| 100 | AOT | candidate | 8 | 14.10 / 17.17 | 59.64 / 472.40 | 61.08 / 478.08 | 6.85 / 18.50 |
| 100 | Jitter | baseline | 8 | 12.88 / 28.43 | 34.01 / 55.66 | 35.51 / 56.87 | 6.59 / 10.92 |
| 100 | Jitter | candidate | 8 | 11.96 / 19.69 | 36.19 / 40.95 | 37.62 / 42.30 | 5.52 / 8.24 |
| 10,000 | AOT | baseline | 100 | 13.21 / 20.27 | 59.21 / 78.23 | 60.57 / 79.97 | 5.95 / 10.34 |
| 10,000 | AOT | candidate | 100 | 12.99 / 19.30 | 57.86 / 84.95 | 59.48 / 86.41 | 5.78 / 10.30 |
| 10,000 | Jitter | baseline | 100 | 13.36 / 22.69 | 40.23 / 63.27 | 41.70 / 64.73 | 6.27 / 12.10 |
| 10,000 | Jitter | candidate | 100 | 13.69 / 23.31 | 38.55 / 65.82 | 39.91 / 72.00 | 6.26 / 15.35 |
| 10,000 | AOT | baseline repeat | 100 | 13.39 / 18.76 | 59.42 / 90.27 | 60.99 / 92.46 | 5.65 / 11.01 |
| 10,000 | AOT | candidate repeat | 100 | 13.12 / 17.55 | 57.50 / 66.43 | 58.99 / 67.71 | 5.77 / 8.59 |
| 10,000 | Jitter | baseline repeat | 100 | 13.52 / 18.88 | 38.10 / 73.57 | 39.40 / 74.80 | 5.76 / 10.23 |
| 10,000 | Jitter | candidate repeat | 100 | 12.72 / 17.88 | 36.98 / 48.24 | 38.25 / 49.64 | 5.01 / 9.55 |
| 100,000 | AOT | baseline | 8 | 13.75 / 15.56 | 58.27 / 358.05 | 59.70 / 406.17 | 5.46 / 101.63 |
| 100,000 | AOT | candidate | 8 | 12.99 / 15.52 | 55.64 / 59.13 | 56.95 / 60.57 | 5.19 / 6.96 |
| 100,000 | Jitter | baseline | 8 | 12.02 / 16.95 | 39.65 / 45.81 | 40.89 / 47.16 | 5.78 / 7.13 |
| 100,000 | Jitter | candidate | 8 | 13.97 / 16.96 | 37.33 / 44.16 | 38.84 / 45.63 | 6.14 / 8.07 |
| 100 | AOT | baseline warm | 30 | — | 32.59 / 64.27 | 33.79 / 64.55 | 9.76 |
| 100 | AOT | candidate warm | 30 | — | 32.73 / 84.65 | 34.11 / 85.86 | 10.08 |
| 100 | Jitter | baseline warm | 30 | — | 6.12 / 8.48 | 7.21 / 9.61 | 8.84 |
| 100 | Jitter | candidate warm | 30 | — | 6.05 / 10.67 | 7.11 / 11.76 | 11.27 |
| 10,000 | AOT | baseline warm | 30 | — | 37.42 / 55.12 | 38.77 / 56.43 | 169.91 |
| 10,000 | AOT | candidate warm | 30 | — | 38.34 / 175.33 | 39.63 / 177.52 | 185.80 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.89 / 12.20 | 9.22 / 13.56 | 195.08 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.72 / 22.67 | 8.76 / 24.05 | 210.88 |

Across 200 fresh 10K pairs Jitter first result improved in 114,
39.05 / 64.93 → 37.82 / 63.26 ms, through exit 46.49 / 80.83 →
45.13 / 74.23, CPU 74.17 / 122.79 → 72.81 / 112.17. Test checking
improved in 163 pairs, 3.24 → 2.69 ms. Median initialization was
13.08 ms, both compiler projections together 12.62 and children
5.18. AOT first result improved in 123 pairs, 59.34 / 89.07 →
57.65 / 72.33 ms, through exit 66.67 / 98.17 → 64.97 / 84.76,
CPU 87.54 / 138.49 → 85.18 / 109.71. Test checking improved in
174 pairs, 3.17 → 2.56 ms. The two longest repeat AOT requests
(406 and 343 ms on opposite builds) overlapped independent checksum
work costing 6.06× and 6.49× its median CPU. Retain every sample.
Warm tails rose in both runners. Keep tails and fresh latency open.

Six alternating cold 10K pairs gave Jitter first result 1,741 → 1,537
and CPU 2,732 → 2,533 ms, AOT first result 1,804 → 1,809 and CPU
2,779 → 2,974 ms. The new path is inactive on cold builds. Small
xtask serial / parallel checking measured 117.53 / 92.52 → 106.28 /
92.96 ms and erasure 3.82 / 2.13 → 4.25 / 2.69 ms in the unchanged
standalone stages.

### M25 — Map checked function signatures and discover sharing constraints on demand

An allocation counter in a release probe around prepared-image restoration
counted about 21K allocations decoding 272,345 bytes of Core declarations.
Replaying the individual fields with the numeric term codec attributed
13,243 allocations and 1,057,021 requested bytes to the 1,103 ordinary
signatures. The 462 impls came next at 4,747 allocations. These are
allocation requests, not peak memory.

Keep the signature directory and payloads under the existing Core section
checksum and compiler stamp. Index names, generic membership and term
references before first use. Decode rows needed by admission immediately.
The source and ordinary interchange formats remain eager. A mapped row
edit detaches the image and invalidates the projection. Client page edits
retain the original offset. The 64-bit image grew by 7,712 bytes.

The first pilot still decoded all signatures. Skipping already decoded
rows in the linker incurred their full cost. Starting at the client index
reduced decoding to 632. Delaying the sharing graph until the first
generic call still decoded 632. A projected target now closes its graph
over the demanded callee edges. Existing nodes cannot change when adding
a new root because every outgoing edge of each existing node has already
been visited. New callers can inherit concrete ABI requirements from
those nodes. The graph is private to this immutable projection. Retained
revisions still maintain all reverse edges for invalidation.

Compare 4686ba739 against both changes, release with matching prepared
images, packaged LLVM 19, populated Gravel, explicit two-module method
edit on CPUs 0–3 and two jobs. Same commands as the preceding comparison.
The 10K repeat adds the CPU 4 host probe. Median / nearest-rank p95 ms.
Completion includes summary. Exit is additional time and occurs once
per warm series.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 15.77 / 25.61 | 65.43 / 101.72 | 67.06 / 103.08 | 6.98 / 8.65 |
| 100 | AOT | candidate | 8 | 16.08 / 26.53 | 69.46 / 84.83 | 71.29 / 87.02 | 6.41 / 8.12 |
| 100 | Jitter | baseline | 8 | 14.09 / 94.43 | 40.01 / 381.58 | 41.66 / 388.66 | 6.85 / 106.61 |
| 100 | Jitter | candidate | 8 | 13.81 / 19.17 | 39.76 / 210.46 | 41.17 / 227.96 | 5.19 / 105.81 |
| 10,000 | AOT | baseline | 100 | 13.44 / 19.00 | 62.42 / 97.35 | 63.88 / 101.68 | 6.23 / 14.26 |
| 10,000 | AOT | candidate | 100 | 13.88 / 23.27 | 59.91 / 139.12 | 61.31 / 141.32 | 6.12 / 26.81 |
| 10,000 | Jitter | baseline | 100 | 12.55 / 17.30 | 37.24 / 69.14 | 38.79 / 72.03 | 5.94 / 8.23 |
| 10,000 | Jitter | candidate | 100 | 12.95 / 21.72 | 37.12 / 80.63 | 38.41 / 82.07 | 5.77 / 12.48 |
| 10,000 | AOT | baseline repeat | 100 | 15.69 / 32.58 | 67.20 / 127.12 | 69.10 / 128.69 | 6.89 / 18.87 |
| 10,000 | AOT | candidate repeat | 100 | 14.65 / 24.25 | 65.34 / 117.68 | 66.94 / 119.21 | 6.22 / 13.52 |
| 10,000 | Jitter | baseline repeat | 100 | 14.85 / 22.68 | 42.58 / 63.51 | 44.43 / 65.02 | 7.22 / 13.23 |
| 10,000 | Jitter | candidate repeat | 100 | 13.92 / 20.28 | 41.18 / 67.66 | 42.60 / 69.01 | 6.40 / 14.84 |
| 100,000 | AOT | baseline | 8 | 13.09 / 18.53 | 62.64 / 84.45 | 63.92 / 86.23 | 5.14 / 12.50 |
| 100,000 | AOT | candidate | 8 | 12.27 / 14.80 | 55.80 / 71.47 | 57.20 / 72.75 | 4.68 / 6.26 |
| 100,000 | Jitter | baseline | 8 | 11.85 / 15.05 | 34.71 / 38.89 | 36.11 / 40.11 | 4.37 / 6.76 |
| 100,000 | Jitter | candidate | 8 | 11.27 / 13.79 | 34.07 / 55.86 | 35.61 / 57.17 | 5.14 / 9.18 |
| 100 | AOT | baseline warm | 30 | — | 32.05 / 129.33 | 33.54 / 145.10 | 13.32 |
| 100 | AOT | candidate warm | 30 | — | 32.27 / 38.63 | 33.79 / 39.61 | 11.12 |
| 100 | Jitter | baseline warm | 30 | — | 5.70 / 10.57 | 6.81 / 11.66 | 10.15 |
| 100 | Jitter | candidate warm | 30 | — | 5.46 / 6.56 | 6.68 / 10.81 | 9.68 |
| 10,000 | AOT | baseline warm | 30 | — | 37.02 / 43.80 | 38.25 / 45.08 | 162.09 |
| 10,000 | AOT | candidate warm | 30 | — | 37.11 / 52.41 | 38.40 / 53.58 | 173.19 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.11 / 7.16 | 7.19 / 8.29 | 168.44 |
| 10,000 | Jitter | candidate warm | 30 | — | 6.75 / 9.92 | 7.80 / 10.99 | 162.62 |

All projected method edits at all three sizes opened 346 signatures,
342 eagerly and four on demand. The clean build can open all 1,103.
Across 200 fresh 10K pairs per runner, Core header decoding including
the signature index fell from 2.74 → 1.84 ms Jitter and 2.88 → 1.87
AOT. Combined erasure fell from 1.53 → 0.86 and 1.60 → 0.91 ms.
Jitter initialization stayed at 13.60 → 13.54 ms while executable
identity ran concurrently for 12.26 → 12.15 ms.

First result improved in 116 pairs per runner. Jitter first result
40.22 / 65.49 → 38.64 / 72.68, through exit 47.77 / 82.85 → 46.66 /
93.38, process-tree CPU 76.65 / 117.35 → 73.78 / 120.30 ms. AOT first
result 64.32 / 127.12 → 62.01 / 126.33, through exit 73.19 / 155.45 →
70.00 / 142.68, CPU 95.54 / 243.91 → 91.61 / 170.11 ms. The two longest
AOT edits in the repeat coincided with independent work taking 5.68×
and 4.91× median CPU. Retain all samples. Warm Jitter rose from 6.11
to 6.75 ms and its p95 from 7.16 to 9.92. Keep both tails open.

Six alternating cold 10K pairs gave median Jitter first result 1,626 →
1,620 ms and CPU 2,667 → 2,574 ms. AOT first result 1,625 → 1,611 ms
and CPU 2,554 → 2,552 ms. This small repeat cannot rule out the prior
cold AOT regression.

The recorded small standalone xtask benchmark measured serial / parallel
checking 109.00 / 103.25 → 106.13 / 93.77 ms and erasure 5.11 / 2.44 →
3.85 / 1.84 ms. These standalone stages do not measure restoration.

### M24 — Isolate compiler identity cost

On 27851c1fe use a release probe on CPUs 0–3 with the same prepared
sysroot. Shuffle six modes for 80 rounds, one process per sample.
Time `prepare_session` with an empty callback, the driver's BLAKE3
`update_mmap_rayon` on a pinned hard link alone on four scoped workers,
and both together. Median internal wall times were 7.61, 6.90 and
12.96 ms. Whole process user / system CPU was 12.65 / 7.31,
14.05 / 5.41 and 25.72 / 10.97 ms. Replacing the hash input with
sparse files of 4, 16 and 28 MiB gave 8.00, 9.33 and 10.79 ms
combined. Those inputs estimate sensitivity only.

Setting opt-level to s for proverb-driver alone shrank the release
binary from 40,712,088 to 38,304,104 bytes. In 50 alternating 10K
pairs Jitter first result went from 36.66 / 63.71 to 38.17 / 86.28
ms median / p95. AOT moved from 59.26 / 81.01 to 58.85 / 73.86.
Discard that setting. Keep exact hashing of the running image.

### M28 — Share checked function positions with erasure

The previous release built ordinary signature and body positions in
Core and again in erasure, twice per projected edit across the two
targets. Erasure could also build another table after moving a body.
Pass the successful check's immutable positions through Checked13
to the erasure plan. A sparse check already verifies names and slots
before retaining the directory. A full check supplies its new directory
even if the specialization graph survived the edit. Remove erasure's
old index, its repair path and the direct hashbrown dependency.

Compare 27851c1fe and 8575a1423 using the
[startup worker protocol](#m25--share-the-startup-workers), release,
two jobs on CPUs 0–3, separate prepared sysroots and Gravel stores,
two-module explicit method edits and the packaged LLVM 19 runtime.
Alternate within pairs. Probe CPU 4 on the fresh 10K repeat.
Median / nearest-rank p95 in ms. Exit is the additional wait after
completion, once per session for warm runs.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.48 / 29.54 | 54.06 / 112.82 | 55.52 / 114.21 | 5.31 / 8.89 |
| 100 | AOT | candidate | 8 | 11.45 / 21.98 | 61.81 / 388.60 | 63.14 / 405.40 | 4.89 / 104.87 |
| 100 | Jitter | baseline | 8 | 11.58 / 16.59 | 32.44 / 37.17 | 34.81 / 38.39 | 3.81 / 6.42 |
| 100 | Jitter | candidate | 8 | 11.59 / 15.21 | 33.97 / 39.62 | 36.05 / 40.90 | 3.95 / 5.74 |
| 10,000 | AOT | baseline | 100 | 12.09 / 22.24 | 53.54 / 86.75 | 55.04 / 88.02 | 5.39 / 8.85 |
| 10,000 | AOT | candidate | 100 | 12.20 / 17.14 | 53.26 / 67.47 | 54.64 / 68.69 | 5.21 / 9.81 |
| 10,000 | Jitter | baseline | 100 | 12.38 / 17.83 | 35.08 / 68.98 | 36.34 / 70.60 | 4.68 / 15.27 |
| 10,000 | Jitter | candidate | 100 | 12.11 / 21.47 | 33.94 / 62.23 | 35.31 / 63.71 | 4.72 / 8.25 |
| 10,000 | AOT | baseline repeat | 100 | 11.89 / 16.53 | 53.93 / 78.30 | 55.22 / 82.94 | 5.29 / 11.76 |
| 10,000 | AOT | candidate repeat | 100 | 11.92 / 17.91 | 53.07 / 76.35 | 54.72 / 77.88 | 5.18 / 10.10 |
| 10,000 | Jitter | baseline repeat | 100 | 13.36 / 21.07 | 38.41 / 62.10 | 40.29 / 63.56 | 6.22 / 11.23 |
| 10,000 | Jitter | candidate repeat | 100 | 12.82 / 19.60 | 37.15 / 58.63 | 38.59 / 59.91 | 6.00 / 13.41 |
| 100,000 | AOT | baseline | 8 | 9.80 / 12.72 | 49.63 / 59.57 | 51.52 / 61.00 | 5.11 / 17.03 |
| 100,000 | AOT | candidate | 8 | 11.63 / 14.17 | 51.28 / 61.86 | 52.70 / 63.15 | 5.03 / 5.91 |
| 100,000 | Jitter | baseline | 8 | 10.69 / 16.73 | 34.87 / 46.34 | 36.25 / 47.51 | 4.11 / 8.45 |
| 100,000 | Jitter | candidate | 8 | 11.53 / 14.86 | 32.83 / 47.32 | 34.12 / 48.50 | 4.50 / 7.20 |
| 100 | AOT | baseline warm | 30 | — | 35.65 / 47.70 | 37.00 / 48.90 | 14.36 |
| 100 | AOT | candidate warm | 30 | — | 37.25 / 48.74 | 38.47 / 50.19 | 22.83 |
| 100 | Jitter | baseline warm | 30 | — | 6.03 / 10.16 | 7.27 / 11.42 | 13.10 |
| 100 | Jitter | candidate warm | 30 | — | 6.28 / 13.07 | 7.51 / 14.64 | 9.09 |
| 10,000 | AOT | baseline warm | 30 | — | 40.00 / 55.32 | 41.33 / 56.06 | 191.78 |
| 10,000 | AOT | candidate warm | 30 | — | 38.31 / 45.82 | 39.70 / 47.20 | 203.88 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.94 / 11.52 | 8.35 / 12.88 | 198.50 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.52 / 14.06 | 8.70 / 15.27 | 237.21 |

Across the 200 fresh 10K pairs, combined Jitter erasure fell from
0.76 / 2.35 to 0.54 / 1.02 ms, faster in 177 pairs. AOT erasure fell
from 0.72 / 1.37 to 0.52 / 1.09, faster in 182 pairs. First result
improved in 106 and 109 pairs respectively. The stage improvement
is clearer than the total.

Jitter first result 36.28 / 68.98 → 35.59 / 58.69 ms, through exit
44.20 / 84.93 → 42.75 / 70.03 and process tree CPU 71.74 / 111.76 →
69.73 / 101.75. Initialization took 12.42 / 21.19 and the two compiler
passes together took 11.14 / 19.07. AOT first result 53.81 / 86.75 →
53.10 / 75.37, through exit 61.04 / 95.65 → 59.91 / 84.76 and CPU
79.19 / 125.35 → 77.69 / 113.26. Warm Jitter rose from 6.94 / 11.52
to 7.52 / 14.06 with a paired median change of +0.07 ms. The 100
function AOT sample included a 389 ms first result. Keep tails open.

Cold 10K first result in six pairs rose from 1,501 to 1,804 ms Jitter
and 1,546 to 1,616 ms AOT. Eight more pairs with the CPU 4 control
gave 1,687 → 1,706 Jitter and 1,781 → 1,747 AOT. Across all 14 pairs
Jitter median first result rose from 1,568 to 1,783 ms and CPU from
2,502 to 2,716 ms. Median paired changes were +170 and +8 ms. AOT
first result went from 1,644 to 1,708 ms and CPU from 2,696 to 2,601 ms
with paired medians −58 and +43 ms. Cold Jitter needs further study.
Its median paired erasure change was +3.52 ms. The two load intervals
alone showed paired changes of +27 and +40 ms.

The recorded small xtask standalone serial / parallel checks took
119.71 / 116.64 → 128.12 / 128.22 ms, erasure 4.24 / 2.80 → 4.28 /
2.33. Repeat the same two optimized xtask binaries with
`bench-run --only small` for six alternating pairs on CPUs 0–3.
Median checking 120.33 / 108.45 → 114.71 / 95.34 and erasure
3.78 / 2.68 → 3.81 / 2.60 ms. These measure standalone stages.

### M29 — Send promoted objects with the link request

Previously the host sent a symbol and waited for the template to ask
for the bytes it already held from the child's successful link. Send
the validated object once on the private stream after passing its
descriptor. The template takes the bytes once for the expected symbol.
The host still checks the returned name. Frame length and metadata
together, with a vectored write for raw object or data payloads. Handle
short writes in either slice. No changes to qualification or ORC linking.

On the two-module 100-function method fixture, ten fresh edits plus
the cold seed under `strace -f -c` made 2,552 → 539 sendto calls,
0 → 330 writev and 3,073 → 2,319 recvfrom calls. This includes the
whole process tree. Do not use traced latency. In a separate 60-pair
10K diagnostic run with PROVERB_JITTER_TIMINGS=1 the median time in
the promotion callback fell from 1.87 to 1.30 ms. The staged read
now precedes that callback, so the difference includes a change in
attribution. The entire child phase moved from 4.82 to 4.77 ms.

Compare against 805cc240d using the
[startup worker protocol](#m25--share-the-startup-workers). Use
release builds with one prepared sysroot, separate Gravel stores,
two jobs on CPUs 0–3, two modules and explicit method edits. Use the
packaged LLVM runtime. Alternate order and run the 10K repeat with a
CPU 4 probe. Median / nearest-rank p95 in ms. Exit is the additional
wait after completion, once per session on warm runs.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 11.94 / 157.12 | 56.08 / 911.16 | 58.11 / 912.84 | 5.53 / 8.35 |
| 100 | AOT | candidate | 8 | 11.99 / 22.75 | 54.41 / 82.07 | 56.17 / 83.56 | 5.51 / 10.27 |
| 100 | Jitter | baseline | 8 | 12.06 / 15.07 | 35.16 / 40.15 | 36.36 / 41.46 | 4.62 / 5.81 |
| 100 | Jitter | candidate | 8 | 12.73 / 19.25 | 37.51 / 39.58 | 38.91 / 40.94 | 6.09 / 8.27 |
| 10,000 | AOT | baseline | 100 | 14.00 / 20.68 | 60.74 / 89.29 | 62.55 / 90.65 | 6.55 / 12.92 |
| 10,000 | AOT | candidate | 100 | 13.87 / 19.25 | 61.63 / 157.04 | 63.22 / 182.22 | 6.50 / 23.48 |
| 10,000 | Jitter | baseline | 100 | 12.29 / 17.84 | 36.09 / 60.33 | 37.42 / 61.83 | 5.58 / 11.67 |
| 10,000 | Jitter | candidate | 100 | 12.82 / 17.91 | 35.39 / 47.75 | 36.96 / 49.41 | 5.10 / 10.03 |
| 10,000 | AOT | baseline repeat | 100 | 13.71 / 17.76 | 58.85 / 85.85 | 60.37 / 87.73 | 5.93 / 9.64 |
| 10,000 | AOT | candidate repeat | 100 | 13.27 / 18.17 | 57.69 / 82.69 | 59.24 / 84.40 | 6.10 / 9.41 |
| 10,000 | Jitter | baseline repeat | 100 | 13.33 / 17.76 | 36.85 / 51.22 | 38.54 / 53.90 | 5.45 / 10.39 |
| 10,000 | Jitter | candidate repeat | 100 | 13.25 / 18.54 | 36.75 / 46.55 | 38.36 / 48.04 | 4.93 / 8.97 |
| 100,000 | AOT | baseline | 8 | 14.35 / 20.29 | 63.02 / 80.57 | 64.50 / 82.00 | 6.62 / 11.42 |
| 100,000 | AOT | candidate | 8 | 14.01 / 20.82 | 64.25 / 71.53 | 65.74 / 74.28 | 6.90 / 10.92 |
| 100,000 | Jitter | baseline | 8 | 14.65 / 18.64 | 42.47 / 66.61 | 44.06 / 68.76 | 6.35 / 7.43 |
| 100,000 | Jitter | candidate | 8 | 15.60 / 19.97 | 42.91 / 59.13 | 44.21 / 62.09 | 6.92 / 11.26 |
| 100 | AOT | baseline warm | 30 | — | 42.09 / 65.30 | 43.56 / 66.70 | 16.74 |
| 100 | AOT | candidate warm | 30 | — | 41.50 / 58.95 | 44.72 / 60.79 | 13.44 |
| 100 | Jitter | baseline warm | 30 | — | 8.40 / 14.94 | 10.14 / 16.64 | 12.29 |
| 100 | Jitter | candidate warm | 30 | — | 7.88 / 11.52 | 9.45 / 12.92 | 17.16 |
| 10,000 | AOT | baseline warm | 30 | — | 42.50 / 66.37 | 43.74 / 67.52 | 200.38 |
| 10,000 | AOT | candidate warm | 30 | — | 41.50 / 55.34 | 43.10 / 56.60 | 236.60 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.60 / 10.13 | 8.75 / 11.37 | 208.19 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.76 / 10.90 | 8.98 / 11.99 | 228.14 |

Across 200 pairs the Jitter child phase took 5.23 / 9.70 → 5.10 /
8.17 ms, paired median −0.12 ms, faster in 110 pairs. First result
36.42 / 58.21 → 36.17 / 47.75, through exit 43.48 / 67.77 → 42.76 /
58.08 and CPU 70.68 / 94.00 → 70.32 / 88.95. Warm Jitter first result
7.60 / 10.13 → 7.76 / 10.90. The reliable gain is fewer socket calls.
Initialization and compiler passes still took 13.10 and 11.35 ms.

AOT first result 59.56 / 89.19 → 59.64 / 127.40, through exit 68.21 /
96.90 → 68.18 / 182.74 and CPU 88.44 / 132.00 → 89.12 / 207.63.
AOT does not use the Jitter transport. The first run's candidate
p95 was 157.04 and the controlled repeat gave 82.69. Keep every sample.

Across 14 alternating cold 10K pairs Jitter first result was 1,832 →
1,953 ms and CPU 2,843 → 2,946 ms. Median paired differences were
−7 and +45 ms. AOT first result 1,999 → 1,886 ms and CPU 3,082 →
2,941 ms, median paired changes +53 and +231 ms. The small xtask
standalone benchmark measured serial / parallel checking 132.43 /
96.50 → 126.41 / 96.83 ms and erasure 4.50 / 2.91 → 3.74 / 2.70 ms.
Neither standalone stage uses the transport.

A third 100-pair run with only AOT and the CPU 4 probe measured
57.03 / 76.17 → 56.43 / 73.75 ms. The two longest candidate samples
(281 and 269 ms) coincided with probe CPU at 13.82 and 5.56 times
its median. The initial AOT p95 increase did not repeat.

Separately repeat the earlier M28 cold Jitter comparison of 27851c1fe
and 805cc240d with their respective prepared sysroots and the same
host control. Over 12 new alternating pairs, first result rose from
1,669 to 1,797 ms, slower in ten pairs. Median paired differences
were +77 ms wall, +134 ms CPU, +87 ms system CPU and +5 ms erasure.
Test type checking alone went from 201 to 236 ms, paired +37 ms.
Keep this regression open. The timings do not establish a cause.

### M25 — Read standard syntax from the mapped image

First, a control for the M28 cold result above. On the same host with
a separate probe on CPU 4, run 24 more pairs with empty project stores
and alternating order. For each pair give a throwaway copy of 805cc240d
a distinct executable digest by appending 1–24 bytes outside the loaded
ELF segments. Use the normal full identity check and matching prepared
library throughout. For twelve pairs compare against unmodified
805cc240d. For the other twelve compare against 27851c1fe. These are
10K two-module method fixtures with the Jitter runner.

- Identical machine code with different cache keys gave median first
  results of 1749.88 and 1723.10 ms, paired median +12.58, slower
  in 7/12. Process tree CPU was 2752.49 and 2777.93 ms, paired +12.72.
- Across revisions the medians were 1848.74 and 1769.44 ms, paired
  −29.13, slower in 3/12. CPU was 2823.23 and 2797.28 ms, paired
  −10.52. Test type checking was 214.35 and 210.83 ms, paired −15.53.
  The earlier slowdown did not repeat across this set of identities.
  This does not establish its cause.

Discarded a scheduling experiment that loaded standard Core separately
during production loading. In 65 fresh 10K pairs Jitter initialization
fell from 14.27 to 11.60 ms but the combined time through production
loading rose from 21.79 to 24.21 ms. Jitter first result median / p95
went from 41.43 / 62.56 to 43.25 / 78.64 ms, paired median +2.71.
AOT median went from 65.30 to 62.87 ms.

An isolated release allocator probe over the prepared 830af66ac prefix
on CPU 1 measured 1.46 ms median for resolver decoding over 60 samples,
1,362 allocations requesting 4,980,108 bytes. Decoding the clean syntax
alone took 1.09 ms and 161 allocations requesting 3,871,668 bytes.
Cloning the type signatures took 0.11 ms and 174,899 bytes.

Keep the validated 13-byte rows in the original mapping. Each file owns
a slice and indexed reads decode one node. Bulk operations can still
request a flat array and edits detach. Every row still passes the same
validation before use. A first run caught 1,557 of 241,253 rows expanded
by a subtree error check. Walk just that subtree on mapped trees.

Compare against 830af66ac with the
[startup worker protocol](#m25--share-the-startup-workers). Two jobs on
CPUs 0–3, release builds, packaged LLVM runtime, matching prepared
sysroots, separate populated Gravel stores and explicit two-module
method edits. Alternate order. The 10K repeat includes a probe on
CPU 4. Median / nearest-rank p95 ms, exit measured from completion,
once per warm session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.56 / 22.05 | 57.82 / 70.01 | 59.31 / 71.47 | 5.57 / 10.43 |
| 100 | AOT | candidate | 8 | 12.89 / 15.94 | 56.76 / 80.42 | 58.21 / 81.92 | 5.41 / 5.93 |
| 100 | Jitter | baseline | 8 | 14.56 / 196.36 | 37.23 / 747.14 | 38.87 / 748.04 | 6.63 / 47.96 |
| 100 | Jitter | candidate | 8 | 12.45 / 16.83 | 40.25 / 43.84 | 41.54 / 45.27 | 4.84 / 6.33 |
| 10,000 | AOT | baseline | 100 | 12.48 / 20.25 | 55.98 / 172.01 | 57.50 / 173.52 | 5.72 / 10.89 |
| 10,000 | AOT | candidate | 100 | 12.23 / 18.20 | 56.10 / 79.69 | 57.60 / 81.23 | 5.50 / 11.02 |
| 10,000 | Jitter | baseline | 100 | 12.79 / 18.52 | 35.76 / 53.26 | 37.37 / 55.03 | 5.45 / 9.76 |
| 10,000 | Jitter | candidate | 100 | 12.28 / 18.21 | 34.98 / 55.48 | 36.80 / 56.85 | 4.90 / 11.49 |
| 10,000 | AOT | baseline repeat | 100 | 13.49 / 21.24 | 61.06 / 79.73 | 62.50 / 81.18 | 5.98 / 11.81 |
| 10,000 | AOT | candidate repeat | 100 | 12.92 / 19.64 | 60.11 / 118.24 | 61.93 / 120.50 | 5.83 / 9.81 |
| 10,000 | Jitter | baseline repeat | 100 | 13.21 / 19.34 | 38.15 / 49.55 | 39.38 / 51.02 | 6.13 / 9.83 |
| 10,000 | Jitter | candidate repeat | 100 | 13.16 / 20.11 | 38.63 / 61.79 | 39.99 / 63.50 | 5.75 / 12.22 |
| 100,000 | AOT | baseline | 8 | 12.61 / 14.41 | 56.94 / 60.90 | 58.45 / 62.29 | 5.38 / 6.20 |
| 100,000 | AOT | candidate | 8 | 11.23 / 13.79 | 54.28 / 59.81 | 55.52 / 61.49 | 5.57 / 6.24 |
| 100,000 | Jitter | baseline | 8 | 15.03 / 28.67 | 48.01 / 58.21 | 49.91 / 59.73 | 7.72 / 15.28 |
| 100,000 | Jitter | candidate | 8 | 13.82 / 22.00 | 47.93 / 61.52 | 50.03 / 63.30 | 6.81 / 8.88 |
| 100 | AOT | baseline warm | 30 | — | 31.44 / 70.90 | 32.77 / 72.17 | 10.55 |
| 100 | AOT | candidate warm | 30 | — | 33.00 / 45.94 | 34.44 / 47.28 | 22.41 |
| 100 | Jitter | baseline warm | 30 | — | 5.99 / 9.59 | 7.16 / 10.84 | 16.25 |
| 100 | Jitter | candidate warm | 30 | — | 6.12 / 9.58 | 7.28 / 10.75 | 8.47 |
| 10,000 | AOT | baseline warm | 30 | — | 36.59 / 49.70 | 37.89 / 50.87 | 155.19 |
| 10,000 | AOT | candidate warm | 30 | — | 37.26 / 47.61 | 38.58 / 48.92 | 170.83 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.73 / 16.73 | 8.78 / 18.17 | 228.54 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.61 / 14.93 | 8.64 / 15.98 | 345.29 |

Across 200 pairs per runner at 10K every candidate edit left all 241,253
rows mapped without bulk expansion. This also held at 100 and 100K.
Jitter resolver restoration fell from 4.38 to 2.17 ms, minor faults
from 6,963 to 6,028 and driver peak from 70,024 to 66,852 KiB. Executable
identity took 11.30 ms concurrently. Initialization moved from 13.01 to
12.61 ms. Compiler work through test checking took 11.63 ms and children
5.33 ms. The 100 to 100K gap remains above the 5 ms goal in this small
sample.

| 10K median / p95 ms | Jitter before | Jitter after | AOT before | AOT after |
|---|---:|---:|---:|---:|
| First result | 36.91 / 51.32 | 36.80 / 58.74 | 58.07 / 100.69 | 58.87 / 90.19 |
| Completion | 38.34 / 52.88 | 38.27 / 60.56 | 59.58 / 102.47 | 60.40 / 95.59 |
| Through exit | 44.08 / 61.79 | 44.31 / 69.75 | 65.90 / 108.31 | 66.25 / 116.72 |
| Process tree CPU | 71.33 / 91.00 | 69.51 / 105.37 | 85.37 / 144.88 | 84.55 / 139.05 |

Median paired first-result differences were −0.08 ms Jitter (101/200
wins) and −0.01 AOT (100/200). Keep the reduction in memory, copying
and resolver work. No clear overall median win.

In 14 more pairs per runner starting with empty project stores,
alternate order and probe on the last eight. Median Jitter first result
went from 1636.74 to 1487.06 ms (paired −99.76), CPU 2611.21 to
2550.53 ms. AOT first result went from 1699.35 to 1719.75 ms (paired
−4.34), CPU 2643.63 to 2766.72 ms. Test loading grew in both, paired
+40.04 and +28.72 ms respectively. Keep tracking cold variance.

An isolated 160-pair Jitter repeat with the same probe gave 40.02 /
66.68 → 38.91 / 76.17 ms first result, 75.30 / 109.03 → 73.81 /
126.53 ms process CPU and 47.86 / 78.48 → 47.28 / 91.73 ms through
exit. Initialization p95 rose from 22.36 to 23.42 and child p95 from
10.69 to 13.08. The two slowest samples on each side overlapped
independent probe slowdowns of at least 7×. The higher Jitter p95
repeats. Its cause remains open.

The small recorded xtask control (limited by disk space) gave serial /
parallel checking 119.30 / 109.66 → 122.07 / 104.42 ms and erasure
5.22 / 2.46 → 9.33 / 2.47 ms. Repeat checking was 146.39 / 106.33
and erasure 4.57 / 4.26 ms. These controls parse live sources.
The parser scaling test for chained comparisons missed its 10× wall
time limit once (402.765 µs vs 4.029943 ms), then passed ten pinned
runs and the normal suite rerun without changing the gate.

### M26 — Keep recovery reads on inline Gravel owners

The compact store opted into inline run reads, but first access to a
shard still scheduled individual metadata operations through Tokio.
In a release pilot (70 pairs per runner) avoiding those handoffs
reduced median first cache response from 1.08 to 0.60 ms in Jitter
and 0.79 to 0.58 ms in AOT. Paired median first result improved
0.48 ms Jitter and worsened 0.84 ms AOT.

[Gravel #5](https://github.com/nikhilgarg28/gravel/pull/5) runs marker
checks, directory locking, manifest and index reads, WAL reads and
opening the append descriptor on the dedicated owner when explicitly
configured for inline I/O. Keep truncation, sync, writes and table
builds on Tokio. A cold page can stall other work on that owner.
The lifecycle test covers torn tails, subsequent appends, switching
backends and rejecting corrupted complete frames. Vendored source
matches ca3dea6. No cache format or compiler acceptance changes.

Compare 74f78270e with f9ac19b1b using the
[startup worker protocol](#m25--share-the-startup-workers). Release
builds, two jobs on CPUs 0–3, packaged LLVM, one prepared sysroot,
separate populated stores, two modules and explicit method edits.
Alternate order. Probe on CPU 4 on the repeat. Times in ms, median /
nearest-rank p95, additional exit time once per session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 9.98 / 13.80 | 50.18 / 78.42 | 51.52 / 85.64 | 4.59 / 28.31 |
| 100 | AOT | candidate | 8 | 12.14 / 80.87 | 51.57 / 535.21 | 53.01 / 543.80 | 4.50 / 22.25 |
| 100 | Jitter | baseline | 8 | 12.32 / 15.46 | 33.05 / 41.51 | 34.40 / 42.72 | 5.27 / 6.78 |
| 100 | Jitter | candidate | 8 | 12.80 / 19.46 | 35.64 / 46.27 | 36.95 / 48.27 | 4.93 / 7.14 |
| 10,000 | AOT | baseline | 100 | 13.28 / 25.41 | 60.66 / 100.14 | 62.70 / 101.56 | 6.43 / 18.53 |
| 10,000 | AOT | candidate | 100 | 12.82 / 21.61 | 60.73 / 94.47 | 63.23 / 96.00 | 6.05 / 19.46 |
| 10,000 | Jitter | baseline | 100 | 12.91 / 21.69 | 38.53 / 60.66 | 39.92 / 62.09 | 6.22 / 12.31 |
| 10,000 | Jitter | candidate | 100 | 13.18 / 18.94 | 37.94 / 70.14 | 39.54 / 71.82 | 6.10 / 12.54 |
| 10,000 | AOT | baseline repeat | 100 | 12.82 / 21.06 | 59.78 / 83.31 | 61.56 / 84.86 | 5.94 / 12.71 |
| 10,000 | AOT | candidate repeat | 100 | 12.74 / 18.53 | 59.67 / 98.43 | 61.20 / 99.86 | 5.66 / 12.49 |
| 10,000 | Jitter | baseline repeat | 100 | 13.04 / 19.34 | 37.09 / 67.01 | 38.50 / 68.38 | 5.98 / 12.45 |
| 10,000 | Jitter | candidate repeat | 100 | 12.82 / 17.91 | 35.91 / 49.52 | 37.38 / 52.96 | 5.77 / 9.72 |
| 100,000 | AOT | baseline | 8 | 11.24 / 13.80 | 54.01 / 60.53 | 55.45 / 61.89 | 5.28 / 8.74 |
| 100,000 | AOT | candidate | 8 | 10.43 / 32.46 | 52.79 / 501.22 | 54.33 / 513.23 | 5.21 / 23.22 |
| 100,000 | Jitter | baseline | 8 | 10.50 / 17.02 | 30.74 / 38.71 | 32.07 / 39.93 | 3.69 / 5.05 |
| 100,000 | Jitter | candidate | 8 | 9.83 / 14.90 | 32.86 / 35.38 | 34.77 / 36.68 | 4.05 / 4.62 |
| 100 | AOT | baseline warm | 30 | — | 38.68 / 60.90 | 40.16 / 62.24 | 14.78 |
| 100 | AOT | candidate warm | 30 | — | 38.01 / 88.50 | 39.36 / 90.54 | 12.74 |
| 100 | Jitter | baseline warm | 30 | — | 7.48 / 12.15 | 8.95 / 13.22 | 14.32 |
| 100 | Jitter | candidate warm | 30 | — | 7.56 / 12.62 | 9.03 / 14.19 | 16.19 |
| 10,000 | AOT | baseline warm | 30 | — | 44.05 / 55.62 | 45.67 / 57.06 | 206.75 |
| 10,000 | AOT | candidate warm | 30 | — | 43.57 / 64.61 | 45.12 / 65.86 | 230.89 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.09 / 13.87 | 8.09 / 14.11 | 161.91 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.22 / 9.74 | 8.41 / 10.90 | 190.20 |

| 200 pairs per runner at 10K | Jitter before | Jitter after | AOT before | AOT after |
|---|---:|---:|---:|---:|
| First cache response | 1.17 / 5.35 | 0.68 / 2.58 | 0.86 / 2.66 | 0.65 / 1.66 |
| Initialization | 12.97 / 19.82 | 12.86 / 18.83 | 13.02 / 24.05 | 12.79 / 21.60 |
| First result | 37.91 / 62.19 | 37.05 / 57.09 | 60.45 / 98.00 | 59.88 / 96.68 |
| Completion | 39.24 / 63.34 | 38.63 / 58.48 | 62.08 / 101.43 | 61.79 / 97.93 |
| Through exit | 45.49 / 73.13 | 44.44 / 65.89 | 69.36 / 150.87 | 68.33 / 120.61 |
| Process tree CPU | 71.49 / 107.92 | 71.39 / 103.88 | 90.05 / 173.95 | 88.24 / 154.38 |

First response improved in 152/200 Jitter and 151/200 AOT pairs.
Paired median first-result difference was −0.36 ms Jitter (106/200)
and −1.12 ms AOT (111/200). The Jitter tail moved in opposite
directions across the two runs and child p95 overall went from 10.19
to 11.92 ms. The small scaling samples include Jitter slowdowns at
both sizes. AOT maxima include a 535 ms candidate at 100 with 132 ms
in production typing and a 501 ms candidate at 100K with 285 ms in
linking. Retain all observations.

Six separate 10K pairs per runner with initially empty project stores
and alternating order gave median first result 1938.29 → 1734.94 ms
Jitter, 2044.37 → 1961.35 AOT and process CPU 2993.55 → 2663.68 and
3137.56 → 3025.83 respectively. These are noisy controls. The small
recorded xtask control gave checking 127.82 / 103.47 → 105.63 / 82.99
and erasure 6.93 / 5.29 → 3.89 / 2.99 ms serial / parallel. It does
not use Gravel.

Only 4/200 fresh candidate Jitter edits reached 30 ms. Median time
outside the session was 2.52 ms, initialization 12.86 (including 11.35
concurrent executable identity), request and manifest 1.72, combined
production and test compilation 11.82, child phase 5.76 and residual
1.83 ms. These are separate medians. Measure changes to the first two
large costs against full first result.

### M27 — Build overlap groups only for client traits

On 2fdb8319c a temporary release probe timed the first type check for
45 fresh 10K Jitter method edits. Median production / test time in
microseconds was 238 / 43 for revisions, 344 / 296 collecting or
restoring file signatures, 126 / 107 merging, 496 / 485 checking
declaration diagnostics and 486 / 564 scheduling and running bodies.
Probe output was buffered until the end of each check. A separate
90-iteration release probe over the already checked standard library
alone spent 191 µs on coherence out of 226 µs in declaration diagnostics.

Two heads can overlap only if they implement the same resolved trait.
The prefix already has its own diagnostics. On the first implementation
of a trait in the client suffix, pull its earlier heads in order from the
existing trait index. With no frozen layer the ordinary check sees all
rows. Keep orphan checks, unsupported heads, generic candidates and
diagnostic order. The regression compares the exact library input
sequence with a full scan, including no library inputs for inherent
methods and no repeated group for two implementations of one trait.
Compare rendered diagnostics against full signature collection, including
the independent overlap errors for foreign implementations on primitives.

Release builds, two jobs, CPUs 0–3, separate prepared sysroots and
populated Gravel stores, packaged LLVM and explicit two-module method
edits. Compare with 2fdb8319c, alternating order. The repeat adds an
independent probe on CPU 4. Median / nearest-rank p95 milliseconds.
Exit is the additional wait after completion, once per warm session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 12.32 / 29.44 | 56.03 / 269.23 | 57.44 / 286.43 | 5.19 / 114.61 |
| 100 | AOT | candidate | 8 | 10.09 / 37.19 | 49.52 / 137.08 | 51.01 / 138.38 | 4.79 / 6.12 |
| 100 | Jitter | baseline | 8 | 9.75 / 13.19 | 27.25 / 31.51 | 28.50 / 32.65 | 3.64 / 5.15 |
| 100 | Jitter | candidate | 8 | 10.87 / 12.75 | 29.84 / 33.60 | 31.14 / 34.90 | 4.53 / 11.82 |
| 10,000 | AOT | baseline | 100 | 11.33 / 16.51 | 51.91 / 74.76 | 53.39 / 76.38 | 4.98 / 9.11 |
| 10,000 | AOT | candidate | 100 | 11.11 / 18.17 | 51.53 / 120.12 | 52.99 / 134.18 | 4.70 / 12.53 |
| 10,000 | Jitter | baseline | 100 | 12.25 / 19.76 | 35.82 / 52.15 | 37.25 / 53.79 | 5.88 / 11.92 |
| 10,000 | Jitter | candidate | 100 | 12.25 / 17.41 | 35.62 / 51.33 | 36.99 / 53.21 | 5.63 / 12.43 |
| 10,000 | AOT | baseline repeat | 100 | 13.37 / 20.40 | 62.89 / 177.98 | 64.28 / 180.64 | 6.04 / 16.61 |
| 10,000 | AOT | candidate repeat | 100 | 12.84 / 22.81 | 61.08 / 92.84 | 62.54 / 94.13 | 5.94 / 15.72 |
| 10,000 | Jitter | baseline repeat | 100 | 12.83 / 18.39 | 37.56 / 53.72 | 39.05 / 55.73 | 5.51 / 10.87 |
| 10,000 | Jitter | candidate repeat | 100 | 12.99 / 19.62 | 38.09 / 83.21 | 39.45 / 84.63 | 5.45 / 10.29 |
| 100,000 | AOT | baseline | 8 | 13.50 / 15.36 | 56.55 / 65.17 | 58.03 / 66.57 | 5.24 / 6.85 |
| 100,000 | AOT | candidate | 8 | 12.13 / 25.12 | 58.06 / 222.96 | 59.55 / 239.54 | 5.25 / 34.42 |
| 100,000 | Jitter | baseline | 8 | 11.30 / 15.53 | 30.29 / 40.74 | 31.51 / 41.92 | 4.06 / 5.81 |
| 100,000 | Jitter | candidate | 8 | 10.79 / 12.43 | 30.21 / 33.19 | 31.56 / 34.43 | 5.09 / 7.22 |
| 100 | AOT | baseline warm | 30 | — | 33.47 / 48.14 | 35.16 / 50.37 | 10.45 |
| 100 | AOT | candidate warm | 30 | — | 33.28 / 42.50 | 34.59 / 45.27 | 9.36 |
| 100 | Jitter | baseline warm | 30 | — | 7.00 / 8.97 | 8.19 / 10.13 | 12.58 |
| 100 | Jitter | candidate warm | 30 | — | 6.60 / 9.65 | 7.77 / 10.68 | 16.20 |
| 10,000 | AOT | baseline warm | 30 | — | 44.74 / 87.22 | 46.12 / 88.43 | 194.86 |
| 10,000 | AOT | candidate warm | 30 | — | 43.92 / 64.67 | 45.26 / 65.85 | 228.75 |
| 10,000 | Jitter | baseline warm | 30 | — | 7.36 / 9.69 | 8.70 / 14.64 | 180.52 |
| 10,000 | Jitter | candidate warm | 30 | — | 7.74 / 10.30 | 8.92 / 11.36 | 197.33 |

| 200 pairs per runner at 10K | Jitter before | Jitter after | AOT before | AOT after |
|---|---:|---:|---:|---:|
| Production typing | 2.10 / 4.56 | 1.83 / 5.37 | 1.84 / 6.60 | 1.58 / 3.38 |
| Test typing | 1.95 / 4.22 | 1.71 / 4.34 | 1.79 / 3.92 | 1.51 / 3.12 |
| Initialization | 12.57 / 18.96 | 12.73 / 19.37 | 12.16 / 20.02 | 12.09 / 22.32 |
| First result | 36.72 / 53.72 | 36.65 / 83.21 | 56.77 / 110.07 | 56.15 / 92.97 |
| Completion | 38.14 / 55.73 | 38.14 / 84.63 | 58.29 / 116.49 | 57.67 / 100.04 |
| Through exit | 43.77 / 69.56 | 44.00 / 94.36 | 64.50 / 131.45 | 62.88 / 110.58 |
| Process tree CPU | 69.71 / 98.48 | 69.53 / 147.92 | 82.30 / 163.72 | 81.51 / 134.60 |

Production typing improved in 146/200 Jitter pairs and 160/200 AOT.
Test typing improved in 141/200 for each. Paired median first result
was +0.02 Jitter (99 wins) and −1.70 AOT (120 wins). Nine candidate
Jitter edits reached 30 ms. The AOT p95 increase in the first run
reversed in the repeat. Four of the five slowest Jitter candidates in the
repeat were samples 33, 53, 73 and 93. The slowest two overlapped
13.45× and 9.96× independent probe slowdowns. Keep all samples.

Reverse the initial launch order for 200 more isolated Jitter pairs
with the probe. First result 34.89 / 55.54 → 34.46 / 43.82 ms,
paired −0.83 ms. Across all 400 pairs, first result 35.83 / 53.77 →
35.39 / 53.54, paired −0.42 ms (213 wins), completion 37.30 / 56.21
→ 36.86 / 58.23 and through exit 42.90 / 66.19 → 42.39 / 63.81.
Process CPU 68.69 / 97.26 → 67.71 / 98.10. Production and test typing
improved in 298 and 296 pairs. Keep the reduction in typing work.
No consistent tail improvement.

With empty project stores, 18 separate pairs alternating order, last
12 with the probe. Jitter first result 1585.99 → 1683.86 ms, paired
+60.19 ms, slower in 11/18. CPU 2504.81 → 2686.74. Median paired
production and test typing deltas were −1.47 and −15.09 ms. The last
12 pairs alone gave −2.65 ms first result. Keep cold Jitter open.
AOT 1798.40 → 1739.87 ms first result, paired −37.27 and CPU 2828.47
→ 2656.42. Small xtask control serial / parallel checking 135.92 /
113.76 → 118.96 / 96.47 and erasure 4.97 / 2.35 → 3.48 / 3.41 ms.

### M25 — Reduce the release driver's identity input

Use 2c342d0e5, a prepared sysroot, warm OS caches and CPUs 0–3.
First, run 80 shuffled rounds with a fresh probe process per observation.
Hash a hard link to the complete release driver with the driver's
BLAKE3 and four scoped workers. Also run the same work alongside
`prepare_session` on its shared startup pool. Median wall ms inside the
probe, process user / system CPU ms and minor faults follow.

| Work | Wall | User | System | Faults |
|---|---:|---:|---:|---:|
| Library alone | 6.70 | 10.73 | 5.39 | 2,280 |
| Identity alone | 5.80 | 12.98 | 4.99 | 983 |
| Identity alone with MAP_POPULATE | 6.57 | 12.97 | 4.22 | 979 |
| Both | 10.63 | 23.15 | 9.46 | 2,908 |
| Both with MAP_POPULATE | 10.83 | 23.66 | 7.70 | 2,906 |
| Both with sequential advice | 10.81 | 23.35 | 8.22 | 2,907 |
| Both after touching each 64 KiB | 10.55 | 22.37 | 9.25 | 2,905 |

Keep ordinary mapped reads. An isolated allocation probe over the
typed prefix on CPU 1 measured 16,019 allocations requesting 2,108,989
bytes and median 1.68 ms across 60 decodes. Function signatures alone
accounted for 9,146 allocations, 967,230 bytes and 0.91 ms. This is a
candidate for future demand loading.

Use Cargo profile overrides to vary the number of code generation
units. Compare each release build with the unmodified 40,800,152-byte
driver on alternating 10K two-module method edits. Keep two jobs, the
packaged LLVM runtime, explicit ranges and independent populated stores.
Every process still hashes its complete running executable. Pilots
use the same prepared library since no source or manifest changed.

| Pilot | Bytes | Jitter pairs | First result median before → after | Paired median | Faster |
|---|---:|---:|---:|---:|---:|
| Driver 1 | 37,845,448 | 70 | 30.06 → 28.70 | −1.51 | 47 |
| Driver 1 reversed, Jitter alone | 37,845,448 | 200 | 29.40 → 29.13 | −0.85 | 113 |
| Driver 1 repeat | 37,845,448 | 150 | 33.73 → 32.69 | −0.91 | 84 |
| Driver 2 | 38,338,344 | 100 | 37.41 → 35.91 | −0.63 | 54 |
| Six crates 4 | 37,236,872 | 100 | 39.92 → 39.89 | +0.54 | 47 |

The six crates were driver, types, core, elab, resolve and erase.
Across the 420 driver-1 pairs Jitter identity fell 10.16 → 8.91 ms,
initialization 11.22 → 10.38, first result 31.29 / 44.51 → 30.19 /
43.85 median / p95 and process CPU 61.77 → 59.59 ms. Driver-only
release rebuilds took 127 s for one unit and 90 s for two. Trading
parallelism for smaller generated code makes release builds slower.
Development builds and guest code generation are unchanged.

Rebuild from the manifest with a separate prepared sysroot and compare
with 2c342d0e5. Times in ms, median / p95. Exit is additional time
after completion, once per session. Warm rows exclude startup.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 14.25 / 25.34 | 63.18 / 358.80 | 64.81 / 426.51 | 7.89 / 107.70 |
| 100 | AOT | candidate | 8 | 13.19 / 72.55 | 67.21 / 236.80 | 69.00 / 238.07 | 6.18 / 9.28 |
| 100 | Jitter | baseline | 8 | 12.92 / 42.17 | 35.13 / 93.28 | 37.16 / 94.60 | 6.56 / 10.04 |
| 100 | Jitter | candidate | 8 | 12.89 / 28.10 | 34.04 / 621.16 | 35.27 / 728.31 | 6.76 / 76.20 |
| 10,000 | AOT | baseline | 100 | 12.53 / 20.88 | 59.28 / 104.90 | 61.10 / 107.11 | 6.18 / 27.85 |
| 10,000 | AOT | candidate | 100 | 12.01 / 17.85 | 57.81 / 107.98 | 59.36 / 109.54 | 5.82 / 12.04 |
| 10,000 | Jitter | baseline | 100 | 12.60 / 20.76 | 34.67 / 53.03 | 36.03 / 54.44 | 5.02 / 11.63 |
| 10,000 | Jitter | candidate | 100 | 11.68 / 18.29 | 34.78 / 44.35 | 36.19 / 45.77 | 5.00 / 9.88 |
| 10,000 | AOT | baseline repeat | 100 | 12.56 / 18.24 | 60.01 / 91.38 | 61.33 / 92.83 | 5.75 / 15.94 |
| 10,000 | AOT | candidate repeat | 100 | 11.63 / 22.70 | 58.45 / 85.24 | 60.10 / 96.12 | 5.64 / 14.63 |
| 10,000 | Jitter | baseline repeat | 100 | 12.69 / 20.67 | 36.01 / 53.93 | 37.33 / 55.15 | 5.61 / 10.12 |
| 10,000 | Jitter | candidate repeat | 100 | 11.78 / 20.31 | 34.40 / 50.23 | 35.68 / 51.50 | 5.42 / 13.33 |
| 100,000 | AOT | baseline | 8 | 13.80 / 23.19 | 64.85 / 75.16 | 66.30 / 76.53 | 9.30 / 32.43 |
| 100,000 | AOT | candidate | 8 | 13.71 / 19.55 | 61.49 / 726.06 | 63.02 / 732.20 | 5.83 / 27.31 |
| 100,000 | Jitter | baseline | 8 | 15.52 / 19.26 | 45.97 / 68.32 | 47.56 / 70.10 | 5.82 / 20.52 |
| 100,000 | Jitter | candidate | 8 | 14.14 / 18.72 | 45.77 / 68.18 | 48.15 / 70.94 | 6.31 / 9.64 |
| 100 | AOT | baseline warm | 30 | — | 36.17 / 60.57 | 37.64 / 62.23 | 9.45 |
| 100 | AOT | candidate warm | 30 | — | 34.23 / 106.58 | 35.35 / 108.29 | 11.89 |
| 100 | Jitter | baseline warm | 30 | — | 5.78 / 11.55 | 6.95 / 12.59 | 11.02 |
| 100 | Jitter | candidate warm | 30 | — | 5.96 / 10.44 | 7.24 / 11.48 | 8.49 |
| 10,000 | AOT | baseline warm | 30 | — | 39.29 / 61.12 | 40.62 / 64.40 | 177.55 |
| 10,000 | AOT | candidate warm | 30 | — | 39.04 / 51.30 | 40.38 / 52.45 | 152.30 |
| 10,000 | Jitter | baseline warm | 30 | — | 9.55 / 21.59 | 10.58 / 23.49 | 589.90 |
| 10,000 | Jitter | candidate warm | 30 | — | 9.25 / 16.39 | 10.59 / 17.90 | 226.67 |

Across both sets of 100 fresh pairs per runner at 10K, Jitter first
result was 34.90 / 53.93 → 34.71 / 50.23, paired median −1.20 ms
(114/200 faster). Only 33/200 candidate results were within 30 ms.
Median launch was 2.40, initialization 11.72 (including concurrent
identity at 9.95), request and manifest 1.61, compiler 10.62,
children 4.98 and residual 1.59. These are separate medians.
AOT first result was 59.49 / 104.90 → 58.01 / 98.54, paired −2.12,
CPU 86.59 / 156.03 → 83.67 / 144.49 and through exit 68.06 /
126.01 → 65.91 / 123.21. AOT initialization p95 grew from 19.95
to 20.98 even as the median fell from 12.53 to 11.90.

The eight-pair controls cannot establish flat scaling. At 100K
candidate AOT edit 7 spent 575 ms linking. At 100 candidate Jitter
edit 8 spent 260 ms in test checking and 169 in children. Keep those
samples. With eight observations p95 is the maximum.

With the launch order reversed for 200 more Jitter pairs first result
was 39.77 / 69.19 → 38.36 / 81.02. The p95 regression in this repeat
includes higher child and CPU tails. Across all 400 pairs identity
was 11.70 / 20.18 → 10.64 / 16.84, initialization 13.08 / 22.84 →
12.13 / 20.57, first result 37.05 / 66.64 → 36.38 / 65.44 (paired
−1.30, faster in 237), completion 38.63 / 68.51 → 37.98 / 67.22,
through exit 45.29 / 83.57 → 43.99 / 84.69 and CPU 72.25 / 113.99 →
69.47 / 113.30. The identity and CPU savings repeat. The end-to-end
tail does not consistently improve.

With warm dependencies the 16-unit release driver override built in
59 s versus 127 s in the one-unit pilot. The final manifest build
also rebuilt sysroot and took 146 s. The 2.95 MB saving matters on
every launch but this is expensive for Rust release development.
Use the [profile override](../perf/README.md#release-executable-identity)
for faster local compiler rebuilds. The small standalone xtask control
uses a separate executable unaffected by the driver profile. Serial /
parallel checking took 114.30 / 114.38 → 125.92 / 113.85 ms and erasure
3.30 / 1.86 → 7.40 / 2.71. No work budget changes.

With empty stores and prepared sysroots in 18 alternating pairs at
10K, first result was 1733.63 → 1670.74 ms Jitter and 1781.17 →
1803.55 AOT. Paired medians went the other way (+20.47 and −67.95
respectively). CPU 2685.53 → 2799.67 and 2813.40 → 2868.65 ms.
No consistent cold win. All 35 incremental scenarios passed along
with the fresh 4096-function method, body and 128-sibling controls.

### M27 — Decode typed library functions on demand

On 1f8561a6f the previous allocation probe attributed 9,146 allocations
and 967,230 requested bytes to typed function headers. Instrumented
the table reads for one fresh 10K Jitter edit. Rebuilding the method
index alone asked for a function 1,545 times to read its name.
Declaration checks visited the entire table before filtering out library
declarations, and revision keys visited it for file and node numbers.

Store the name, file and node with each length-delimited function in the
checked frontend image. Use those fields for method indexing, declaration
locations and the exact export namespace. Share the mapped bytes and
decoded headers across both projections. Keep ordinary serde and project
cache records flat. Check the toolchain stamp and digest over both halves
before exposing the directory. As with the Core tables, the matching
toolchain writer is trusted to encode the rows. The prepared 64-bit
little-endian image grew from 7,330,272 to 7,356,544 bytes.

Start declaration passes at the logical boundary captured when the prefix
finished. Continue to check mixed implementation groups including earlier
methods. The first prototype called skip after mapping indices to rows,
which decoded all 1,664 functions. Starting the range before mapping
decoded three. Check absolute function dependencies on both sides of
the boundary, truncation, serialization, all four target round trips and
a budget of eight decodes on the projected edit.

Alternate the unmodified and candidate release drivers on CPUs 0–3 with
two jobs, packaged ORC, separate prepared sysroots and populated Gravel
stores. Use explicit method ranges across two modules. Repeat at 10K
with a CPU 4 host probe. Median / nearest-rank p95 in ms. Exit measures
additional time after completion, once per session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 13.83 / 26.32 | 57.09 / 88.12 | 58.52 / 90.96 | 5.42 / 6.82 |
| 100 | AOT | candidate | 8 | 12.37 / 15.15 | 60.33 / 79.24 | 62.78 / 80.99 | 5.47 / 6.77 |
| 100 | Jitter | baseline | 8 | 11.53 / 24.10 | 36.14 / 461.19 | 37.47 / 471.41 | 9.05 / 40.97 |
| 100 | Jitter | candidate | 8 | 12.94 / 84.30 | 34.47 / 370.11 | 35.95 / 373.70 | 5.72 / 12.97 |
| 10,000 | AOT | baseline | 100 | 11.01 / 19.14 | 52.75 / 77.18 | 54.19 / 78.40 | 5.23 / 10.69 |
| 10,000 | AOT | candidate | 100 | 10.71 / 15.09 | 52.37 / 97.89 | 53.91 / 106.78 | 4.90 / 13.26 |
| 10,000 | Jitter | baseline | 100 | 10.79 / 16.77 | 30.17 / 42.86 | 31.35 / 44.38 | 4.27 / 8.92 |
| 10,000 | Jitter | candidate | 100 | 9.93 / 15.00 | 29.97 / 52.52 | 31.24 / 54.12 | 4.18 / 9.78 |
| 10,000 | AOT | baseline repeat | 100 | 13.37 / 20.73 | 65.63 / 102.43 | 66.86 / 103.54 | 7.02 / 18.28 |
| 10,000 | AOT | candidate repeat | 100 | 12.51 / 22.60 | 63.60 / 122.28 | 65.28 / 169.31 | 5.94 / 14.07 |
| 10,000 | Jitter | baseline repeat | 100 | 12.14 / 18.35 | 35.48 / 53.95 | 36.96 / 55.25 | 5.74 / 10.91 |
| 10,000 | Jitter | candidate repeat | 100 | 11.56 / 19.32 | 34.05 / 53.25 | 35.47 / 54.53 | 5.21 / 9.42 |
| 100,000 | AOT | baseline | 8 | 12.99 / 14.74 | 61.31 / 78.01 | 62.29 / 82.48 | 7.27 / 13.95 |
| 100,000 | AOT | candidate | 8 | 16.48 / 94.90 | 69.97 / 691.53 | 72.39 / 693.37 | 6.23 / 9.17 |
| 100,000 | Jitter | baseline | 8 | 12.29 / 16.70 | 33.76 / 76.25 | 35.23 / 77.50 | 5.30 / 12.47 |
| 100,000 | Jitter | candidate | 8 | 9.96 / 18.71 | 31.08 / 48.69 | 32.47 / 49.92 | 4.42 / 6.94 |
| 100 | AOT | baseline warm | 30 | — | 31.56 / 51.06 | 32.89 / 52.18 | 9.59 |
| 100 | AOT | candidate warm | 30 | — | 31.21 / 38.66 | 32.35 / 43.32 | 8.53 |
| 100 | Jitter | baseline warm | 30 | — | 5.56 / 12.21 | 6.59 / 13.37 | 10.86 |
| 100 | Jitter | candidate warm | 30 | — | 5.44 / 9.42 | 6.51 / 12.03 | 14.88 |
| 10,000 | AOT | baseline warm | 30 | — | 36.96 / 47.37 | 38.16 / 48.53 | 177.69 |
| 10,000 | AOT | candidate warm | 30 | — | 36.63 / 54.77 | 37.74 / 55.97 | 156.98 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.71 / 9.46 | 7.79 / 10.59 | 172.03 |
| 10,000 | Jitter | candidate warm | 30 | — | 6.85 / 9.88 | 7.99 / 12.52 | 180.86 |

In the prototype the function collector obtained a fresh ID by querying
the table length. Within the file's read scope that added a dependency
on the entire program. Two existing signature reuse tests caught it.
Now appending returns the ID without querying the table. Check that
append records no dependency and later lookups record their absolute
IDs. The independent elaboration oracle uses Bodies::All. Require it
to open every header and keep the demand budget for ordinary requests.

In the first 200 pairs at 10K candidate Jitter launch, initialization,
request plus manifest, production and test compilation, children and
residual medians were 2.29, 10.65, 1.47, 9.81, 5.02 and 1.48 ms.
With 200 additional pairs of Jitter alone in reverse order, first
result in that repeat was 34.82 / 64.65 → 33.91 / 52.40. Across
all 400 pairs the candidate opened exactly three headers every time.
Median / p95 results in ms follow.

| Jitter at 10K | Before | After |
|---|---:|---:|
| Restore typed prefix | 3.31 / 7.18 | 1.66 / 4.96 |
| Restore frontend | 7.88 / 12.27 | 5.62 / 9.63 |
| Concurrent executable identity | 10.45 / 16.28 | 9.44 / 13.95 |
| Initialization | 11.79 / 18.82 | 11.03 / 16.50 |
| First result | 34.21 / 59.72 | 33.19 / 53.13 |
| Completion | 35.54 / 60.98 | 34.59 / 54.42 |
| Through exit | 41.37 / 65.88 | 40.02 / 62.29 |
| Process CPU | 65.64 / 92.31 | 62.97 / 85.22 |

First result improved in 231/400 pairs, paired median −0.88 ms.
91/400 met 30 ms compared with 63 before. The 29.97 ms first
series did not repeat. Warm paired median +0.02 ms over 30 pairs.
The 100 and 100K controls each read three headers. With eight pairs
their p95 is the maximum. The slowest candidate AOT at 100K spent
331 ms loading production, 60 in request setup and 60 checking it.

AOT in the first 200 pairs improved at median but regressed at p95.
First result 59.30 / 95.19 → 58.82 / 122.28 ms, through exit 67.61 /
110.76 → 65.89 / 234.00 and CPU 85.50 / 133.86 → 82.77 / 246.57.
9 baseline and 14 candidate first results exceeded 100 ms. Link p95
was 34.83 → 44.91, with a 490 ms link on candidate repeat edit 32.
Other slow samples accumulated time in production loading and object
preparation. Keep all observations.

The AOT-only repeat of 200 pairs with reversed order reproduced the
tail (62.34 / 82.64 → 61.19 / 128.63 ms). Across all 400 AOT pairs
typed restore fell 3.41 / 8.03 → 1.66 / 5.23 and initialization
11.87 / 20.35 → 11.51 / 18.47. First result 60.48 / 89.70 → 59.76 /
128.63, paired median −0.85, 224 faster. Through exit 68.52 / 101.83
→ 66.82 / 174.73 and CPU 87.02 / 129.76 → 83.77 / 187.90. Linking
21.93 / 33.87 → 21.94 / 50.37. Of 15 candidate first results above
100 ms in the isolated run, seven coincided with >3× CPU time for an
unrelated CRC32 on CPU 4. Even the 159 pairs without that signal on
either side showed p95 81.12 → 104.54. Host variation alone does not
explain the tail. Keep it open for investigation.

Six alternating cold pairs with prepared sysroots and empty stores
gave AOT first result 1977.68 → 1886.13, CPU 2955.19 → 2918.58,
Jitter first result 1817.38 → 1840.66 and CPU 2840.07 → 2807.57.
Paired median first-result changes were −76.07 and −115.79 ms.

Standalone small xtask serial / parallel checking 130.86 / 109.11 →
143.33 / 114.26 (prototype) → 115.66 / 117.70 ms (corrected). Erasure
4.33 / 3.15 → 5.13 / 2.34 → 6.13 / 3.84. The corrected parallel
sample also took 506.7 ms parsing against 178.2 before. These wall
times are noisy. This image is used only with a prepared library.

### M29 — Wake the AOT runner on child exit

Repeat the previous 1f8561a6f vs 41bd4636e AOT comparison in four
new projects of 100 pairs each. Alternate order within each project
and reverse the first binary in two of them. On CPUs 0–3, with the
CRC32 probe on CPU 4, 10K functions, two modules, explicit method
edits, two jobs and matching prepared sysroots, first result was
57.51 / 97.25 → 56.09 / 76.36 ms median / p95 over 400 pairs.
Linking 20.73 / 32.71 → 20.52 / 31.55. The previous tail increase
did not persist in these projects. Both observations stand. This
does not identify the cause of the earlier outliers.

AOT child time was stable at 5.79 / 6.74 → 5.79 / 6.49. On this
host 80 launches of /bin/true with the 5 ms status loop took 5.44 /
5.74 versus 0.85 / 1.37 ms with pidfd polling. On Linux wait for
exit readiness within the time remaining, then check status as usual.
A signal also returns control to the status and deadline checks.
Retain the sleep fallback for unsupported platforms and bound it by
the remaining time. This avoids a fixed delay for short tests. It
does not change how either compiler target is checked or linked.

Compare against 41bd4636e on the same four CPUs with the packaged
ORC runtime, independent Gravel stores and the same prepared sysroot.
Only the driver changes. Use the same method edit and alternate
binaries. The second 10K run includes the host probe. Median /
nearest-rank p95 in ms. Exit is extra time after completion and occurs
once in a warm session.

| Functions | Runner | Run | Edits | Initialization | First result | Completion | Exit |
|---:|---|---|---:|---:|---:|---:|---:|
| 100 | AOT | baseline | 8 | 10.01 / 12.74 | 48.56 / 92.95 | 49.88 / 106.45 | 3.91 / 59.90 |
| 100 | AOT | candidate | 8 | 9.67 / 12.55 | 41.43 / 46.96 | 42.82 / 48.28 | 2.91 / 4.66 |
| 100 | Jitter | baseline | 8 | 8.65 / 9.51 | 27.59 / 28.84 | 27.89 / 29.88 | 3.87 / 4.51 |
| 100 | Jitter | candidate | 8 | 10.12 / 12.16 | 26.41 / 28.17 | 27.61 / 30.61 | 3.59 / 4.62 |
| 10,000 | AOT | baseline | 100 | 9.81 / 22.28 | 48.78 / 97.65 | 50.09 / 108.96 | 4.38 / 13.12 |
| 10,000 | AOT | candidate | 100 | 10.34 / 14.85 | 43.98 / 62.61 | 45.34 / 64.39 | 4.19 / 8.71 |
| 10,000 | Jitter | baseline | 100 | 9.58 / 15.14 | 28.13 / 35.21 | 29.22 / 36.47 | 3.96 / 6.09 |
| 10,000 | Jitter | candidate | 100 | 9.76 / 13.45 | 28.01 / 47.98 | 29.42 / 49.22 | 3.96 / 11.01 |
| 10,000 | AOT | baseline repeat | 100 | 9.64 / 13.86 | 48.56 / 62.55 | 49.96 / 63.93 | 4.21 / 7.19 |
| 10,000 | AOT | candidate repeat | 100 | 10.23 / 12.60 | 45.92 / 58.90 | 47.28 / 60.20 | 4.58 / 8.41 |
| 10,000 | Jitter | baseline repeat | 100 | 9.76 / 13.18 | 28.47 / 37.68 | 29.72 / 39.06 | 4.03 / 6.33 |
| 10,000 | Jitter | candidate repeat | 100 | 9.64 / 13.49 | 28.49 / 38.41 | 29.77 / 39.60 | 4.12 / 6.96 |
| 100,000 | AOT | baseline | 8 | 9.92 / 95.97 | 52.41 / 361.50 | 54.12 / 376.69 | 4.43 / 7.45 |
| 100,000 | AOT | candidate | 8 | 9.36 / 13.00 | 44.18 / 168.80 | 45.62 / 179.62 | 4.28 / 35.46 |
| 100,000 | Jitter | baseline | 8 | 9.05 / 10.35 | 26.57 / 40.05 | 28.56 / 41.31 | 4.49 / 9.34 |
| 100,000 | Jitter | candidate | 8 | 11.18 / 15.39 | 30.56 / 40.20 | 31.79 / 42.24 | 3.88 / 7.22 |
| 100 | AOT | baseline warm | 30 | — | 29.87 / 47.46 | 31.08 / 53.35 | 7.60 |
| 100 | AOT | candidate warm | 30 | — | 25.66 / 78.62 | 26.92 / 79.70 | 9.42 |
| 100 | Jitter | baseline warm | 30 | — | 5.30 / 8.50 | 6.32 / 9.56 | 7.99 |
| 100 | Jitter | candidate warm | 30 | — | 5.44 / 8.80 | 6.50 / 9.85 | 8.34 |
| 10,000 | AOT | baseline warm | 30 | — | 35.55 / 49.72 | 36.63 / 50.89 | 165.79 |
| 10,000 | AOT | candidate warm | 30 | — | 32.12 / 46.69 | 33.45 / 47.90 | 175.23 |
| 10,000 | Jitter | baseline warm | 30 | — | 6.19 / 11.24 | 7.26 / 13.22 | 148.90 |
| 10,000 | Jitter | candidate warm | 30 | — | 6.67 / 14.01 | 7.94 / 15.37 | 171.69 |

Reverse the order for 200 more pairs of each runner separately. For
AOT the isolated repeat's first result was 54.02 / 99.56 → 50.47 /
68.17. Across all 400 AOT pairs children fell 5.72 / 6.43 → 1.40 /
2.68 (396 faster), first result 51.73 / 90.60 → 47.81 / 66.36
(305 faster), completion 53.17 / 91.79 → 49.06 / 68.28 and through
exit 57.95 / 106.06 → 53.43 / 74.53. Process CPU 72.29 / 123.74 →
73.12 / 99.01. The main saving is waiting time. Warm AOT children
also benefit, with first result down in 27 of 30 edits.

Jitter does not use the AOT wait loop. Over the first 200 pairs,
candidate launch, initialization, request plus manifest, compilation,
children and residual medians were 2.05, 9.72, 1.40, 8.47, 4.51 and
1.41 ms. The 200-pair isolated repeat was slower, 31.66 / 55.19 →
32.07 / 78.86. Across all 400 pairs initialization 10.08 / 16.22 →
10.30 / 17.49, first result 29.40 / 50.51 → 29.78 / 63.33 (187
faster), completion 30.65 / 52.05 → 31.09 / 64.59, through exit
35.10 / 62.83 → 35.76 / 77.31 and CPU 56.50 / 91.30 → 58.32 /
107.75. 204 candidate edits at or below 30 ms versus 219 baseline.
The fast medians relative to the preceding experiment are common to
both versions. Jitter p95 increased in this comparison.

In a separate 60-edit diagnostic run with PROVERB_JITTER_TIMINGS=1,
11 lazy links took 3.37 ms combined per edit at median, including
2.10 fetching and 1.21 in ORC. Fetching included 0.45 in codegen
and 0.18 in cache writes. The 11 concurrent promotion callbacks
took 1.23 ms. Do not add them to the lazy links.

Six alternating cold 10K pairs, prepared library and empty stores,
gave AOT first result 1565.06 → 1580.20, CPU 2486.32 → 2477.22,
Jitter 1483.56 → 1582.81, CPU 2439.28 → 2439.26. Paired first
result changes −30.06 and +151.24. No reliable cold improvement.
The separate small xtask control measured serial / parallel
checking 115.97 / 96.82 → 101.28 / 103.95 and erasure 4.47 / 2.82
→ 3.47 / 1.78 ms. This change is confined to the driver.

### Fresh Jitter median checkpoint

Run the release candidate alone in three new projects, each with
100 measured 10K edits and a CPU 4 probe. Same two-module method
fixture, explicit byte ranges, two jobs, prepared sysroot, populated
Gravel and warm OS caches. First result median / p95 was 28.71 /
41.09, 27.66 / 32.38 and 27.65 / 41.37 ms. All three medians met
30 ms. This is a measured threshold on this host, not a latency bound.

| Candidate ms | Standalone 300 | All 700 including paired runs |
|---|---:|---:|
| Initialization | 9.70 / 13.52 | 10.00 / 15.06 |
| Concurrent identity | 8.14 / 11.62 | 8.64 / 13.79 |
| Children | 4.41 / 6.33 | 4.60 / 8.49 |
| First result | 28.05 / 39.25 | 28.92 / 52.19 |
| Completion | 29.32 / 40.64 | 30.25 / 53.55 |
| Through exit | 33.41 / 44.64 | 34.59 / 64.51 |
| Process CPU | 54.54 / 69.32 | 56.41 / 95.92 |

412 of 700 first results came within 30 ms. The difference from warm
median is 22.25 ms. The first-result targets are met for this workload,
while the M31 premium and stretch goals remain open. Keep the slower
isolated repeat in the data. The small 100 and 100K controls cover work
counts and gross scaling only. Validation passed all 35 incremental
scenarios, ten driver unit tests and 55 focused command tests including
timeout, subsequent test execution and spooled failure output.
