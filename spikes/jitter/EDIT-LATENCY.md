# Jitter after a one-function edit

## Compiler-owned revisions and preinitialized workers

[Interactive comparison](Jitter-Revisions.html) · [Raw measurements](Jitter-Revisions.json) · [Reproduction instructions](examples/edit_latency/README.md) · [Proverb test proposal](PROVERB-TEST.md)

Six configurations ran in rotating order, with 24 edits each at 10,000 functions and 12 at each other size. The prior build already registered symbols lazily. This run combines three changes. The benchmark adapter overlays one independently editable function on its immutable base. The image cache forks a new revision from a preinitialized blank LLJIT worker. The host validates each object's imports before delivery, eliminating a separate declaration round trip. The measurements do not isolate the contribution of each change.

| 10,000 functions, milliseconds | Median test entry | p90 entry | Median edited body | p90 edited body |
|---|---:|---:|---:|---:|
| Previous, demand | 41.0 | 82.0 | 82.3 | 154.6 |
| Previous, prefetch | 47.6 | 86.5 | 60.5 | 97.3 |
| Current, demand | 3.2 | 6.4 | 45.1 | 79.3 |
| Current, prefetch | 4.3 | 10.0 | 35.3 | 95.7 |
| Known leaf + Wild | 74.2 | 289.1 | 74.3 | 289.1 |
| Known leaf + LLD | 93.3 | 200.4 | 93.3 | 200.4 |

| Functions | Previous snapshot | Current snapshot | Previous image acquisition | Current image acquisition | Current test entry | One-time factory startup |
|---|---:|---:|---:|---:|---:|---:|
| 1,000 | 1.39 | 0.032 | 27.8 | 1.2 | 4.2 | 23.8 |
| 10,000 | 12.01 | 0.031 | 26.2 | 1.0 | 3.2 | 33.5 |
| 30,000 | 44.14 | 0.037 | 38.1 | 2.0 | 6.3 | 27.6 |

The scaling table uses demand mode in milliseconds. Factory startup is one observation per size outside the timed edits. Other columns are independent medians. All 192 measured Jitter runs emitted one object, privately linked 18 bodies and promoted all 18. Each size ran separately on a shared machine with substantial scheduling variability. The median improved with prefetch on the edited body at all three sizes. At 10,000 functions its p90 increased. The 30,000-function p90 for demand entry was 12.2 ms.

Time starts on file close. Both paths know exactly which Rust leaf changed. AOT runs real rustc on that leaf and fully relinks all objects. Jitter uses a running host, a disk cache with a hot memory tier and a previously indexed fixed-signature program. The test reaches the edited body after 16 helpers. Changing the entry itself would put compilation on the critical path to starting the test. This experiment excludes watcher delay, initial indexing, general invalidation, Proverb frontend work and process startup for the resident service. The historical Cargo baselines below were not rerun.

## Historical comparison before compiler-owned revisions

### Lazy registration with a host-owned snapshot

At 10,000 functions, lazy registration reduced median test entry from 109.6 to 43.4 ms. Prefetch brought median time to the edited function down to 59.8 ms. The previous build already loaded bodies lazily. The new build also defers registering symbols and removes the worker’s full copy of the symbol list. Both builds still rebuild the host snapshot on every edit. Neither reuses the prior revision's linked image.

[Interactive registration comparison](Jitter-Registration.html) · [288 timed edits](Jitter-Registration.json) · [Reproduction instructions](examples/edit_latency/README.md)

| 10,000 functions, 18 on the path | Median test entry | p90 entry | Median edited body | p90 edited body |
|---|---:|---:|---:|---:|
| Previous Jitter, demand | 109.6 | 214.1 | 163.3 | 279.3 |
| Previous Jitter, prefetch | 110.6 | 226.9 | 117.3 | 240.3 |
| Current Jitter, demand | 43.4 | 76.3 | 96.8 | 181.5 |
| Current Jitter, prefetch | 46.9 | 84.0 | 59.8 | 106.9 |
| Known leaf + Wild | 80.2 | 116.5 | 80.2 | 116.5 |
| Known leaf + LLD | 90.8 | 171.3 | 90.8 | 171.4 |

Each value is in milliseconds. Six configurations ran in rotating order, 24 edits each at 10,000 functions and 12 each at 1,000 and 30,000, plus two excluded warmups per configuration per size. The disk-backed artifact store had a hot memory tier. All 192 timed Jitter edits emitted exactly one new object and linked and promoted 18 bodies each. On the shared host, timing varied considerably between trials and runs. Compare the interleaved configurations within this table. In 18 of 24 rounds the prefetch path reached the edited body sooner than Wild. At 1,000 functions their medians were close at 64.7 and 63.4 ms, respectively.

| Functions | Previous template | Current template | Current snapshot | Previous entry | Current entry |
|---|---:|---:|---:|---:|---:|
| 1,000 | 29.4 | 27.7 | 1.1 | 34.1 | 31.1 |
| 10,000 | 91.0 | 27.1 | 12.2 | 109.6 | 43.4 |
| 30,000 | 213.8 | 25.2 | 37.3 | 255.6 | 66.2 |

The scaling table uses demand mode. Template is the median paired interval from snapshot ready to image acquisition, including eviction, process launch and ORC setup. Snapshot includes cloning the index, reading the leaf and rehashing the program. Each median is computed independently. Constant path length isolates the effect of an increasing number of unreferenced functions. A wide caller that imports thousands of callees will still need gates for those imports.

**What Wild measures.** The matched AOT driver hardcodes the one changed compilation unit, leaf.rs. It really recompiles it with rustc, then runs a full link over the new leaf, 17 reused hot objects, a prebuilt cold object and the harness and gates. This skips dependency discovery. In the separate Cargo rows below, Cargo and rustc decided what to rebuild with incremental compilation enabled. The harness did not record the exact set of regenerated codegen units. The registration experiment only reran the matched paths.

## Original benchmark before lazy registration

The measurement starts immediately after closing the edited source file. Test entry and the edited body record their own monotonic timestamps before any of their application work. These are distinct because a lazy runtime can defer work until after the test starts. All values below are milliseconds. The 10,000-function run used 16 fresh edits per mode. The two additional sizes used 12 each, for 224 timed edits in total. There were two excluded warmups per mode at each size.

### Original matched comparison with 10,000 functions

| Execution path | Median entry | p90 entry | Median edited body |
|---|---:|---:|---:|
| Known leaf + Wild | 58.8 | 97.4 | 58.8 |
| Known leaf + LLD | 73.4 | 103.3 | 73.5 |
| Jitter on demand | 105.0 | 198.1 | 141.4 |
| Jitter with changed leaf prefetched | 105.8 | 153.1 | 112.7 |

The two paths use real Rust LLVM codegen and the same 17 unchanged hot-path object files. Both compile one new leaf. Each AOT trial links a new executable, including a prebuilt object containing all 9,982 remaining functions. Jitter starts with a resident application index and artifact service, then creates a fresh snapshot, template and test process. The cache is disk-backed with a hot memory tier. Every timed Jitter trial had one new emission and 18 private links. Those links were promoted after first use. A different source hash was used on the next trial.

| Functions | Lazy entry | Prefetch entry | Wild entry | LLD entry | Lazy snapshot | Lazy template after snapshot |
|---|---:|---:|---:|---:|---:|---:|
| 1,000 | 34.3 | 34.6 | 50.0 | 54.9 | 1.3 | 30.2 |
| 10,000 | 105.0 | 105.8 | 58.8 | 73.4 | 11.7 | 88.6 |
| 30,000 | 248.1 | 252.6 | 88.0 | 94.9 | 38.4 | 204.4 |

Template time is the median of paired intervals from snapshot ready through image acquisition. It includes retirement on eviction, starting a new process, sending the manifest and registering the symbols with ORC. The experiment has no finer breakdown inside that interval. The number of functions the test executes is held constant. At 10,000 functions the median interval between test entry and reaching the leaf drops from 36.2 to 5.7 ms with prefetch. Prefetch helps the first use, while the template is on the critical path to starting any test.

The follow-up above changes both worker-side manifest handling and ORC registration. The measurements combine those two effects.

## Actual Cargo invocations

| Crate and selected test | Wild entry | LLD entry |
|---|---:|---:|
| Generated 129,889-line Rust crate, entry | 1,993 | 2,025 |
| regex-automata 0.4.13, regression_suffix_literal_count | 1,294 | 1,338 |

Each Cargo trial uses the incremental cache, a separate target directory per linker and crate, and warm dependencies. An existing regex regression test checks the same behavior while a revision marker changes inside Regex::new. No arbitrary third-party crate ran under Jitter. The Jitter adapter uses independent no_std functions behind one C signature and a preindexed manifest. It omits much of Cargo and rustc's crate-wide processing. Treat the Cargo section as a developer experience baseline. Inferring the end-to-end speedup of integrating Jitter into rustc from those rows would be misleading.

Measurements used Linux x86-64, four CPUs of quota, rustc 1.100.1 with LLVM 23.1.5, LLVM 19 ORC, Wild 0.11.0 and LLD 23.1.5. The machine was shared and timings varied. See the [reproduction instructions](examples/edit_latency/README.md), [raw trials](Jitter-Edit-Latency.json) and [interactive comparison](Jitter-Edit-Latency.html).
