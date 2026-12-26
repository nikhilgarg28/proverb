# Fresh compiler startup, M24–M31

- **Kind:** task
- **Status:** open

## Contract and measurement

A fresh process gets a checked base snapshot, the same Gravel store and
an exact range edit. A warm process retains its previous revision. A cold
build starts without project artifacts. Measure ordinary filesystem
discovery separately from explicit revisions. Never assume that unannounced
disk edits are impossible. Record the sysroot state and OS cache conditions.

Use release builds, two jobs, the same CPU set and toolchain, both AOT and
Jitter, and alternating baseline/candidate pairs. Use the two-module
method edit in [the suite](../perf/README.md#incremental-regression-suite)
at 100 and 10,000 functions, then 100,000 for scaling. Check an unrelated
module fanout, a dependency change, rejection and recovery. Report client
time to first result, completion and process exit separately, median and
p95, with work counts alongside. Record evidence in the
[compile-time log](compile-time-log.md). Track real packages as well as
synthetic fixtures. Timings are engineering targets on comparable hardware.
CI should enforce deterministic work limits and clean-compile agreement.

The M23 baseline at 10,000 functions was 185 ms fresh and 17 ms warm for
Jitter, 206 and 52 ms for AOT. First targets are 30 and 10 ms for Jitter
and 60 ms fresh for AOT. Stretch targets are 12–15 and 5 ms for Jitter
and 35–40 ms fresh for AOT.

## Representation

Share immutable views of finished work. Ship the target-specific compiler
environment as a mapped image. Keep project revisions, derived indices,
packed IR and relocatable objects in Gravel. An artifact handle owns or
pins its bytes across replacement and compaction. Use stable identities,
local coordinates and indexed tables where decoding is costly. Keep
scheduling, temporary inference and proof state, working arenas, addresses,
live linker state and hot views process-local. Avoid serializing Rust
object layouts or adding a second compiler for restoration.

Preserve the existing acceptance boundary. Structural validity, integrity,
compiler and kernel identity, dependency validity and justification for
reuse are separate checks. A cached verdict alone cannot establish a
proof. Test stale, incomplete and damaged inputs. Rebuild or reject as
required by the request contract. No new trusted shortcuts.

## Exit criteria

Close each item with a commit and measurement. Keep the old reader only
for the duration of a migration. Reopen a closed item for a demonstrated
regression. New language features are outside these gates.

- [ ] **M24 — Attribution.** Partition the client timeline and show
  overlapping worker intervals separately. Cover executable identity,
  mapping, validation, prelude, decoding, admission, runtime and database
  open, first shard access, queueing, copying, decoding and Jitter linking.
  Record bytes touched, copied and allocated. Explain at least 95% of
  the fresh critical path with no unexplained operation above 2 ms.
  Establish repeatable fresh, warm and cold controls.
- [ ] **M25 — Compiler image.** Avoid repeated frontend construction,
  program and elaborator decoding and library admission. Preserve exact
  identity and validation. Load on demand. Initialization below 10 ms,
  stretch 3–5 ms, without moving work into the first request.
- [ ] **M26 — Artifact access.** Pin shared values, batch independent
  requests and measure shard routing and first touch. Aggregate reads
  below 3 ms, bounded probes and zero full-value copies for eligible hits.
- [ ] **M27 — Semantic revisions.** Persist declaration interfaces,
  resolution and selection indices. Restore the changed declaration
  and consulted interfaces only. Unrelated declarations and modules
  must not increase semantic materialization counts.
- [ ] **M28 — Verification and erasure.** Reuse dependency-qualified
  results and environments. One checked and erased body per target on
  the isolated edit. Combined premium below 5 ms over warm.
- [ ] **M29 — Execution image.** Persist runtime catalogs, symbol metadata
  and linker plans. Bind lazily. Fresh Jitter preparation below 5 ms,
  stretch 1–2 ms, with no traversal of unrelated executable instances.
- [ ] **M30 — Sources.** Persist module topology and source chunks.
  Zero unrelated reads or traversal for explicit edits. Check filesystem
  changes independently and measure the cost of establishing freshness.
- [ ] **M31 — Integration.** Remove superseded paths. Gate allocations,
  copies, reads, invalidation, interrupted publication and recovery.
  Update AGENTS.md. Match clean results, preserve cold and AOT throughput
  and check the instruction gate. Target at most 10 ms fresh premium
  and at most 5 ms median growth from 100 to 100,000 functions.

## Log

- M24 started in bb71e4fab and a3e08ce52. The [startup report](../perf/README.md#startup-attribution)
  separates overlapping initialization work from requests and database
  response time from payload conversion. Still missing are detailed
  first-shard and queue times, allocation counts and launch attribution.
- M25 started in c11b096dc. Prebuild clean syntax for the exact shipped
  sources. Decode validated sections concurrently with the prefix check.
  Resolved and typed indices still need construction.
- M24 now supports isolated AOT trials and reports the slow requests with
  their own phase times. Reproduce with the commands in
  [the performance guide](../perf/README.md#diagnosing-tail-latency).
- M25 in aeb8d5e2e through 52b85b88b supersedes the executable syntax
  archive. Store resolved files, world and merged signatures together in
  the toolchain's checked target image. Decode both halves concurrently,
  resume the type interner and bind them to a fresh prefix identity.
  The prepared path skips source resolution and signature collection.
  It still allocates owned tables and indexes impls.
- Next, separate freezing from admission in the trace. Measure how much
  of each decoded table the first edit reads before changing the format.
  Keep exact prelude, term lineage and toolchain identity checks. Measure
  time to result alongside initialization so deferral alone cannot pass.
- M25 in c83784e5c and 94e5d654a separates closed logical definitions
  and five elaboration tables from the eager program. Admission consumes
  names in order. The kernel and program share the same definition handle.
  The first reader materializes a type and value, and subsequent readers
  share them. Elaboration uses a sorted path index over the mapped bytes.
  The normal JSON program and the client checking route are unchanged.
  Keep all store-relative term IDs on the validated path.
- The two new sections use the existing trusted sysroot and compiler
  stamp. Checksums catch damaged payloads before indexing. An arbitrary
  producer of project artifacts cannot supply lazy rows. Loading still
  hashes the sections and walks the directories. This is lazy allocation
  and decoding, with no guarantee that unreferenced pages stay untouched.
- M25 in d0e529172 packs the closed definitions of the Lean export at
  compile time. A differential test checks the full program and the
  serialized term store against the original JSON. The method-edit gate
  in 39605d6ba permits zero embedded definition decodes, separately from
  the target library. In a8331d1d5 Linux hashes the running executable
  with up to four scoped workers. The bytes covered and digest are the
  same as in the serial fallback. No workers survive to test execution.
- M26 started in 8847d60cb. Checkpoint large publications once at owner
  shutdown. A store test checks the WAL and immutable-run paths across
  statistics resets and worker-count changes. At 100K fresh response
  dropped from about 90 ms to 25–29 ms. The [measurements](compile-time-log.md)
  include cold shutdown and outliers. Still open are first-shard costs,
  copies and the cost of reopening runs as the cache grows.
- M24 in 04b0b6d4a reports the contributing stages by package load in
  each slow sample. M25 in 27f6c3c05 checks finite generic instantiation
  when making the shipped library. A session starts from those exact
  frozen tables, reusing the existing comparison of generic signatures,
  relevant body calls and member candidates. Client generics and changes
  to dispatch tables still require checking. Ordinary project cache
  records cannot seed this result. The incremental suite requires zero
  graph rebuilds on the isolated method edit, while the live driver test
  adds an unreachable growing cycle after a hit and checks recovery.
- M24 in f1904f0c1 measures Linux launch, dispatch, first input and
  completion separately on one monotonic clock. The timing gate checks
  their sum against the coordinator's uncovered interval. The first
  launch included the dynamic linker loading LLVM even on Cranelift AOT.
- M29 in 66a89a981 resolves LLVM 19 on first use by ORC. The Linux
  incremental suite checks both coordinator processes after executing a
  test. Only the isolated worker needs LLVM for these workloads. The
  demo compiler retains its direct linkage. Next measure how much of
  the blank worker's startup can safely overlap client compilation.
  A worker must never receive guest code or bindings before acceptance.
- M29 in 7795c6cb6 and 08aa30430 starts a blank ORC factory on the
  first valid Jitter session request. The coordinator sends no guest
  inputs until acceptance. Tests cover incompatible settings, rejection
  and recovery, and the suite verifies consumption of the early worker.
  Median preparation including dispatch now takes 4.30 ms at 10K.
  See the [log](compile-time-log.md) for CPU, exit and scaling.
  The remaining catalog work includes the directory miss in
  `UnitCatalog::select`, which walks selected function roots and
  rebuilds their symbol map. M29 remains open.
- M24 and M26 now record the response time of requests first reading a
  shard, including mixed batches. On initial pinned edits only, probe
  the 16 shards concurrently through the existing owners. Account for
  probes separately from actual reads. Count the residual wait in the
  end-to-end request. See the [log](compile-time-log.md) for the AOT
  follow-up and the explicit revision comparisons. The remaining read
  time is concentrated in first requests. Distinguish WAL replay, run
  metadata, queueing and actual lookup next. Probe counts alone cannot
  establish that recovery is independent of database size.
- M24 now records sub-tick process-tree CPU, system time, page faults
  and context switches on Unix fresh runs. Use these alongside phase
  timings in `perf/startup.py --tails`. The longer controls in the
  [log](compile-time-log.md) include both slow and fast samples.
- M25 reduces the size of the release driver by stripping static symbols.
  Every executable byte still contributes to identity. See the [profile
  override](../perf/README.md#release-executable-identity) for release
  debugging and the [log](compile-time-log.md) for isolated controls.
  The frontend prefix and program decoders remain on the critical path.
- M26 now uses the store's four-shard layout for the compiler, with
  the same two owners and aggregate WAL rotation budget. Checkpoint at
  the same average of 2,048 publications per logical shard. The [store
  guide](../jitter/store/README.md) covers compatibility and the
  [log](compile-time-log.md) separates the effects of layout and
  checkpoint policy. Earlier checkpointing alone hurt fresh latency in
  the wide layout. The read-time gate and long-running WAL growth across
  short sessions remain open.
- M30 now keeps one generation of selected syntax for unchanged
  external leaves in live discovery. The driver still checks physical
  files and module topology. Both production and test targets reuse
  the helper projection on the warm method workload. At 10K warm
  Jitter reached 8.02 ms and at 100K it took 13.58 ms. See the
  [log](compile-time-log.md) for the remaining scaling and fresh
  controls. Explicit revisions still need independent checks for
  unrelated module traversal before closing M30.
- M28 now shares 558 lowered library instances across production and
  tests for the two-module method edit. Exact extension checks include
  field and variant payloads. The incremental gate limits repeated
  lowering in the test target to 16 instances (11 observed). The first
  link still lowers 561 instances. Both targets still pay for library
  relocation and declaration checking. The [paired runs](compile-time-log.md)
  show about 1.3 ms saved in combined erasure at 10K. The one-body and
  combined premium gates are open.
- M28 reuses the admitted library inductives and checked definition
  directory under client type declarations. The [log](compile-time-log.md)
  records the separate probe and the 40-pair release comparison. At 10K
  fresh Jitter checking fell from 11.51 to 8.05 ms across both targets.
  The new kernel tests require directory sharing, correct certificate
  identity, collision order and agreement on a rejected forward reference.
  There is still a fixed cost to copying inductive tables and checking
  declarations. The edit still checks multiple client bodies.
- M25 splits the runtime bodies from the declaration table under a
  single checksum. The two loader workers restore them independently.
  Linux sessions budget the executable hash alongside them. Over 140
  paired 10K runs Jitter initialization fell from 16.99 to 15.09 ms.
  [Measurements](compile-time-log.md) include exact worker controls,
  both experiments and the AOT tail regression. Loading still rebuilds
  the runtime trees. The initialization and demand-loading gates stay open.
- M28 replays retained instance hits after priority selection and before
  dispatch. The same publisher discovers imports and relocates all
  instances. Median combined erasure now takes 9.39 ms for fresh Jitter
  at 10K. The production target still lowers the library roots. The
  [log](compile-time-log.md) includes cold and warm controls and the
  Jitter tail increase.
- M26 now retains validated Gravel responses for source archives.
  The incremental suite accounts for every projected archive byte.
  Paired runs now enforce equal fixture path lengths. At 10K the
  conversion cost fell by about 0.05 ms, but both median first results
  regressed. Aggregate reads remain over 5 ms. See the
  [log](compile-time-log.md) for the fixture bias and corrected results.
- M26 now reuses already verified leaves across independently validated
  production and test archives. Keep variable-length dependency edges
  last to preserve page boundaries. In 100 pairs per runner at 10K,
  every pair saved nine reads. Aggregate reads are still above target
  at 3.78 ms AOT and 4.88 Jitter. The [log](compile-time-log.md)
  records the cold Jitter and warm AOT regressions.
- M28 indexes the library bodies relevant to trait-value and dependent
  tuple admission once per library kernel. The first check still walks
  the library. Later checks only revisit the contributing library bodies
  and the client. Combined Core check at 10K fell by 0.70 ms AOT and
  0.56 ms Jitter. The [log](compile-time-log.md) records the end-to-end
  results and regressions.
- M24 adds an optional [host probe](../perf/README.md#diagnosing-periodic-host-slowdowns)
  for Linux tail investigations. All nine AOT edits over 175 ms in a
  separate comparison coincided with slow independent work on CPU 4.
  Report unadjusted timings, including every tail sample.
- M28 now records when the complete, verified target established that
  every concrete library root has a closed set of imports. Version 8
  of the checked component index binds this evidence to its directory.
  Fresh body projections link all surviving client roots and follow
  their imports. The 10K case links 3 production and 14 test instances,
  down from 561 and 569. Combined median erasure is 3.45 ms AOT and
  3.57 ms Jitter. See the [log](compile-time-log.md) for paired results.
  Checking and erasure still exceed the one-body and premium gates.
- M25 now indexes ordinary statements in the compiler-stamped sysroot.
  The producer uses Core's admission visitor and the same instance
  requests used for generic sharing. The fresh 10K method edit read
  six of 463 library bodies. Median body restoration fell from over
  6 ms to 0.45 ms and full initialization from about 14.8 to 13.1 ms.
  Executable identity still took over 12 ms. The [log](compile-time-log.md)
  records the cold controls, warm AOT regression and 100K outlier.
  Keep the initialization gate open.
- M25 now maps the checked image once per prepared session and shares
  up to four scoped workers across executable identity, frontend and
  Core restoration. The [comparison](compile-time-log.md#m25--share-the-startup-workers)
  includes the higher CPU and memory costs. Across 200 pairs per runner
  at 10K, median initialization reached 12.32 ms AOT and 12.12 Jitter.
  Keep M25 open. Reducing owned decoding and admission work should help
  more than further changes to worker assignment.
- M27 extends the organized library import index instead of resolving
  its leaves and appending their uses again. The clean comparison
  catches duplicate uses and counts new leaves. Two fresh 10K runs
  saved about 1 ms of resolution across both targets. Type checking
  took longer in both. See the [results](compile-time-log.md#m27--retain-organized-library-imports).
  The world and signature maps still get copied.
- M26 now samples item starts in the checked component archive.
  On a 10K single-file method edit this saved four reads and 32,456
  pinned bytes. The two-module case edits a small root. Its read
  count stayed unchanged. The [measurements](compile-time-log.md#m26--bound-the-item-search-for-edits-in-large-files)
  include both layouts and the AOT tail regression. Next trace the
  independent name lookups and branch reads in the two-module case.
- M26 retains bounded name-index answers in the component directory.
  At 10K this reduced median pinned bytes from 93,322 to 61,026
  and at 100K from 123,500 to 78,918. The 128-sibling control also
  needs at most two full searches. See the [results](compile-time-log.md#m26--retain-exact-snapshot-name-lookups)
  for the discarded batch experiment, warm AOT tails and fresh Jitter
  regression. Aggregate reads and overall latency remain above target.
- M27 shares primitive overloads per receiver across clients of a
  library prefix. The first 200 pairs at 10K saved 0.56 ms AOT and
  0.68 ms Jitter in median type checking across both targets.
  The [measurements](compile-time-log.md#m27--share-primitive-method-candidates-by-receiver)
  include the larger AOT tails. Restoring the prefix still builds
  this index and each client still copies the outer receiver map.
- M28 shares admitted inductive tables on a proof environment fork.
  Across 200 paired 10K edits per runner, combined median Core checking
  fell by 0.62 ms AOT and 0.59 ms Jitter. Fresh AOT stayed level.
  The [comparison](compile-time-log.md#m28--share-inductive-tables-across-proof-workers)
  includes a slower 100K Jitter result. Checking implementation
  termination and primitive obligations still traverses the library.
- M28 measures implementation goals without copying type trees.
  Across 300 pairs at 10K this reduced median Core checking across
  both targets by 0.69 ms AOT and 0.75 ms Jitter. The [results](compile-time-log.md#m28--measure-implementation-goals-without-cloning-their-types)
  include the higher AOT p95 and cold build costs. The remaining
  primitive obligations still require checking in both targets.
- M28 overlaps production checking with the sibling test frontend on
  a pinned revision. The [300 pairs](compile-time-log.md#m28--pipeline-the-test-frontend-behind-production-loading)
  saved 3.15 ms AOT and 1.99 ms Jitter in median paired differences.
  Jitter p95 rose. Keep the tail and the 100K read budget open.
  Production and test still check and erase their own reduced programs.
- M29 leaves the slot stack demand paged when the allocator supports it.
  The [template measurement](compile-time-log.md#m29--leave-zeroed-image-storage-demand-paged)
  saved 8 MiB private dirty and median image setup went from 3.89 to
  1.14 ms. At 10K fresh Jitter took 47.58 ms with 13.26 ms startup.
  Next prioritize initialization and the two semantic projections.
- M27 moves pending standard library diagnostics out of live package
  interfaces. Across [200 pairs](compile-time-log.md#m27--look-up-pending-declarations-on-binding-failure)
  interface work fell from 1.60 to 0.03 ms for Jitter. Fresh first
  result was 47.55 ms. The wait for the execution image grew. Measure
  factory acquisition separately from template preparation before
  advancing more work into the startup interval.
- M24 separates worker ORC setup from coordinator acquisition and
  template preparation. The [measurements](compile-time-log.md#m24--separate-jitter-worker-and-object-timings)
  show 18.79 ms of ORC setup beginning after 13.50 ms compiler
  startup. Only 0.58 ms of acquisition remains exposed at the median.
  Closing the gap needs a shorter combined launch path. An earlier
  fork during admission and direct native probes did not justify
  changing scheduling. Detailed materialization tracing is opt-in.
- M29 adds an [optional LLVM 19 runtime](../jitter/README.md#optional-smaller-orc-runtime)
  for isolated execution. [200 paired edits](compile-time-log.md#m29--package-llvm-for-the-orc-worker)
  reduced worker initialization from 17.63 to 3.60 ms, first result
  from 43.84 to 38.81 ms and CPU from 88.28 to 71.03 ms. With only
  0.07 ms waiting for ORC, prioritize the 12.36 ms compiler startup
  and 14.65 ms loading and checking both targets.
- M26 now uses [owner-local compact reads](compile-time-log.md#m26--read-compact-gravel-runs-on-the-shard-owner).
  Median aggregate read time at 10K fell to 2.77 ms Jitter and
  2.35 ms AOT over 200 pairs. At 100K the repeat gave 4.00 and
  3.32 ms. Keep the larger size, Jitter tails and performance
  with nonresident storage open.
- M25 now [shares resolved token uses by file](compile-time-log.md#m25--share-resolved-uses-by-file).
  The prepared 10K method edit validates all 30,182 rows and decodes
  210. Over 200 pairs, Jitter first result went from 41.19 to 39.81 ms.
  Initialization still costs 12.99 ms, loading and checking the two
  targets 14.19 ms and child execution 6.39 ms. Investigate the fixed
  declaration work in checking. Keep cold throughput and AOT tails open.
- M27 now [shares the library identity tables](compile-time-log.md#m27--share-standard-declaration-identities)
  and memoizes source hashes against exact immutable revisions. A
  fresh method edit uses three production and six test item slots
  over the shared index. Across 200 pairs, combined type checking
  fell from 4.78 to 4.13 ms Jitter. First result was flat at about
  40 ms. Initialization still took 13.43 ms and child execution
  6.40 ms. The 10K AOT p95 regression remains open.
- M29 now runs isolated Jitter queues on the host runtime and
  [overlaps native reads with image setup](compile-time-log.md#m29--overlap-native-reads-with-image-setup).
  Across 200 fresh 10K pairs child execution fell from 6.38 to
  5.07 ms and first result from 39.39 to 38.13 ms. Warm Jitter
  rose to 8.29 ms. Initialization and the two compiler projections
  still cost over 13 ms each. Keep the milestone open.
- M28 [shares library implementation and primitive checks](compile-time-log.md#m28--share-library-implementation-and-primitive-checks).
  Production checks 12 primitive bounds and tests reuse them with
  the same logical environment. Combined check time fell from 4.63
  to 4.13 ms Jitter across 200 fresh 10K pairs. First result was
  inconclusive at 36.20 ms and p95 rose to 50.35 ms. Keep the fresh
  target and cold AOT regression open.
- M28 [keeps small restored passes on the current lane](compile-time-log.md#m28--keep-small-restored-passes-on-the-current-lane).
  Across 200 pairs test checking fell from 3.24 to 2.69 ms Jitter.
  Fresh 10K first result was 37.82 / 63.26 ms median / p95,
  warm 7.72 / 22.67 and fresh AOT 57.65 / 72.33. Keep tails open.
  Initialization (13.08 ms) and compiler passes (12.62 ms) still
  dominate. [Giving executable identity the full pool first](compile-time-log.md#m24--check-cold-aot-and-scheduling-alternatives)
  moved costs into the first request and slowed the whole edit.
- M25 [maps checked signatures and follows generic ABI dependencies on demand](compile-time-log.md#m25--map-checked-function-signatures-and-discover-sharing-constraints-on-demand).
  Projected edits decode 346 of 1,103 signatures across all three sizes.
  Across 200 10K pairs, header loading fell from 2.74 to 1.84 ms and
  erasure from 1.53 to 0.86 ms Jitter. First result improved from 40.22
  to 38.64 ms but p95 rose to 72.68. Initialization remained at 13.54 ms
  with 12.15 ms spent concurrently on executable identity.
- M28 [passes the checked function directory to erasure](compile-time-log.md#m28--share-checked-function-positions-with-erasure).
  Across 200 paired 10K edits, erasure went from 0.76 to 0.54 ms
  Jitter. First result was 35.59 / 58.69 ms median / p95, warm
  7.52 / 14.06 and fresh AOT 53.10 / 75.37. Initialization took
  12.42 ms and compiler passes 11.14 ms. Keep cold Jitter open.
  [Reducing driver size](compile-time-log.md#m24--isolate-compiler-identity-cost)
  failed to improve the end-to-end Jitter comparison.
- M29 [sends validated promotion bytes with the link request](compile-time-log.md#m29--send-promoted-objects-with-the-link-request).
  Fewer socket calls and a paired median reduction of 0.12 ms in the
  child phase. Across 200 fresh 10K pairs Jitter first result was
  36.17 / 47.75 ms, warm 7.76 / 10.90 and fresh AOT 59.64 / 127.40.
  AOT alone repeated at 56.43 / 73.75. The earlier cold M28 Jitter
  regression repeated in ten of twelve pairs. Investigate test type
  checking and system CPU separately from erasure.
- M25 [reads validated library syntax by node](compile-time-log.md#m25--read-standard-syntax-from-the-mapped-image).
  Zero bulk expansions in 400 fresh edits at 10K. Jitter resolver
  restoration fell from 4.38 to 2.17 ms but initialization still took
  12.61 ms including concurrent executable identity at 11.30 ms.
  Fresh Jitter was 36.80 / 58.74 ms, warm 7.61 / 14.93 and fresh AOT
  58.87 / 90.19. The Jitter p95 increase repeated in isolation.
  Prioritize work on the critical path through startup and the 11.63 ms
  of production and test compilation.
- M26 [runs recovery reads on inline Gravel owners](compile-time-log.md#m26--keep-recovery-reads-on-inline-gravel-owners).
  At 10K Jitter first cache response fell from 1.17 to 0.68 ms.
  Fresh Jitter first result 37.05 / 57.09 ms, warm 7.22 / 9.74,
  fresh AOT 59.88 / 96.68. Cache response improved more consistently
  than first result. The main costs remain startup and compilation.
- M27 [limits coherence checks to client traits](compile-time-log.md#m27--build-overlap-groups-only-for-client-traits).
  Across 400 fresh Jitter pairs at 10K, production and test typing
  fell 2.07 → 1.79 and 1.94 → 1.67 ms. First result 35.39 / 53.54,
  warm 7.74 / 10.30. Fresh AOT 56.15 / 92.97 over 200 pairs. Cold
  Jitter regressed in 11/18 pairs despite lower paired typing times.
- M25 [reduces the release driver's identity input](compile-time-log.md#m25--reduce-the-release-drivers-identity-input).
  Across 400 pairs at 10K the full executable hash fell 11.70 → 10.64
  ms, initialization 13.08 → 12.13 and fresh Jitter 37.05 / 66.64 →
  36.38 / 65.44. Warm Jitter 9.25 / 16.39 and fresh AOT 58.01 /
  98.54. Release driver rebuild time more than doubled. Further work
  needs to address both library restoration and the 10.62 ms of
  production and test compilation.
- M27 [indexes typed standard function headers](compile-time-log.md#m27--decode-typed-library-functions-on-demand).
  Three of 1,664 headers opened per fresh edit. Across 400 pairs
  at 10K Jitter typed restoration fell 3.31 → 1.66 ms, initialization
  11.79 → 11.03 and first result 34.21 / 59.72 → 33.19 / 53.13.
  Warm Jitter 6.85 / 9.88. AOT first result 59.76 / 128.63. The
  AOT p95 regression repeated in isolation despite faster startup.
- M29 [waits for Linux AOT child exit](compile-time-log.md#m29--wake-the-aot-runner-on-child-exit).
  Over 400 pairs the child phase fell 5.72 → 1.40 ms and first result
  51.73 / 90.60 → 47.81 / 66.36. Earlier AOT p95 regression did not
  repeat across four fresh projects.
- [Fresh Jitter median checkpoint](compile-time-log.md#fresh-jitter-median-checkpoint).
  Across 700 release 10K edits, 28.92 / 52.19 ms fresh, 6.67 / 14.01
  warm over 30 edits. Initialization 10.00 / 15.06. Three independent
  100-edit repeats met 30 ms at median. The prior binary also met the
  median in the paired run. M31's gap to warm remains open at 22.25 ms.
