# Exit criteria for the Chapter 13 pipeline

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #273, evidence below through 242f2e0f8

## Scope and stopping rule

Freeze the source corpus at main a5d717385 plus the regression tests on
PR #273. Use a release Linux build with LLVM 19, the Jitter feature and
the matching sysroot. Record the commit and test results for each row.
Close a row as soon as all its checks pass. Reopen it only for a
reproducible violation of that row. New RFC implementation, additional
optimizations and later additions to main go to separate work. Integration
conflicts and wrong results in supported programs remain release blockers.
Keep the [migration ledger](chapter13-migration-expectations.md) and
[measurements](compile-time-log.md) with the evidence.

## Gates

- [x] **M1 — one compiler.** No legacy source path. The driver
  chapter13_rejections and chapter13_runs suites, testkit chapter13_regressions
  and litmus_marks, resolver and typer litmus records and typed coverage
  pass. Zero new losses against recorded main successes. Record new
  unsupported RFC 0084 examples separately. Lean types comparison reports
  zero disagreements at both pointer widths. Test parenthesized proof
  inputs, results, annotations and mismatches. No decided litmus changes.
- [x] **M2 — identity and dispatch.** All proverb-work tests pass. The
  identity and worker-count tests preserve keys, diagnostics and order.
  A typed caller can promote a distant job before 100 intervening jobs.
  Filtered live sessions prioritize both roots and their direct helper,
  leave its leaf ordinary and build no identity index on unchanged replay.
- [x] **M3 — declaration handoff.** A test observes a changed runtime
  function with a direct call elaborated before an unrelated typed export
  finishes. Its callee request reaches scheduling before local elaboration.
  A changed header invalidates provisional work. An unrelated invalid
  function prevents publication. Serial and parallel products agree.
  Retain barriers for complete namespace validation and admission.
- [x] **M4 — verified reuse.** A warm no-op checks zero unchanged client
  bodies. A body-only leaf edit preserves the caller check. Signature,
  selected implementation, unfolding and configuration changes invalidate
  affected readers. A fresh process reuses persistent typing and proof
  work with validated inputs. An invalid edit cannot execute or replace
  the last good revision. Run 70 mixed edits at 18 functions with
  --verify-incremental in AOT and Jitter with zero mismatches.
- [x] **M5 — independent instances.** For a leaf edit in a fixed call
  chain, lower just the changed client instance and retain unchanged
  callers. Request and emit a single instance without compiling siblings.
  Exercise generic dispatch, callback, data, adapter, drop and ABI changes.
  Compare incremental IR and published interfaces with fresh builds.
  A caller whose ABI and dependencies match retains its native object.
- [x] **M6 — demand execution.** All Jitter crate and driver chapter13_jitter_
  and chapter13_live_ tests pass. Demonstrate native hit, packed IR hit
  after native miss and double miss through the shared store. A filtered
  test skips native compilation of untaken callbacks. Test promotion,
  isolation after trap and timeout, and matching AOT results. Rejected
  revisions execute no guest code. Keep the KV interface storage-neutral.

## Final measurement and handoff

Run the same leaf edit with 100, 1,000 and 10,000 functions, two workers,
both modes, one cold and ten warm requests per size. Publish median and
p95 report times, peak memory and recomputed body and instance counts.
The number of rechecked and relowered client bodies for this edit must
stay constant with size. Investigate any repeatable regression over 5%
against the paired baseline per repository policy. Report remaining
whole-program costs. 100,000 functions is a follow-up capacity experiment.
Record CI and local limitations in the draft PR. No merge.

## M7 — live declaration reuse

The workload is a same-width leaf value edit in one selected source file.
The exit criteria are independent of the number of unrelated functions.

- Run `python3 perf/scale.py /path/to/proverb` with 100, 1,000 and 10,000
  functions, ten warm edits after cold start, both AOT and Jitter. Require
  the edited result every time. Both targets must reuse resolution and
  declaration tables, with exactly one typed export, elaboration, body
  check and erasure recomputed in each target on every edit.
- A change to names, headers or positions must safely fall back. Invalid
  edits outside the selected test must prevent execution. Run the live
  driver tests and 70 mixed edits per mode against fresh checking.
- Compare with the merged M1–M6 compiler in alternating order. Require
  lower median report latency at 10,000 functions in both modes. Record
  cold start, warm median, p95 and peak RSS at all three sizes. Investigate
  repeatable regressions above 5%.

This closes reuse of declaration tables for this class of edit. It leaves
a separate scaling problem. Fresh source selection and comparison,
per-body validation, whole-target admission and runtime publication
still visit unchanged data. This gate makes no constant-time claim.

## M8–M13 — live revisions

Count work as well as misses. Use the M7 workload, both targets, both
execution modes, and compare against 7e2396439. The sparse path is
deliberately restricted to clean runtime functions with position-stable
literal edits. Rejecting an edit must leave a usable parent or force
ordinary checking. A cache miss is always allowed outside that workload.

- M8. A point update shares untouched pages. Compare against a dense
  model and test forks, page boundaries and different frozen prefixes.
  Parent identity must distinguish a missed revision from the last
  successful producer output.
- M9. Visit exactly one typed job per target per edit, including after
  reverting to previously cached source. Invalidate on changed binding,
  dependency or exported summary.
- M10. Visit and materialize one elaborated function per target per
  edit. Retain the origins and order of unchanged functions. Check both
  jobs when two bodies change.
- M11. Core independently detects changed rows. One ordinary body job
  per target per edit. Compare acceptance, rejection and recovery with
  fresh checking. Check the Lean preservation lemma under equality of
  observed inputs. Rust must establish those conditions independently.
- M12. Reparse one top-level function, including changes in length.
  Require exact agreement of encoded syntax with a fresh parse and test
  malformed input, comments, changed headers and multi-item edits.
  The fixed-width integer benchmark must reuse root selection twice.
  The width-change test must refresh absolute positions, revalidate
  node-based exports and execute the current value after growth,
  contraction and reversion. Full source-delta support still needs
  explicit ranges and relative positions through selection, resolution
  and diagnostics.
- M13. Share raw syntax across test and production, keeping distinct
  configuration and acceptance. Preserve checked generic growth and
  declaration locations on eligible edits. Require a single erasure per
  target and correct execution. The fixed-width benchmark must retain
  interface preparation, source bridge indices and the scheduling index.
  Configuration and package boundary changes must invalidate affected
  results. Remaining work includes sharing semantic
  results across compatible configurations and bounding end-to-end
  publication and runner preparation independent of unrelated functions.

Run `perf/scale.py` to enforce M9–M13 fixed-width work counts. The counts exclude
comparisons inside a changed page, file reads, configuration selection,
metadata collection, scheduling, publication and runner preparation.
Keep reporting cold time, warm median and p95, and memory at all sizes.
These checks alone cannot establish constant edit latency.

## Log

- Fixed the acceptance boundary for each milestone at main a5d717385.
- Integrated main a5d717385 through b59da6f26. The only additions to
  single-file gaps are the 15 positives newly introduced under
  gen-equiv-laws and gen-exact-equiv. The 13 new negative marks include
  one exact diagnostic and twelve stops or other diagnostics. None was
  accepted. Resolution and typing gained only entries in those two
  directories. Typed coverage gained six emitted trees and two
  unsupported unrestricted logical parameters. Keep these RFC 0084
  implementation gaps separate from legacy retirement.
- dbcf914aa passed 98 Chapter 13 regression tests, including M1-960
  and M1-961. The Lean reference built with all 107 jobs successful.
  The 27 scheduler tests passed on the same compiler sources.
- M2 closed on 9d2a98758. All 27 proverb-work and 54 types tests
  passed, including private item identity across file and worker order,
  thread-count equivalence and the 100-intervening-job pull. Both
  chapter13_live_eager_requests_check_edits_and_recover and
  chapter13_live_jitter_requests_check_edits_and_recover passed. The
  filtered path checks exactly three erasure pulls and no lookup index
  on warm replay. Scheduling refinements remain optional.
- M1 closed on 9d2a98758. All 8 rejection, 29 runtime, 98 regression,
  5 mark, 13 resolution, 54 type and 6 typed tests passed. Lean compared
  2,390 programs at each width with zero disagreements (133,503 types
  per width, 1,308 errors at 32 bits and 1,307 at 64). The comparison
  covers the reference's represented rules only.
- M3 closed on bfaff16b6. All six live elaboration tests passed,
  including edited_caller_pulls_its_callee_and_lowers_before_unrelated_export.
  The fixed driver suite on 9d2a98758 passed 75 build commands including
  header and position changes, invalid unselected code and current
  contracts. The scheduler and type suites cover worker-count agreement.
- M4 closed on 9d2a98758. Five warm tests and the driver KV and live
  regressions passed. Both modes rechecked zero bodies on both unchanged
  requests and one per target for all three edits in a 134-function
  chain. Both completed 70 mixed edits at 18 functions under
  --verify-incremental with no divergence. Opened equations, selected
  methods, changed signatures, invalid revisions and restart reuse have
  dedicated driver regressions.
- M5 closed on 30746f398. The 16 erasure unit, 25 erasure integration
  and 28 codegen tests cover request by generic edge without collection,
  lowering one leaf, sharing an adapter, reordering roots, changing
  layouts, ABI, static data and packed units. The 134-function chain
  retained 132 production and 134 test body checks per edit. The
  driver confirmed one native rebuild for the edited leaf, unchanged
  callback and dispatcher objects and replace-before-drop order.
- M6 closed on 30746f398. All 31 live and Jitter driver checks passed,
  including native hits without IR reads, packed hits across codegen
  profiles, cold compilation, an untaken callback and failed admission
  before launch. All 28 standalone workspace and store tests with LMDB
  and all 23 spike integration tests passed. The latter include exact
  object promotion, child state isolation, timeout and trap recovery.
  The Gravel probe is independent of this gate.

### Integration check

Integrated main through 92df34365. The release runs on the compiler
sources at 30746f398 passed 460 tests across the selected suites.
They comprise 165 Core, admission, erasure and codegen tests, 214
runtime, rejection, resolution, typing, mark and regression tests,
and 81 focused driver tests. Seven additional mixed edits per mode
matched fresh builds. The latest full Lean types comparison and
70-edit workload remain those on the frozen corpus above. No decided
litmus changes relative to the integrated parent.

The [scaling runs](compile-time-log.md#frozen-pipeline-gate-at-9d2a98758)
passed on both builds. Current scheduling still admits complete revisions
before execution and discovers a runtime closure before demand packing.
Future work on removing global scans, late materialization and tail
latency has separate performance objectives.
