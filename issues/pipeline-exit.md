# Exit criteria for the Chapter 13 pipeline

- **Kind:** task
- **Status:** open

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

- [ ] **M1 — one compiler.** No legacy source path. The driver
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
- [ ] **M3 — declaration handoff.** A test observes a changed runtime
  function with a direct call elaborated before an unrelated typed export
  finishes. Its callee request reaches scheduling before local elaboration.
  A changed header invalidates provisional work. An unrelated invalid
  function prevents publication. Serial and parallel products agree.
  Retain barriers for complete namespace validation and admission.
- [ ] **M4 — verified reuse.** A warm no-op checks zero unchanged client
  bodies. A body-only leaf edit preserves the caller check. Signature,
  selected implementation, unfolding and configuration changes invalidate
  affected readers. A fresh process reuses persistent typing and proof
  work with validated inputs. An invalid edit cannot execute or replace
  the last good revision. Run 70 mixed edits at 18 functions with
  --verify-incremental in AOT and Jitter with zero mismatches.
- [ ] **M5 — independent instances.** For a leaf edit in a fixed call
  chain, lower just the changed client instance and retain unchanged
  callers. Request and emit a single instance without compiling siblings.
  Exercise generic dispatch, callback, data, adapter, drop and ABI changes.
  Compare incremental IR and published interfaces with fresh builds.
  A caller whose ABI and dependencies match retains its native object.
- [ ] **M6 — demand execution.** All Jitter crate and driver chapter13_jitter_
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
