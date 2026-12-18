# How Proverb could run tests through Jitter

Implementation proposal based on the Proverb checkout at `acf73ea`. The new revision API and blank workers run in standalone Jitter. The Proverb driver still uses its existing AOT harness.

See also [the subsequent study of the complete 13-PR stack](studies/pipeline/report.md) and [the original probe log](Proverb-Test-Probe.log). The measurements belong to the revisions cited in each study.

## Disk-first rollout

Start with a fresh CLI process, a private local [LMDB store](STORAGE.md) shared by compiler and Jitter, and one short-lived image per prepared target. Validate inputs before using the persisted revision. Running the compiler service in process avoids requiring a watcher or background daemon. Start blank worker initialization in parallel with compiler work when feasible. Retain the same revision interface when moving to the resident design below. The standalone disk-first fixture demonstrates storage sharing. The real compiler driver still needs its adapter.

## Who starts what

Keep `proverb test` as the entry point. The driver owns the command, workspace selection, diagnostics and reporting. A local, per-workspace compiler service owns immutable revisions and embeds Jitter as a library. Both an editor and the CLI can use the same service. Forking stays in a separate single-threaded worker. A cold CLI can start the service itself. A watcher is optional and never launches tests merely because a file changed.

```text
proverb test b -- --exact
  │
  └─ compiler service
       ├─ prewarm one blank LLVM worker ────────────────────┐
       ├─ reconcile inputs, validate targets, select b      │
       └─ publish checked revision R and entry for b        │
            ├─ prefetch ready artifacts for changed code    │
            └─ ImageCache.get(R)  ◀─────────────────────────┘
                 └─ fork revision template on miss
                      └─ fork test child, invoke b's report wrapper
                           └─ on demand, fetch R's object or compile it
```

The CLI sends the working directory, target and package selectors, profile, features, compiler and std configuration, filters, execution flags, and an input snapshot or a change sequence the server can verify. Pin one revision at command admission. Reconcile against saved inputs so a delayed watcher cannot silently run an old test. If a consistent view cannot be captured, retry input capture before admission. Separate build inputs from selection and per-run settings. A changed filter usually selects a different entry in the same image. A changed feature set can change the whole graph. Include any root-dependent specialization or ABI decisions in image identity.

## Does the compiler need to run first?

A blank worker can start immediately. User code may execute only after the compiler has validated all required targets and identified the test entry for this revision. A verified unchanged revision can reuse those answers. A new command alone need not force a new parse.

| Change | Compiler work | Execution |
|---|---|---|
| First command | Load package graphs, parse, resolve, typecheck, discover, elaborate and check core | Prepare accepted roots and run selected tests |
| Same inputs, different filter | Reuse checked state and test inventory, apply filters again | Reuse an image if its prepared roots cover the selection |
| One body, same signature and test attributes | Parse changed input and revalidate affected queries and proofs. Reuse discovery when its key matches | New revision, reuse unaffected objects |
| Signature, cfg, macro output, test attributes, dependency or layout | Recompute affected declarations, graph, discovery and downstream checks as required | Invalidate every affected artifact before use |
| Proof error in an unselected test | Report the diagnostic before execution, even for an exact filter or listing | No test child, no stale green result |

Treat filesystem events as hints. The compiler determines invalidation. A body edit can affect callers through inlining, constant evaluation or proof dependencies. The benchmark's independently editable leaf is a special case.

## Where to connect the current driver

The following paths are relative to `compiler/crates/driver/src/`.

1. Keep `testing.rs::run` and `pipeline.rs::load` in charge of the separate production and test feature graphs. Validate both as the current driver does. Keep package and integration-test targets distinct. An integration target has its own checked view and runtime context.
2. Preserve `add_report_wrappers`, `discover_tests`, `discovery_key` and the existing filtering logic. The compiler already creates ordinary checked calls to private tests in their defining modules. Each discovered test has a display name, a generated bridge and an ignore bit. Resolve a selected bridge to the export in that revision. Never use an unqualified test name or a previous revision's numeric index as a native symbol. No source-level main lookup is needed.
3. Keep `testing.rs::check` and the `Loaded::checked` boundary. Publish an execution plan only after every required target succeeds. A cached native artifact is insufficient evidence of a valid program. The adapter must own the backing checked data for as long as any job needs it. The current borrowed `Checked<'_>` should stay within compiler-owned state.
4. Introduce the execution choice in `run_target`, before the AOT `build` call. For the first adapter retain `proverb_erase::erase` and `proverb_codegen::Prepared::for_roots`, including required exports, statics and runtime bindings. Keep whole-program preparation until incremental alternatives preserve the same checks. Index the resulting prepared state once. Hand Jitter the revision and selected entry IDs. Reuse the existing AOT path for release, unsupported targets, `--no-run` and comparisons. Preserve `--list` without execution.
5. Keep harness policy in the driver. Forward the package working directory, environment and stream capture to a child-specific launch context. Preserve ignored tests, ordering, JSON events, concurrency limits, timeouts and fail-fast behavior. Distinguish a reported test failure, a signal, an infrastructure failure and compiler diagnostics. Once a test starts, never retry it automatically via AOT. It may already have performed external side effects.

## How a fault reaches the compiler

For a selected bridge or a call gate, `Revision::resolve` provides a function identity and immutable input. The image holds an Arc to this revision. The host tries the native store, then the erased store. A miss sends a priority-tagged request over `ChannelCompiler` to the compiler service. A worker answers from the pinned prepared program. `Codegen::emit` runs on the bounded CPU pool, emits a relocatable object, and returns it for validation and linking. The host checks imported declarations in one batch against the same revision. An ORC Ready notification permits promotion into this revision's template. Only later forks inherit that promotion.

Separate the revision handle from persistent keys. Use stable compiler item identities and fingerprints covering the checked body, embedded dependencies, signatures, layouts, runtime bindings, target, profile, compiler, backend and calling convention. Keep old input handles alive until pending jobs finish, including cancelled requests. Avoid holding a compiler database lock across an await. The service must be able to answer a fault while tests are in flight.

Start prefetch for changed functions with validated inputs and high-probability wrappers as soon as they are ready. The watcher can do this before a CLI request. Preserve the admission barrier for execution. Batch warm requests and bound them so speculative codegen cannot occupy the entire demand budget.

## Remaining integration work

- The existing Proverb C launcher calls a no-argument wrapper returning `NumericReport { failed: u32, code: u32 }`. Jitter currently calls a unary u64 fixture. Use a typed generated ABI adapter and explicit result encoding or extend the runtime ABI. Reinterpreting a function pointer with a different signature is invalid.
- `build.rs::cranelift_objects` groups functions by module and handles statics separately. Jitter expects one PIC ELF body per function and only imports through its call gates. The backend must emit compatible symbols, relocations and ABI metadata, and support real runtime functions, data, statics and mutual calls. Preserve approved external bindings. Run guest initialization in children.
- Today's Jitter worker has no Proverb-specific output capture, working-directory or test-report protocol. Preserve the existing child boundary and observable behavior before enabling this path. Use local authenticated service endpoints and trusted private caches. Process isolation alone cannot sandbox native code.
- Start opt-in and compare identical programs against AOT across successful tests, custom Termination implementations, ignored tests, panics, failed proofs, timeouts, edits and reverts. Compare diagnostics and reports separately from execution time. Benchmark a warm cached AOT runner as well as a changed binary.

## Observations from the current driver

Run `python3 examples/proverb_test_probe.py /path/to/proverb`. The probe creates a disposable two-test package and runs seven commands against the existing driver. With the local debug binary, the unchanged run reused the frontend and test executable. Editing only unselected test a reused discovery and 13 of 14 test-target core checks. Making selected b assert false failed in its own process, and reverting passed. An out-of-bounds operation in a produced P0312 for both running and listing b with an exact filter. This is behavior evidence only. The driver did not use Jitter.

For an integrated benchmark record save, command receipt, filesystem reconciliation, checked target readiness, test selection, prepared roots, image readiness, first guest test statement, edited function entry and reported result on one clock. Report cold commands, warm unchanged commands, warm edits and watcher head starts separately. The standalone benchmark starts with a known changed file and entry and measures none of Proverb's frontend work.
