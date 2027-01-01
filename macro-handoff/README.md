# Proverb typed macros · engineering handoff

This branch is an unfinished source snapshot for continuation and review. Do not merge it directly. The owner requested functional readiness first, then one to three reviewable PRs on landed main, then Claude review and iterations before any merge. Keep performance work deferred until functionality passes.

## Starting point

The parent of the implementation snapshot is landed main at `794c39597b23f797cbb4447e0dc284b7c8a54ca2` (#1184). Use the source at this branch tip to continue. It includes the standard library trial and the uncommitted edits. The snapshot preserves file contents without reproducing all local commit history. Local checkpoint identifiers below are provenance and may not resolve on GitHub.

- Integrated checkout was `codex/macro-static-equality-1184` at `97d198334094a472a2db1b7ffab46b4b0c89032a` before the outstanding edits.
- Compiler-only sibling was `codex/macro-port-1184` at `4e99d891bced8bda84b3301bd85d0dca8653a0c6`. In a separate clean worktree, apply `macro-handoff/integrated-to-primary.patch` from the repository root if you need its working files. The two *.wip.patch files document tracked edits relative to those local checkpoints. Do not apply them on top of this branch.
- The RFC and rule snapshot is from `codex/restore-typed-macros` at `7b5a599fc37fed40550be950d885469583c9cf15`. See [RFC 0016](design-snapshot/design/rfcs/0016-macros.md), [macro specification](design-snapshot/spec/21-macros.md), [historical questions](design-snapshot/issues/macro-refresh.md) and [implementation log](macro-plan/GENERALIZATION.md). The decisions below supersede older open questions. Some historical notes refer to local experiments outside this snapshot.

## Evidence and limits

The last full replay was on the integrated checkpoint before the work in progress. **199 of 204** migrated examples met the strict criteria. Of 77 positives, 76 compiled and executed. Of 127 negatives, 124 were rejected, 123 passed the location, reason and repair checks, and 124 repairs compiled. All 535 inputs comprise 204 frozen originals, 204 migrations and 127 repairs. [Case results](macro-port/readiness/97d198334/outcomes.csv) and [summary](macro-port/readiness/97d198334/score.log) are historical.

At that checkpoint 68 driver tests and 152 standalone programs passed. The last edit run passed 18 of 28 scripts. [Ten failures](macro-port/readiness/97d198334/edits/results) need fresh runs and individual diagnosis. Process exhaustion was observed during the run. Earlier green results do not establish correctness here.

The new Structural and scalar changes passed direct Rust metadata checks of selected crates against cached dependencies and a direct Lean check of MacroDecls. The full updated compiler could not be built. No current performance claim is supported.

## Immediate tasks

1. Check `attribute-not-structural.reject` at the attached Weight value and `options-not-structural.reject` at the Opts parameter even if unused. Both require Literal and the resolved std Structural law. Check their positive repairs. The new prelude entry and checks are in resolve/src/names.rs and types/src/check.rs and check/macros.rs. Verify shadowing, imported evidence, generated impl ordering, unused parameters and changes to evidence after restart.
2. `const-param-names-generic.reject` already reported P0271 at the S in Option<S>. Its repair changes d to u32. Check the new named scalar path through items/declaring.rs, check/macros.rs, templates.rs and elab/src/macro_code/initializers.rs. Keep the subject in slot zero and hash constants by formal order. Reject positional arguments and mixing scalars with an options record. Check reordered keys, duplicates, missing and unknown names, wrong types and edits.
3. `literal-struct.accept` must generate P::count() returning 2. See [the new runtime fixture](../compiler/crates/testkit/tests/source-runs/macro-literal-struct.prvb). Implement checked read-only str.bytes() preserving address, length, borrow and snapshot. Implement bytewise equality in ordinary Proverb. Check the Literal bound on the Static<T> implementations as well as the unsized str case. Cover empty and multibyte text, equal lengths with different bytes and rejected writes.
4. `derive-impl-retired.reject` must reject the old spelling and accept the ordinary impl repair. Preserve the universal trusted Lend and LendMut implementations in std/lifetime/api.prvb. Simply dropping derive violates gen.impl.no-blanket. Inspect Reader::universal, ImplSig.derived, coherence, dispatch, typed output and invalidation. A user opt-in derive cannot cover every type. Keep the legacy path until the replacement and proof sharing are demonstrated. No extra trust or per-example recognition.
5. Finish inferred Var<Any> bindings and the explicit Clone proof. See [binding probes](macro-port/readiness/97d198334/bind835/) and [Clone experiments](macro-port/readiness/97d198334/clone/). Check scope exit, shadowing, wrong roles, field order and alias release. PartialEq transports equality while match identities are live. Clone and Structural still need an audit for repeated search. Check reusable lemmas once and validate every assembled proof in the kernel. Keep ownership, Core and per-use diagnostics intact.
6. Regenerate the decision index with `cargo xtask decisions`. Reconcile the four decision records with the RFC and spec. Preserve name-first read-only function generators and ordinary checked composition. Exercise the installed library from another package, transitive dependencies, removals, live edits, cold restart and proof failures.

## Running safely

Read AGENTS.md and use the repository toolchain. The previous Linux container had a non-reaping PID 1. Detached compiler processes exhausted process slots. Use an init that reaps or the included Linux subreaper around the entire test command. An idle timeout of zero alone does not reap orphaned children. Use a fresh build and isolated caches.

```sh
cd compiler
cargo build --locked -p proverb-driver
PROVERB_DAEMON_IDLE=0 python3 ../macro-handoff/macro-port/readiness/reap.py cargo test --locked -p proverb-driver --test macro_members -- structural_evidence_is_required_before_any_reader_runs --test-threads=1
PROVERB_DAEMON_IDLE=0 python3 ../macro-handoff/macro-port/readiness/reap.py cargo test --locked -p proverb-driver --test macro_members -- named_scalar_derives_use_formal_order_and_invalidate_on_value_changes --test-threads=1
```

The replay scripts are historical tools. Inspect [replay.sh](macro-port/readiness/replay.sh) before running. Adapt the checkout, temporary directory and driver paths to the new machine and run in a disposable results directory. Keep quote-calls/original immutable. Use capture-migration.py with migrations.json on current and repairs. The latest migration restores Structural prerequisites and the named scalar case. Retain prior results for comparison.

The historical scorer pins 123 cases and expects the previously blocked repair to remain blocked. The positive probe suite also predates the string case. Automatic approval review rejected a proposed update before the actual new diagnostics were available. Record the five independent outcomes and successful repairs first. Review the exact sites and reasons against the written rules before updating the harness. Never infer expected results from the compiler under test or weaken existing assertions. Require all 77 executions and all 127 independently verified negatives before declaring readiness.

Once functional readiness is demonstrated, reconcile with landed main, split design and implementation according to repository policy, run integration checks, and send PR links for review. Do not merge. The macro-handoff directory is supporting material for this branch only.
