# Complete general generic and proof implementation

- **Kind:** task
- **Status:** open
- **Blocks:** general proof-capable generic source beyond the initial checked fragment
- **Rules:** `core.check.generic-logic`, `gen.assoc`, `gen.trait.contract`, `gen.trait.default`, `logic.rewrite`, `logic.unfold.scope`, `logic.unfold.dependencies`, `logic.fn.total`, `elab.generic.identity`, `elab.dictionary`, `elab.specialize`, `perm.index-eq`

## Goal

Finish the remaining implementation described by
[core-generics-reconciliation](core-generics-reconciliation.md), following the
owner's request after PRs #44, #65 and #59 merged. Use one build PR, with a
separate commit and an updated completion record after each task. Decisions
G1–G11/G7a and the authorized explicit-unfolding refinement remain the contract.
This task does not reopen them or make pending proposals accepted.

## Ordered tasks and completion criteria

| Task | Required result | Status |
|---|---|---|
| P1: proofs after runtime statements | Checked proof bindings, `prove`, `unfold!` and rewrites after ordinary locals and calls, with exact captures and callee evidence; no entry-prefix restriction for straight-line represented code | In progress |
| P2: proof scope and control flow | Lexical proof/rewrite scopes through branches and early returns, joins, mutation and represented loops; earlier equations keep old snapshots, missing facts cannot cross paths, and unproved statements cannot be silently erased | Open |
| P3: logical models and identity | Aggregate, associated and indexed model arguments and equality transport; logical indices retain source identity and relationships while erasing at runtime | Open |
| P4: generic logical interfaces | Self-dependent interfaces, ordinary trait/member parameters, associated logical families, checked operations/laws/defaults and generic evidence composition | Open |
| P5: frontend completeness | Ordinary transparent type-alias elaboration, parameterized/indexed/cross-module associated lookup, trait-import scope, complete represented requirements and exact source signature diagnostics | Open |
| P6: ownership and resources | Generic mutable/resource contracts, lawful permission transfer, associated Copy/Discard rules, accessors/holds, memory operations, intrinsic binding identity and eligible function addresses across actual layouts | Open |
| P7: termination and totality | Declared logical recursion/measure rules, default dependency checking, complete generic/bound-cycle diagnostics, and validation of the accepted size-change/finite-instantiation criteria without a depth-limit acceptance rule | Open; unused-default declaration decision pending |
| P8: independent references and adversarial coverage | Independent Lean coverage for added frontend/elaboration behavior, exact contract/proposition comparisons, accepted/rejected source boundaries and mutations that detect weakened checks | Open; accompanies each task |
| P9: integration and release checks | Cross-package/re-export integration under accepted organization rules, body-dependency invalidation across two builds, full source-to-execution matrix, compile-time/runtime measurements and clean CI | Open; accompanies each task |

Each task may have smaller implementation commits when that makes review safer.
A task closes only when its required behavior, independent checking, rejection
tests and applicable execution tests are present. Partial support remains named
explicitly. Keep the parent reconciliation task open until the agreed milestone
is complete; a green comparison of an omitted subset cannot close a task.

## Verification

Follow the model-first workflow where core behavior changes. A compiler-only
proof plan or source-location map grants no trust: final proof terms still check
against the independently derived core obligations. Lean reference authors work
from the specification without reading their Rust counterpart.

For each affected task, run focused positive/negative tests, weaken the relevant
check and confirm rejection regressions fail, restore the check, and run the
applicable broader suites. Generic source must reach checked core and execute
under development dictionaries and release specialization through C, Cranelift
and the LLVM backend now on main. No new runtime ownership tracking, proof
storage, implicit clone, unchecked witness or trusted operation is authorized.

Record all unsupported cases and omitted comparisons. Measure changed stages
against the preceding accepted baseline on the same machine; retain sources,
binary hashes and raw results. Final validation includes workspace tests, lint,
repository/pr guards, Lean/core/kernel/frontend comparisons, backend execution,
and performance gates. Differential agreement is not a preservation theorem.

## Dependencies and exclusions

Const generics, derive generation and the later generic-recursion relaxation
investigation are excluded. This does not remove them from the language.
RFC 0003/#46/#50 owns its proposed contract/assurance machinery; #57/#58 own
proposed organization/Scope changes. Integrate accepted work without duplicating
those streams or silently adopting undecided rules. Broader unrelated numeric,
Try and standard-library API choices remain outside this task.

[unused-logical-default-recursion](unused-logical-default-recursion.md) is an
existing owner decision, not permission to invent a totality rule. Independent
work proceeds while that choice is pending. New material semantic questions
must be recorded precisely rather than hidden behind an implementation limit.

## Log

### 2026-12-04, owner requests one completion PR

The owner requested breaking down all remaining general generic/proof work,
excluding const generics and derive generation, completing the tasks one by one,
and updating one PR after each task. Created an isolated worktree based on main
7c4df1b. The prior three PRs are merged. Main now includes LLVM and the pinned
Lean subprocess fixes; they are retained rather than reimplemented. This entry
records the work plan, not completion. The unused-default decision was presented
asynchronously while P1 proceeds.
