# Align the Chapter 13 migration fixtures with the recorded decisions

- **Kind:** task
- **Status:** open
- **Blocks:** removing the two exceptions from the source acceptance gate
- **Rules:** `logic.facts.loop-exit`, `ops.loop.gives`, `values.match.move`, `values.open.join`, `core.check.case`

## Goal

Reconcile two decided examples with the later owner decisions in a
design PR. Keep the build gate explicit about the discrepancy until the
owner authorizes the fixture changes.

## Owner review ledger

Keep one row per disagreement over accepted programs, proof obligations,
diagnostic meaning or test changes. Record the implementation even when it
disagrees with the intended rule. A passing suite does not close a decision.
The [retirement log](retire-pre-chapter13.md) tracks implementation coverage
separately. Add new rows here and append dated changes to the log.

| ID | Review item | What PR #242 does | Remaining review |
|---|---|---|---|
| M1-01 | [Owned Alive](alive-linearity.md). The old std declaration permitted discard despite P0311 and the legacy rejection. | 2dcacfd2 declares Alive linear and uses the general P0311 diagnostic. Three tests transfer through required trait methods. | **Decided.** Verify the new exit tests, audit consumers and align the chapter 10 listing separately. |
| M1-02 | [Loop exits](#loop-exits). Chapter 5 and the later owner decision differ. | 5fb511b0 supplies the negated scalar condition after a loop with no targeting break or else. This accepts the single-file example and conflicts with the later decision. | **Open alignment.** Check the package rejection and reconcile the rule and both examples. |
| M1-03 | [Generic enum match](#matching-a-generic-enum). A decided rejection predates the move decision. | dcd36a2d consumes all arms. The driver explicitly expects acceptance and tests P0310 on subsequent use. | Align the example in design. Check exact payload drop counts. |
| M1-04 | [Permission selection](../design/rfcs/0003-fungible-contracts.md). Chapter 4 still requires uniqueness. | 5a1b894e follows chapter 18. Resolve the lifetime first, then prefer the newest available unnamed match before named matches. The old ambiguity example omits an index and still fails. | Align chapter 4 and the example's stated reason. |
| M1-05 | [Arithmetic guarantees](assurance-arithmetic.md). Two legacy positives depend on missing overflow evidence. | The driver checks P0312, line and width, then accepts each with a guarantee added in memory. The original inputs are unchanged. | Review both contracts before changing decided inputs. |
| M1-06 | Implicit opening of logical bodies in runtime tests. | 22b345b7 adds explicit proofs to four compiler fixtures with owner approval. Two related fixtures keep the selected Total operation explicit in their definitions and contracts. | Review the six fixture diffs. No implicit opening rule added. |
| M1-07 | A branch moves a value on one path. An older test expected rejection at the join. | 476bbbba follows RFC 0074, drops only the retained value and rejects a subsequent use. | Check the drop and use controls when retiring old tests. |
| M1-08 | Wrong proposition versus missing proof. | The nested proof regression expects P0200 for supplied evidence of a different proposition. Missing evidence remains P0312. | Diagnostic distinction only. |
| M1-09 | Written logical arguments were treated as inference holes. The old default-member fixture also kept the override. | Preserve the explicit index and reject a deed for another asset. Exercise an actual empty implementation as well as an override. | Verified in 36c06f3d. Both implementations erase and return 42 across all three backends. |
| M1-10 | [Constructor facts](partial-equiv-constructor-facts.md). The example supplies runtime equality without model equivalence. | 9be68ff3 adapts PartialEquiv from #254 without ExactEquiv. The driver checks P0225 on the original and accepts a temporary copy with a model derive. | **Open decision.** Require a derive or a written relation for this example. |
| M1-11 | [Borrowed patterns](borrowed-pattern-spelling.md). Chapter 31 uses an explicit star where the place rules omit it. | Retained ordinary place syntax and P0206 for dereferencing a scalar. Tried the four examples without stars in scratch files. Only the guard passed in that probe. | **Open decision.** Settle the spelling independently of slice and ownership support. |
| M1-12 | [Source prelude](pow2-source-prelude.md). Proof examples use unqualified pow2, absent from the fixed source prelude. | Left the prelude and target discovery unchanged. Explicit targets and imports in scratch copies passed 28 positives and located all 18 negatives in the expected file. | **Open decision.** Choose imports or a prelude entry and align package roots separately. |

## Loop exits

[The last entry in the loop decision](loop-exits.md) and
[chapter 40](../spec/40-proposed-loop-exits.md) require a loop to export
its facts through `gives` even when it has no `break`.
[The package rejection](../litmus-packages/loop-exits/exit-fact-dropped.reject.json)
checks that boundary. [Chapter 5](../spec/05-logic.md) and
[the single-file acceptance](../litmus/logic-facts/negated-condition-no-break.accept.prvb)
still allow the negated condition to escape implicitly.

Update chapter 5 and make the positive example export the exit fact.
Retain a rejection at the use of the missing fact. Check the reason and
location so an earlier failure cannot satisfy the rejection.

## Matching a generic enum

[The original issue](core-case-consume.md) left K2 open. The later
[owner decision](../CHANGELOG.md#moves-on-some-paths-only-owner-decisions)
and [chapter 3](../spec/03-values-and-places.md) require every arm to
consume the non-plain scrutinee if one arm moves it. The
[generic enum rejection](../litmus/core-case-consume/generic-enum-matched.reject.prvb)
still requires P0305 at that join. Both checkers accept the program.

Keep a positive case for the match. Add a negative control that tries
to use the consumed value afterwards. Verify that the program rejects
at that use and that unbound payloads are dropped exactly once. Retain
the distinct Core rule for a bare tag pattern and an empty binder list.

## Log

### 2026-12-13, PR #242

Found during comparison of the two source checkers. The migration
does not change either decided example. The later enum decision was
implemented in dcd36a2d69.

### 2026-12-14, PR #242

The [driver gate](../compiler/crates/driver/tests/chapter13_rejections.rs)
now pins both outcomes directly. A compiler-only control checks P0310
on the use after the match. The decided programs are unchanged. The
remaining work is to reconcile them in a design PR and check drop counts.

### 2026-12-14, PR #242, review ledger

Added M1-01 through M1-09. The loop row supersedes the earlier gate
description. The single-file loop example is now accepted by the general
source path. The later owner decision still needs reconciliation.

### 2026-12-14, PR #242, linked decisions

Indexed the remaining open decision issues from this PR as M1-10 through
M1-12. Replaced the empty Alive consumers in M1-01 with calls to required
trait methods. These tests no longer assume that losing an owned permission
is allowed.

### 2026-12-14, PR #242, erased member calls

M1-09 passed both wrong-asset controls and all six runtime cases. The
shared ABI originally tried to find the erased operation in a runtime
table. 36c06f3d uses the declaration to erase the call first. 40981e5c
reports the source of a cycle through a helper and an override as P0200.

### 2026-12-15, PR #242, owned permissions

M1-01 follows the recommendation to require consumption or transfer.
The new check targets the existing linear permission rule for both
runtime and erased exits. The earlier 75 passing tests predate the std
change. Verification of this change is pending.
