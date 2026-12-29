# Translate a discarded logical result in an erased charter helper

- **Kind:** task
- **Status:** open
- **Rules:** `perm.deed`, `fn.contract.return`, `fn.erase`, `ops.statement.value`

## Goal

Accept the [two-call relay](../litmus/perm-deed/deed-calls-logical-results-variant-2.accept.prvb).
The original rejection recorded P0300 at the discarded `read_proof` call.
The program returns an ordinary proof, uses a reborrow and keeps the
share and original proof available to the next call.

## Verification

Run the new positive example and the [one-call version](../litmus/perm-deed/deed-calls-logical-results.accept.prvb)
through elaboration and Core checking. Check that both mains return 42.
Update the compiler's old negative line mark for the renamed fixture in
the implementation PR. Keep rejecting a [linear result](../litmus/type-numeric/statement-linear.reject.prvb)
and a call to an [unmarked function](../litmus/perm-deed/deed-helpers-borrow-forward-variant-2.reject.prvb)
inside an erased helper. This task changes no language rule.

## Log

### 2026-12-29, example correction on PR #951

The [owner decision](charter-discarded-proof.md) separates the intended
verdict from the historical translation limit. Compiler behavior has not
been retested as part of the design change.
