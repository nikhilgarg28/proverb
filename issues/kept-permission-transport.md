# Report incomplete permission transport at the source assignment

- **Kind:** task
- **Status:** open
- **Blocks:** a source diagnostic for an incompletely transported share
- **Rules:** `logic.kept.deed`, `logic.transport`, `perm.index-eq`

## Goal

Reject the [incomplete assignment](../litmus/logic-kept/permission-index.reject.prvb)
where the programmer can fix it. The proof `same: @(a === b)` takes
`owned: Share<R, a, value>` to `Share<R, b, value>`. The declared type
`Share<R, b, other>` differs in one further argument.

## Required behavior

Check the result of the explicit transports against the whole required
type. Report P0200 at the assignment when the value index still differs.
Keep the [one-change assignment](../litmus/logic-kept/permission-index.accept.prvb)
valid. With independent proofs for both changes, applying both must work.
The move consumes the supplied share once.

## Scope

Keep Core's independent check. For ordinary structs use the written
transport steps of chapters 80 and 120. The earlier chapter 8 index
judgment for permissions does not insert extra transports here. There
are two distinct arguments in this example, so no choice about repeated
arguments is needed.

## Verification

Run the type and diagnostic litmus suites. The rejection should move to
P0200 on line 10 and its mark should become `reported`. Compare the one-
and two-proof cases in
[KeptDeedWritten](../lean/Reference/Validity/KeptDeedWritten.lean).

## Log

### 2026-12-29, PR #933

The branch's testkit reported P0907 at line 10. Core rejects a change to
two arguments with only one proof. The source checker lets it through and
the diagnostic tells the author to report a compiler bug. The expected
source mark stays P0200.
