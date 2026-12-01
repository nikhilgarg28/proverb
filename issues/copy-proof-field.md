# A proof field is duplicable

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #17, correcting the proof-field regression exposed by review
- **Rules:** `logic.prop`, `types.class.copy`

## Defect

The source checker grouped proof fields with permissions and rejected a
Copy struct containing a proof. `logic.prop` permits proofs to be duplicated
freely, and the types chapter already shows Copy structs with proof fields.
This caused the corrected extern logical-field example to fail for a second,
unrelated reason. Preserve that distinction in source field metadata and
class checking; permissions remain non-Copy.

## Verification

An ordinary Copy struct with a proof field passes source type checking.
The same declaration with extern is rejected solely by P0222 for its
logical field. Disabling the extern logical-field gate must admit that
source declaration, so the example tests the intended rule in isolation.
A separate regression keeps permission fields non-Copy. The current Lean
frontend reference does not implement P0215 class checking, so its agreement
is not evidence for this correction; the dedicated Rust tests cover it. Follow-up work is tracked in
[lean-logical-copy-classes](lean-logical-copy-classes.md).

## Log

### 2026-12-01, owner review of PR #24

The owner requested an explicitly extern Copy struct containing a proof
as the logical-field example. Running it exposed the unrelated P0215 error;
the correction follows the existing proof-duplication rule.
