# Every TotalOrder supplies le_decidable

- **Aliases:** —
- **Date (UTC):** 2026-12-28
- **Rules or area:** `gen.std.logical`, `gen.std.tuple-impl`
- **Source:** the owner in the Lean grounding thread for PR #933, “Keep the proof on TotalOrder and settle the open decision.”
- **Serves:** —
- **Recorded in:** [RFC 0179](../rfcs/0179-comparison-cases-on-total-order.md), [chapter 7](../../spec/07-generics.md), [issue logical-order-cases](../../issues/logical-order-cases.md)
- **Audit:** Consistent with [checked laws as members](equivalence-laws-as-members.md). Existing tuple implementations already use this proof.
