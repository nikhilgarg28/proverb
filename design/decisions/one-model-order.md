# Partial and total comparisons use one model order

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `gen.std.logical`, `gen.std`, `gen.std.compare`, `logic.eq.equiv`
- **Source:** Owner approval of the six-step comparison plan in the Borrow and Clone discussion
- **Serves:** —
- **Recorded in:** [RFC 0184](../rfcs/0184-one-model-order.md) and [the decision](../../issues/one-model-order.md)
- **Audit:** Implements the order portion of [RFC 0060](../rfcs/0060-floats.md) while retaining [D78](tuple-partial-cmp-written-proofs.md). A single relation determines both results. Prove agreement generically.
