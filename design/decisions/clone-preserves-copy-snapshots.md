# Clone preserves the snapshot whenever Self is Copy

- **Aliases:** —
- **Date (UTC):** 2026-12-28
- **Rules or area:** `gen.std`, `types.class.copy`
- **Source:** Owner in the standard library borrow thread, “Yeah let's do the stronger snapshot guarantee whenever Self: Copy. I don't think we need ExactClone for now.”
- **Serves:** —
- **Recorded in:** [Clone contract decision](../../issues/clone-copy-contract.md)
- **Audit:** This strengthens the model-only guarantee in chapter 7. The [relation decision](clone-relation.md) settles the mechanism under RFC 0183.
