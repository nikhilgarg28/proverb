# Loading an atomic link with `Relaxed` is a compile error

- **Aliases:** —
- **Date (UTC):** 2026-12-31 07:47Z
- **Rules or area:** `cell.right.step`, `std.cell.atomic` (proposed)
- **Source:** the owner, on the decision card "Make it a compile error to load a link between nodes with `Relaxed`?": "Yes, links need `Acquire`". Counters and flags still take `Relaxed`. The other option was a `Relaxed` load that gives a weaker value, which can only be compared
- **Serves:** —
- **Recorded in:** RFC 0217 (a draft; its acceptance is a separate decision), `issues/cells.md`
- **Audit:** —
