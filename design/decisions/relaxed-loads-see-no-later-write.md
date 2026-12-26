# A `Relaxed` load never sees a write that comes later, at the price of a branch after it on ARM

- **Aliases:** —
- **Date (UTC):** 2026-12-26 09:58Z
- **Rules or area:** `mach.thread`, `asm.instr.atomic`
- **Source:** the owner, choosing "Yes, rule it out" on the card "Stop a `Relaxed` load from seeing a write that happens later?" in the thread that builds concurrency
- **Serves:** the theorem that checked threads never race holds on every CPU
- **Recorded in:** RFC 0163, [relaxed-loads-and-later-writes](../../issues/relaxed-loads-and-later-writes.md)
- **Audit:** —
