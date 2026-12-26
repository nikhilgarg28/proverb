# `Abort`, `Heap` and the other roots are not `Copy`: a new thread gets its own by `duplicate(&mut self)`, or borrows one until it is joined

- **Aliases:** —
- **Date (UTC):** 2026-12-25 21:42Z
- **Rules or area:** `perm.root.duplicate`, `thread.scoped` (proposed)
- **Source:** the owner, in the project thread "Design concurrency for Proverb"
- **Serves:** —
- **Recorded in:** RFC 0134 (proposed)
- **Audit:** —
