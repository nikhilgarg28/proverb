# Nothing inside the block of a lock can wait or take another lock, because the block keeps `Suspend` borrowed

- **Aliases:** —
- **Date (UTC):** 2026-12-26 00:16Z
- **Rules or area:** `std.lock.block` (proposed)
- **Source:** the owner, in the project thread "Design concurrency for Proverb"
- **Serves:** —
- **Recorded in:** RFC 0134 (proposed)
- **Audit:** —
