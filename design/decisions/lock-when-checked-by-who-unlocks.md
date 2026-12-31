# Whoever frees a lock checks the conditions of those that wait in `lock_when`, and wakes one whose condition holds

- **Aliases:** —
- **Date (UTC):** 2026-12-31 23:14Z
- **Rules or area:** `std.lock.block`, `std.lock.when`
- **Source:** the owner, choosing "`lock_when`, checked by who unlocks" on the card "How should a thread wait until a value behind a `Mutex` meets a condition?" in the thread that builds concurrency
- **Serves:** —
- **Recorded in:** RFC 0231
- **Audit:** changes RFC 0134, where the woken thread checks its own condition
