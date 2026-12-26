# The wait below all others needs `&Deadlock` beside `&mut Suspend`, so a lock written outside std shows it; a C function that may wait lists `&mut Suspend`

- **Aliases:** —
- **Date (UTC):** 2026-12-26 00:18Z
- **Rules or area:** `suspend.primitive`, `suspend.foreign` (proposed)
- **Source:** the owner, in the project thread "Design concurrency for Proverb"
- **Serves:** —
- **Recorded in:** RFC 0150 (proposed)
- **Audit:** —
