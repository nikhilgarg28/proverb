# On macOS, Jitter's runs share code through a memory object of the kernel, `proverb run` gets a copy, and each run ends itself

- **Aliases:** —
- **Date (UTC):** 2026-12-30 16:22Z
- **Rules or area:** Jitter, development builds
- **Source:** Nikhil, in the project thread "Support ARM natively in Proverb": "everything looks good", after the thread asked for a decision on the design that PR #1063 and PR #1064 describe. Development builds on Apple silicon run in memory by default, as on Linux. On ARM each run keeps its own list of where functions are
- **Serves:** —
- **Recorded in:** PR #1062, PR #1063, PR #1064
- **Audit:** —
