# Code that has to run on one thread borrows `Here<t>`, the right to run on thread `t`; there is no class of types such as `Send` or `Sync`, and a foreign object is tied to its thread unless its declaration says otherwise

- **Aliases:** —
- **Date (UTC):** 2026-12-23 19:18Z
- **Rules or area:** ch11 trust and C, `foreign.thread`, `foreign.thread.here`, `foreign.thread.other`, `foreign.thread.object`
- **Source:** project thread "Migrate large C++ codebases gradually" (choice I12 of RFC 0115)
- **Serves:** —
- **Recorded in:** RFC 0115 (proposed), issue `foreign-boundary`
- **Audit:** —
