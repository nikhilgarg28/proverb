# Code that has to run on one thread borrows `Current<t>`, the right to run on thread `t`; the values it works on may travel, and a foreign object is tied to its thread unless its declaration says otherwise

- **Aliases:** —
- **Date (UTC):** 2026-12-23 19:18Z
- **Rules or area:** ch11 trust and C, `foreign.thread`, `foreign.thread.current`, `foreign.thread.other`, `foreign.thread.object`
- **Source:** project thread "Migrate large C++ codebases gradually" (choice I12 of RFC 0115). Until 2026-12-25 08:06Z the type was called `Here<t>`
- **Serves:** —
- **Recorded in:** RFC 0115 (proposed), issue `foreign-boundary`
- **Audit:** —
