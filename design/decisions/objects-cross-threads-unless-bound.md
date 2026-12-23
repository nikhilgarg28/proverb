# Different Proverb objects may be used on two threads at the same time, unless their type is bound to its thread; the compiler works out which types are, and a foreign type is unless its declaration claims otherwise

- **Aliases:** —
- **Date (UTC):** 2026-12-23 18:09Z
- **Rules or area:** ch11 trust and C, `foreign.thread`, `foreign.caller`, `foreign.frame`
- **Source:** project thread "Migrate large C++ codebases gradually" (card, choice I10 of RFC 0115)
- **Serves:** —
- **Recorded in:** RFC 0115 (proposed), issue `foreign-boundary`
- **Audit:** —
