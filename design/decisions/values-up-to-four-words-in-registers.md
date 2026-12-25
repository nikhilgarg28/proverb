# Between Proverb functions, values up to four words travel in registers, as arguments and as results

- **Aliases:** —
- **Date (UTC):** 2026-12-25 04:16Z
- **Rules or area:** `trust.abi.foreign`
- **Source:** project thread "Pass bigger values in registers" (2026-12-25 04:16Z), accepting RFC 0129 over a limit of three words. Functions that jump use `swifttailcc` with the same words, and ordinary calls of them go to a small function in front. Cranelift changes only if later measurements support it
- **Serves:** —
- **Recorded in:** RFC 0129 (PR #687)
- **Audit:** —
