# The trusted kernel checks arithmetic certificates itself, with a Lean proof of the rule

- **Aliases:** —
- **Date (UTC):** 2026-12-25 21:49Z
- **Rules or area:** `logic.hole.linear.certificate` (RFC 0147), `trusted.kernel.linear`
- **Source:** project thread "Redesign the term store for speed", decision card, 12-25 21:49Z
- **Serves:** P3
- **Recorded in:** RFC 0147
- **Audit:** new; the owner chose it over keeping proofs that the kernel checks by general reasoning. About 150 lines become trusted, and they land only with the Lean proof and the comparison of the Rust kernel with Lean's. The card said about 150 lines; the build has about 230
