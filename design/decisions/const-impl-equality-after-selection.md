# Allow repeated const parameters in implementation heads and check equality after selection

- **Aliases:** —
- **Date (UTC):** 2026-12-28
- **Rules or area:** `gen.impl.const`, `gen.impl.coherence`, `types.arg.const.same`
- **Source:** the owner in the Lean grounding thread for PR #933, “Allow both spellings. Require bare parameters, check repeated values after selection, and keep fixed literals forbidden.”
- **Serves:** —
- **Recorded in:** issue const-head-aliases, RFC 0184
- **Audit:** Revises the once-only restriction of [RFC 0138](rfc-0138-accepted.md). The rule still excludes fixed arguments from implementation heads.
