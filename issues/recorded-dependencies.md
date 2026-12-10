# Recorded dependencies for item caches

- **Kind:** decision
- **Status:** open
- **Blocks:** reuse of typed bodies, lowered bodies and core memos across test builds, feature changes and unrelated edits (RFC 0056)

## Question

Should the per-item caches key each item by what it consulted, as RFC 0056
proposes? Three choices inside it:

- **R1. Identities.** Path-based identities only (recommended); or also
  RFC 0013's rename inheritance through content keys.
- **R2. Granularity of trait and method lookups.** One revision per trait
  and per type head (recommended); or per (type, method name) and per impl
  candidate.
- **R3. Gates.** `--verify-incremental` plus a randomized edit test in CI
  before any stage switches over (recommended); or the randomized test
  alone.

## Log

### 2026-12-10, RFC 0056

Raised from the configuration-keys work of RFC 0050 (issue
`configuration-in-every-key.md`, carried on the RFC 0050 branch). Step 1
(shared, configuration-free item stores) is built on the build branch of
pull request #135. The owner chose a small RFC for recorded dependencies
alone, split from the draft RFC 0013.
