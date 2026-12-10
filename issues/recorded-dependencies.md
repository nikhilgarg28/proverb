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
- **R4. Entries per identity.** Up to four entries per identity, least
  recently used replaced (recommended); or one entry, which makes dev and
  test builds overwrite each other when a test-only implementation meets
  a trait that many bodies use.

## Log

### 2026-12-10, RFC 0056

Raised from the configuration-keys work of RFC 0050 (issue
`configuration-in-every-key.md`, carried on the RFC 0050 branch). Step 1
(shared, configuration-free item stores) is built on the build branch of
pull request #135. The owner chose a small RFC for recorded dependencies
alone, split from the draft RFC 0013.

### 2026-12-10, adversarial review

A fresh-session review read the RFC against the build-branch code and
the draft RFC 0013. It reported 14 findings. All are answered in the RFC:

1. Content key without identity let identical bodies in different impls
   share a result: results are now filed by identity; content hash and
   dependencies only validate.
2. `test_build` and entry needs named the shared directory, and archives
   used module indices: both leave the directory key; archives addressed
   by module identity.
3. Module signatures and std bodies were not per-module keyed: module
   signatures are now a stage; std keyed by its digest.
4. Missing dependencies (`impl_equalities`, supertrait and `where`
   closures, per-type impl sets, field closures, derived whole-program
   sets, coherence, std and lang items, class evidence): rows added.
5. Build-wide memos hid dependencies: memos replay their dependencies.
6. Method record depended on scope: trait imports are the body's own
   content; the record covers inherent members only.
7. Identity collisions and embedded indices: full heads, ordinal counted
   before `cfg` selection, every embedded reference stored by identity.
8. Core memo identity and inputs: identity-based Core names; full input
   list stated.
9. Proof cache omitted: added as a stage, with unfold access.
10. Position-dependent payloads and trust provenance: relative positions,
    re-anchored and validated on load.
11. One entry per key would thrash: R4.
12. Enforcement: accessor-only tables, identity order, canonical
    comparison, generator requirements stated.
13. Measures: callgrind on `xtask bench-one`, concrete reuse counts, hit
    cost bound, 5% cold bound; target-facts row dropped.
14. Process: owner request and authorization stated; Rules is a `None:`
    line; dependency on #135 stated; error bodies not stored; warnings
    audit.

Review limits: the reviewer ran no checks and did not read RFCs 0044 and
0045, whose founded and finite checks read derived sets (covered by the
"derived set" row).
