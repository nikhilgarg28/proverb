# Distinguish logical classes in the Lean type-checking reference

- **Kind:** task
- **Status:** open
- **Blocks:** comparing logical Copy classification and P0215 with Lean
- **Rules:** `logic.prop`, `types.class.copy`, `types.class.perms`

## Goal

Teach the Lean frontend type-checking reference that propositions and proofs
are copyable, while permissions are not. Its current `Field.logical` flag
combines these cases and it does not yet implement the Rust checker's P0215
class diagnostics. The core's distinction between reusable facts and linear
permissions does not substitute for source type-class checking.

## Required behavior

- Represent enough information to distinguish propositions, proofs and
  permissions rather than treating every logical field alike.
- Accept a Copy struct containing a proof or proposition, and reject one
  containing a permission, including nested fields and transparent aliases.
- Add paired Rust/Lean regressions and include class diagnostics in
  `cargo xtask lean-compare types`. Keep extern logical-field rejection
  independent: being Copy does not make a logical field admissible at C ABI
  boundaries.
- Mutate the distinction and verify the comparisons detect it.

## Log

### 2026-12-01, owner follow-up during PR #17 review

The owner explicitly requested this TODO after the Rust proof-field fix.
That fix and its permission regression are recorded in
[copy-proof-field](copy-proof-field.md). The current frontend reference
comparison must not be reported as covering logical Copy classification.
