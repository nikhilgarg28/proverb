# Should logical equivalence carry a separate exactness guarantee?

- **Kind:** decision
- **Status:** open
- **Blocks:** adoption of RFC 0075
- **Rules:** `gen.std.exact-equiv`, `gen.std.logical`, `logic.eq.equiv`

## A1. Exactness

Recommend [RFC 0075](../design/rfcs/0075-exact-equivalence.md). Keep
`Equiv` available to relations comparing a subset of fields. Require
`ExactEquiv` to recover sameness from equivalence in generic proofs.
Alternatively, require callers to pass this implication separately.

## Log

### 2026-12-13

Drafted for review. No decision recorded.
