# Core lets a `case` skip the `drop` of an enum

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the build of RFC 0049
- **Blocks:** a `Drop` implementation for an enum
- **Rules:** `core.check.case`, `core.check.end`, `values.open.owned`

## Question

A `case` that consumes an enum and binds its payload takes the value apart.
If the enum has a `drop`, that `drop` never runs. Core's checker accepts such
a program, and the Lean model has no condition against it.

No source program gets there: elaboration refuses a `Drop` implementation for
an enum. So this is a hole in what Core checks, not in what compiles today.

Recommended: a consuming `case` asks that the type does not implement `Drop`,
in the Lean model first. RFC 0114 has the same condition for `end` and
`return` of a struct.

## Log

### 2026-12-23

Found in the review of RFC 0114.

### 2026-12-26

Closed by the build of RFC 0049. Core and the Lean model refuse a `case` that
takes apart an enum whose own `drop` applies to it, except that `drop`'s own
`self` (`core.check.case` as revised in
[chapter 49](../spec/49-proposed-drop-contracts.md)). An enum may implement
`Drop` now.
