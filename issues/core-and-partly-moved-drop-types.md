# Core lets a value with a `drop` end without it, once a field is moved out

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `core.check.end`, `core.check.return`, `values.open.owned`

## Question

`values.open.owned` says that a value whose type implements `Drop` must be
whole when it goes out of scope. The compiler did not check it, so moving
one field out silently skipped the value's `drop`. Elaboration now rejects
such a program (P0304).

Core and its Lean model still accept the program elaboration used to
produce: open the value, move the field out, end the other fields one by
one, end the local. Should they reject it too?

- **A: Core rejects it.** An open place whose type implements `Drop` could
  end only inside that type's own `drop` (`core.check.drop-def`). Core
  already refuses to end such a value while it is whole, so the two cases
  would agree, and a mistake in elaboration could not skip a `drop`. It
  changes one condition of `Discardable` in the Lean model and one in the
  checker.
- **B: Core stays as it is.** Core never drops, and which drops run is
  elaboration's to say. Then `values.open.owned` is checked in one place
  only.

Recommended: A, Lean model first.

## Log

### 2026-12-23

Found while hardening `try` blocks. The elaboration fix is on
`claude/drop-needs-whole`.
