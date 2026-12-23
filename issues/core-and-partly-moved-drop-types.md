# Core lets a value with a `drop` end without it, once a field is moved out

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C8 decision in the core-semantics review on 2026-12-01, applied in the build of 2026-12-23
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

### 2026-12-23, built as A

The owner's C8 decision
([core-open-struct-with-plain-fields](core-open-struct-with-plain-fields.md))
already covers it: once an open struct's fields are taken care of, "the
enclosing type's `Drop` requirements still apply". Core had only the part
about `!Discard`. It now has the other: an open place whose type implements
`Drop` is not `Discardable`, in the Lean model (`Rules.lean`, `Exec.lean`)
and in the checker. `end`, `return` and `clear` all ask for that. The
`self` of a `drop` ends under its own rule, `core.check.drop-def`, which is
unchanged.

The text of `core.check.end` and `core.check.return` does not say this yet.

Enums are left out. Taking a payload out of an enum that has a `drop`, with
a `case` that consumes it, would skip the `drop` in the same way. No program
gets there today: elaboration refuses a `Drop` implementation for an enum,
since Core has no way to drop the payloads of its `self`. The build that
adds one should give `case` the same condition.
