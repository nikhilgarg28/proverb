# RFC 0114: Core does not end a value whose `drop` was skipped

- **Status:** accepted
- **Issue:** issues/core-end-text-for-drop-types.md
- **Supersedes:** none

## Summary

Three Core rules are brought in line with what the owner decided and with
what the Lean model and the checker do:

1. A value whose type implements `Drop` cannot end, or be left at a `return`,
   with a field moved out of it (`core.check.end`, `core.check.drop-def`).
2. A `return` accepts the same open locals as `end` does
   (`core.check.return`).

No source program changes meaning. The source rule for the first,
`values.open.owned`, already says it. Nothing is left to build.

## What authorizes it

- **Part 1** is the owner's C8 decision of 2026-12-01
  ([core-open-struct-with-plain-fields](../../issues/core-open-struct-with-plain-fields.md)):
  once an open struct's fields are taken care of, "the enclosing type's `Drop`
  requirements still apply". The model and the checker have it since PR #466.
- **Part 2** is reading 10 in
  [core-relations-readings](../../issues/core-relations-readings.md), where the
  owner decided on 2026-12-09 that the model's reading stands.

## Motivation

```proverb-loose
struct Name { len: u32 }
struct File { name: Name, fd: u32 }
impl Drop for File { fn drop(&mut self) { } }   // closes `fd`

fn name(f: File) -> Name { f.name }             // P0304: `f` is not closed
```

Elaboration refuses this program. Before PR #454 it did not: it moved `name`
out and returned with `f` still open, so the file was never closed. The
checker accepted that, because it asks at a `return` what it asks at an
`end`, and `end` allowed any open place whose remaining fields are plain or
moved-out. With part 1, the checker catches such a mistake in elaboration.

## Design

**Part 1.** An open place whose type implements `Drop` does not end. It has
to be made whole, and then dropped or moved out. This holds for a local and
for any open place inside it, at `end` and at `return`. The condition looks
at the type and at whether the place is open, not at how it came to be open.
So it also refuses a place that was opened before it was ever filled, though
no `drop` was skipped there.

The `self` of a `drop` is different. It is never ended, and at a `return` its
fields are what is left to drop. `core.check.drop-def` says what is needed
there, and this RFC does not change that.

**Part 2.** `core.check.return` said that a local must be "moved-out or
plain". `core.check.end` also accepts an open place whose obligation was
consumed and whose fields are plain or moved-out. `return` now refers to
`end`, so a function may take a struct without a `drop` apart, move one field
out and return with the plain rest still there.

Elaboration refuses the rejected examples under [Rules](#rules) before Core
sees them. These Core programs in `litmus-chapter13/` reach the rules
themselves. Each name starts with `drops-a-`:

| Program | Shows |
|---|---|
| `type-with-a-drop-implementation-ended-without-a-field.reject` | part 1 at `end` |
| `field-moved-out-of-a-type-with-a-drop-implementation.reject` | part 1 at `return` |
| `field-moved-out-of-a-value-inside-another.reject` | part 1 for a place inside the local |
| `field-moved-out-of-a-type-with-no-drop-implementation.accept` | part 2 |

`clear p` has the same condition in the model and the checker. The chapter has
no rule for `clear` yet (CORE-7 in
[consistency-audit](../../issues/consistency-audit.md)).

## Rules

| Rule | Examples |
|---|---|
| `core.check.end` | `litmus/values-open/drop-type-made-whole.accept.prvb`, `litmus/values-fresh-field/drop-type.reject.prvb` |
| `core.check.return` | `litmus/values-open/drop-type-made-whole.accept.prvb`, `litmus/values-open/drop-type-field-moved.reject.prvb` |

## Reworded rules

| Rule |
|---|
| `core.check.drop-def` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None in source programs. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | None. A source program gets P0304 from elaboration. |
| Trust model and Lean model | For structs, the checker no longer relies on elaboration to run the `drop` of a value that lost a field. For enums it still does; see below. |

## Alternatives

- **Leave part 1 to elaboration**, since Core never drops on its own. Then
  `values.open.owned` is checked in one place only, and the mistake above goes
  unnoticed.
- **Require "moved-out or plain" at both `end` and `return`.** Every plain
  field left in an opened struct would then need a statement of its own.

## Prior art

Rust refuses to move a field out of a type that implements `Drop`
([E0509](https://doc.rust-lang.org/error_codes/E0509.html)).

## Unresolved questions

Neither blocks this RFC:

- Core allows a `Drop` implementation for an enum, and a `case` that takes the
  payload out skips it. Elaboration refuses to declare one, so no source
  program gets there
  ([core-case-on-enum-with-drop](../../issues/core-case-on-enum-with-drop.md)).
- Which cleanup may remain when a `drop` returns
  ([drop-final-state](../../issues/drop-final-state.md)).
