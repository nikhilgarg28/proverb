# The Lean model and the compiler's core after the core revision

- **Kind:** task
- **Status:** open
- **Rules:** `core.syntax.none`, `core.check.hold`, `core.check.release`, `core.check.enter.token`, `core.check.call.part`, `core.check.element`, `core.check.fn-address`, `core.check.static`

## Goal

The Lean model of the core and the compiler's core checker implement the
core as [design/core-contents.md](../design/core-contents.md) leaves it.

## Required behavior

- The model and the compiler have no lending statement, no reference type,
  no read or write through a reference, and no `assert`, `ite` or `prove`
  form of their own. `assert` is a function of `std` with a checked body;
  a branch on a `bool` is `case`; a proof is a `let`.
- Holds: `hold` of a path and of an accessor call, `release`, `enter`, and
  the pinned token, with the litmus programs of the lifetime library
  rewritten against trusted declarations of `Lending`, `Ref`, `RefMut` and
  `Alive`.
- `&mut` of a part of a whole place, element and range places with their
  bounds, `apart`, and `len`.
- Function pointer types, function addresses and calls through pointers.
- Statics and `static mut`.
- Erasure and the C backend follow the same forms.
- Random programs exercise holds, pinned tokens and element places, with
  planted mistakes for each.

## Out of scope

Interfaces in the core (`core.check.interface`) beyond what the fragment
already has; the surface syntax for trusted declarations in `std`
([std-trusted-declarations](std-trusted-declarations.md)).

## Verification

`lake build litmus` and the litmus run; `cargo xtask diff-core --fuzz
20000`; the exported `litmus-core/` up to date; every core litmus program
about a removed form rewritten, not deleted.

## Log

### 2026-12-01, core revision

Opened with the record.
