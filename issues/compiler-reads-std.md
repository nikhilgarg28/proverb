# The compiler reads the prelude from `std`

- **Kind:** task
- **Status:** open
- **Rules:** `mod.prelude`, `mod.std`, `mod.std.builtin`, `mod.std.pending`

## Goal

Name resolution takes the names usable with no import from the standard
library's source, by the table of `mod.prelude`, and not from the
provisional list in `compiler/crates/resolve/src/names.rs`. The compiler
loads `std` itself, so that it knows which package is the standard
library.

## Required behavior

- Every package is resolved against `std`'s declarations. A name of the
  `mod.prelude` table needs no import; every other name of `std` needs
  one.
- A package other than the one the compiler loads as `std` is not named
  `std` (`mod.std`).
- A body written `{ .. }` is an error outside `std` (`mod.std.pending`).
- The rejected litmus programs the compiler accepts today for want of
  this are rejected for their stated reason:
  - `mod-std/package-named-std.reject`, accepted by the core;
  - `mod-std/body-to-come-outside-std.reject`, accepted by the front end;
  - `mod-prelude/memory-primitive-needs-import.reject`, accepted by the
    front end, because `PointsTo` is on the provisional list.
- Litmus programs that use a name of `std` outside the table import it.

## Out of scope

Bodies for the standard library's functions, and declarations `std` does
not have yet beyond those the litmus programs need.

## Verification

The three programs above rejected, with their codes in the litmus
records. `cargo xtask check` with no litmus program depending on the
provisional list, and the list removed.

## Log

### 2026-11-30, PR #16

Raised when elaboration's litmus record showed the three programs above
not rejected: the resolver's prelude is still a provisional list that
includes memory primitives, and the compiler does not load `std`, so it
cannot tell the standard library from another package named `std`.

### 2026-11-30, the compiler reads the prelude from `std`

The compiler now loads `std` with every program, takes the prelude from
the table of `mod.prelude`, and checks `mod.std` (P0110) and
`mod.std.pending` (P0111). The three programs above are rejected for their
stated reasons, and the litmus programs import the names they use from
outside the prelude.

What is left is the provisional list, now `PLANNED`: the names the design
places in a module of `std` whose source does not declare them yet. Each
goes when its module is written; the list is gone when they all have.
