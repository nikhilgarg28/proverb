# Reject a written implementation of a class

- **Kind:** task
- **Status:** closed
- **Closed by:** the landing of RFC 0004
- **Rules:** `types.class.derive.compiler`

## Goal

`impl Copy for Point { }` is an error, as `types.class.derive.compiler`
says: a class is derived by the compiler and no implementation of one is
written.

## Required behavior

An implementation whose trait is `Copy`, `Discard` or `Logical` is
rejected where it is written, with an error that names the derive form.
The Lean reference for the stage that reports it reports the same.

Today the type checker accepts it and the implementation has no effect.
`litmus-packages/rust-spellings/class-implemented.reject.json` states the
intended outcome and is not yet what the compiler does.

## Out of scope

Implementations of `Drop`, which is a trait with a method.

## How it is verified

The fixture's program is rejected with its error by the compiler and by
the Lean reference, and the same type with `#[derive(Copy)]` is accepted.

## Log

### 2026-12-02, building RFC 0004

Found while building RFC 0004. The check was left out of that change
because it adds a diagnostic to a stage that has a Lean reference, and no
Lean toolchain could be installed where the change was built.

### 2026-12-02, built

Once a Lean toolchain could be installed, the check was built in the type
checker: an implementation of `Copy`, `Discard` or `Logical` is P0223,
which names the derive form. The Lean reference for typing compares only
codes it reports, P0201 and P0209, and the other class errors (P0215,
P0216) are the compiler's alone today; P0223 is the same. The fixture
`class-implemented.reject` is rejected with its error, and the case of
class errors under `compiler/crates/types/tests/ui/classes` shows it.
