# `Some`, the static trait value type (RFC 0066)

2026-12-12

- `gen.some.*` (new, chapter 23): `Some<|S: B| -> Body>` hides a type
  where a function's parameter, result or `let` type says so. A result
  hides one type per function and generic arguments; a parameter is an
  anonymous type parameter; a `let` has its own opaque type. Hiding is
  implicit, there is no constructor, and a `Some` has no run-time
  representation. A compile-time-only function hides a type per call,
  and in it the opaque type of a `let` or call does not leave its block.
  The type checker enforces opacity; the core sees hidden types.
- `syntax.any.type` and `mod.prelude` (revised): `Some` is declared in
  `std::any`, is in the prelude, and takes the binder form.
- The owner accepted the RFC on PR #196.
