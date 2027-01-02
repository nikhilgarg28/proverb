# Rules for the M1 owner decisions (RFC 0079, accepted)

2026-12-18

- A logical `if` takes a `bool`; a proposition is decided with `decide!`
  (`logic.if`, `logic.decide`).
- A runtime type parameter appears in a logical signature as `ModelOf<T>`
  unless it is `Logical` (`logic.fn.model`).
- A statement control cannot reach is an error (`ops.reachable`).
- C type names are aliases in `std::ffi`; in an import block, `const` marks
  a pointer to a const value (`trust.import.types`).
- A borrowed pattern binding is read with ordinary place syntax.
- A rewrite's sides are evaluated like the goal before they are compared
  (`logic.rewrite.compare`).
