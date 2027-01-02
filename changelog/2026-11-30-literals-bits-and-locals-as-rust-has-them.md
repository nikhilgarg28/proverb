# Literals, bits and locals, as Rust has them

2026-11-30

- A number without a suffix that nothing in its function fixes is an
  `i32`, or an `f64` if it is a float. Before, the type of an unsuffixed
  number was not said. (`types.primitive`)
- `&`, `|` and `^` are defined on `bool`, evaluating both operands. Before,
  they were defined on integers only. (`ops.int.bits`)
- A shift amount is a `u32`, whatever the type shifted. Before, its type
  was not said. Rust takes any integer type; the methods `checked_shl`,
  `wrapping_shl` and their like take a `u32`, and so does the operator
  here. (`ops.int.bits`)
- `let x;` declares a local with no value, assigned before it is read and
  once unless `mut`. Before, the form was not in the specification, though
  a litmus program used it. (`values.local`)
