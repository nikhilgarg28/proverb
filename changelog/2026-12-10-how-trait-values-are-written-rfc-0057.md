# How trait values are written ([RFC 0057](../design/rfcs/0057-trait-value-syntax.md))

2026-12-10

- The type is written with an arrow, `Any<|S: B| -> Body>`. Its argument
  has the form of a closure's type with a result; the closure type's
  production takes bounds between the bars, and name resolution reads
  the entries as hidden types under `Any` (`syntax.any.type`).
- A pattern introduces names for hidden types with `::<..>`, after `Any`
  and after an alias: `Any::<S>(b)`, `Node<a>::<S>(b)`
  (`syntax.any.pattern`). In an expression `::<` stays an error.
- `gen.any.construct`: `Any<|S: Show| -> Box<S>>(e)` is the constructor
  with its type written.
- The 96 decided trait value examples are respelled with the arrow; no
  verdict changes.
- The owner accepted the RFC on PR #176.
