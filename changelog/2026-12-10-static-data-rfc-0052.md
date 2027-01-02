# Static data (RFC 0052)

2026-12-10

- Add the class `Literal`, the trait `Structural` and the type
  `Static<T>`, one vocabulary for data in the compiled program. `Literal`
  is the class of types whose values can be written out in full by the
  compiler; `static` items need it, and `static mut` items keep `Discard`.
  `Structural` is a trait over `Eq` with one law: equal models give
  identical snapshots. `Static<T>` is a copyable handle to a `T` in the
  program, formed from a constant expression where the type is expected,
  read with `get`; a handle to text or a slice gives its address with `as_ptr`.
- Rename the proposition `Static` to `StaticAt`, now typed, and the
  string-literal trait `Literal` to `FromStatic`, whose method takes a
  `Static<str>`. Before, `Static(a, v)` spoke only of bytes and
  `from_static` took an address and a length with the facts.
- `&` is a mode and never part of a stored type. A stored reference is a
  `Static<T>` or a `Ref`.
- One trusted fact widens: `trusted.static-fact` is now about a value of
  any `Literal` type at its address. Before, it was about literal bytes.
- The owner accepted the RFC on PR #165. Nothing is implemented yet.
