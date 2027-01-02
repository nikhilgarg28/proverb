# Trait values (RFC 0012)

2026-12-07

- Add trait value types `Any<|S: B| Body>`, built by the type itself as a
  tuple struct's constructor and taken apart by an irrefutable pattern.
  Hidden types are fresh and scoped; bodies are `LayoutIndependent` in them;
  witnesses are exact destructured types or `Prebuilt`; keys a hidden value
  may depend on stay in the type; a trait value's `Held` is a logical trait
  value so arenas can release them.
- Revise `gen.no-dyn` and `core.syntax.none` accordingly.
- The owner accepted the RFC on PR #104. `Some`, tuple structs, type-equality
  tests and frame-local dictionaries remain separate work.
