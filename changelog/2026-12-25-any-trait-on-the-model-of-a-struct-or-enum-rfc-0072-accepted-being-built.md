# Any trait on the model of a struct or enum (RFC 0072, accepted, being built)

2026-12-25

- `impl<T: Ordered> Before for ModelOf<Maybe<T>>` is allowed for every trait, with
  any type arguments, and such a model may also be a trait argument of the
  implementation (`core.check.impl.founded`, `gen.impl.coherence`,
  `mod.coherence.orphan`). Before, the compiler allowed it for five traits it
  knew by name.
