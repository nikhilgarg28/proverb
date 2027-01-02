# Termination of implementations by their form ([RFC 0044](../design/rfcs/0044-impl-termination.md))

2026-12-09

- An implementation's bounds, and the projections in its associated type
  definitions, must be below its head: a smaller receiver, or a receiver
  no larger and a smaller whole goal (`core.check.impl.founded`,
  `core.check.impl.founded.assoc`). No projection appears in a bound or
  head, and a bound fixes an associated type only to types built from the
  head's parameters.
- The traits a trait requires, through supertraits and `where` clauses,
  form no cycle (`core.check.trait.acyclic`).
- A derived implementation is bounded `P: Tr` for each parameter its
  fields mention (`gen.derive.impl`); a type's structural model is
  indexed by its own parameters.
- The size-change analysis is gone: trait resolution needs no
  termination check beyond these forms.
