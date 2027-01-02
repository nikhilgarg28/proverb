# Models, equality and derivation

2026-11-29

- Naming a runtime place in logical code means its model, with no fallback
  to the snapshot. Before, a type with no model was read as its snapshot.
  (`logic.capture`, `types.logical.model`)
- Snapshot types are closed, and the functions of bounded integers are
  listed. (`types.logical.snapshot.closed`, `types.logical.snapshot.int`)
- `==` in logical code is the type's equivalence, distinct from `===`.
  (`logic.eq.equiv`, `gen.std.logical`)
- The standard interfaces state contracts against the model's relations.
  Before, each paired a logic member with a runtime member on the runtime
  type. (`gen.std`)
- Derivation is by structural representation, with `#[derive]` and
  `#[model(derive(..))]`. (`gen.derive`)
- An interface may build on others and bound their associated types, and a
  bound may name several interfaces. (`gen.interface.super`,
  `gen.interface.assoc-bound`)
