# A type whose model isn't known no longer passes for `Nat`

2026-12-31

- The core took `Nat` for a model type it didn't have: of an associated type of an associated type, of a tuple that holds a
  function, of a type nested more than 64 deep, and in the bounds of an opened trait value's types, which it read without the
  function's type parameters in scope. A core program written by hand could so use a law about one type for all numbers and
  prove `0 === 1`. No such program is known in Proverb source.
- `core.any.open` says where those bounds are read, and that a body's opened types have different names. `core.check.trait`
  says that nothing stands in for a model type that the core doesn't have.
