# A result whose type names an earlier part through a function

- **Kind:** task
- **Status:** open
- **Rules:** `types.param.index`, `cell.primitive`

## Goal

`PrimitiveCell::new` should give two results, as RFC 0217 writes it:

```proverb
pub fn new(v: T) -> (c: PrimitiveCell<T>, r: Right<{ Self::id(snap!(c)) }, T>);

let (c, mut right) = PrimitiveCell::new(5u32);
```

The declaration is accepted. Its body isn't: returning a tuple whose later part has a type that names an earlier part
through a function call (`Self::id(snap!(c))`), and not by its bare name, gives P0300 or P0200.

## Today

The id is a result of its own, which the types of the others name directly, so callers write one name more:

```proverb
pub fn new(v: T) -> (i: CellId, c: PrimitiveCell<T>, r: Right<i, T>);

let (_, c, mut right) = PrimitiveCell::new(5u32);
```

The accept examples in `litmus-packages/cells` that call `new` use the first form, so they wait for this.

## Where

- `compiler/crates/types/src/typed_out.rs`, `unnamed_part`: an index that is a computed term isn't opened with the values
  that the tuple gives.
- `compiler/crates/types/src/check.rs`, the case of a tuple expression: `subst_components` replaces only an index that is a
  bare part.

## Log

- 2026-12-31: found while `std::cell` was built.
