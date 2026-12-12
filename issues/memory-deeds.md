# The memory vocabulary of `std::mem`

- **Kind:** decision
- **Status:** open
- **Blocks:** declaring `std::mem`'s primitives; a `Ptr<T>` made in source (trait values with a hidden type behind a pointer)
- **Rules:** `mem.model`, `mem.deeds`, `mem.frac`, `mem.lend`, `perm.state`, `fn.closure.result`

## Scope

Chapter 9 and `perm.state` use `Addr`, `CellId`, `Frac`, `Heap`,
`cell_asset`, `cell` and `Cell` without defining them.
[RFC 0061](../design/rfcs/0061-memory-deeds.md) defines them.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | What are `Addr` and `CellId`? | (a) opaque logical std structs with private fields; (b) builtin logical types | (a) |
| M2 | How does logic read `p.addr`? | (a) `Ptr<T>`'s model is a std struct `Loc { addr, id }`; (b) builtin field access on `Ptr` | (a) |
| M3 | What is a fraction? | (a) dyadic `num / 2^exp`; (b) positive rationals | (a) |
| M4 | How do cells of different types share one heap charter? | (a) contents stored as a logical trait value `Any<\|S\| -> Snap<S>>`; (b) one charter per element type; (c) trusted opaque permission families | (a) |
| M5 | What is `Cell<T>(a)` in `with_cell`? | (a) `PointsTo<T>(a, 1)`; (b) a new deed; (c) an alias of `PointsTo<T>(a, 1)` | (a) |
| M6 | Which primitives come first? | (a) `init`, `take`, `cell_ref`, `cell_mut`, `offset`, `cast` and the C allocation functions; `with_cell` after closures; (b) all of `mem.trusted` together | (a) |

## Log

### 2026-12-11, draft

Written for the trait values build, which needs a `Ptr<T>` made in
source. M5 was put to the owner on a card first.
