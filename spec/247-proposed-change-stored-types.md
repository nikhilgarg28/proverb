# 247. Proposed: change the type of stored values (RFC 0247)

**Every rule in this chapter is proposed by
[RFC 0247](../design/rfcs/0247-change-cells-for-any-corp.md), which Nikhil has
not decided. None is implemented.** It builds on `reinterprets`
([chapter 187](187-proposed-proof-directed-reinterpretation.md)) and on
`Corp` ([chapter 82](82-proposed-machine-model.md)).

## Any `Corp`

r[corp.convert]
`convert_at` of `foundation::corp` changes the type of a run of cells that a
claim of any `Corp` covers. It is erased and trusted, and reads and writes no
byte. Its caller gives the claim at the stake `x`, the place `a` of the first
cell, the list `old` of what the cells hold as `T`, a relation `post` and a
function `after` from the new slots to a stake. `T` and `U` have equal size
and equal alignment. The call gives a list `new` and the claim at the stake
`after(new)`. `new` has the length of `old`. An empty cell stays empty. A full
cell that held `v` holds a `w` with `reinterprets<T, U>(v, w)` and
`post(v)(w)`.

For every `new` that `post` allows, the caller proves
`relabels<K, T, U>(x, a, old, new, after(new))`. It says that for every memory
`m` and every stake `rest` where `K`'s books accept the join of `x` and `rest`:

- going through the cells in order, for each full one its block is `K`'s, a
  take of `v` as `T` does not fault, and then a store of `w` as `U` does not
  fault;
- the books accept the memory after these steps with the join of `after(new)`
  and `rest`.

It also says that `x` allows a write to each full cell, and that
`after(new)` alone owns each cell whose new value is not `Copy`
(`corp.owns`). The steps are only how the condition is stated: nothing is
taken or stored at run time. A zero-sized `T` still has one cell for each
slot.

r[corp.convert.values]
For each `v` that `old` holds, the caller proves that there is exactly one `w`
with `reinterprets<T, U>(v, w)` and `post(v)(w)`. It proves nothing for an
empty cell. A conversion that `reinterprets` refuses is refused here: a part of
`v` that may not be lost is a part of `w`, and nothing is made that `v` did not
hold.

## `Heap`

r[heap.convert]
`reinterpret_cells<T, U>(p, g, map)` of `std::heap` takes the full permission
`Grants<T, a, n, FULL>` to a run and gives `Grants<U, a, n, FULL>` whose slots
are the old ones under `map`. It asks for `reinterprets<T, U>(v, map(v))` of
each `v` the run holds. `coerce_cells` and `coerce_cell` keep the contracts of
`coerce.inner`. All three are ordinary code over `corp.convert`, and a program's
own container may call them. A permission to a fraction of a cell does not
change its type.

r[reprchange.inner]
`Box` and `Vec` have the method `reinterpret_inner(map)`. It consumes the
owner and gives one of the same allocation, allocator, length and capacity,
where each value is `map` of what it was. It asks for `reinterprets` of each
value and its image. It calls no allocator and touches no element. `map` is
logical and is not in the program.
