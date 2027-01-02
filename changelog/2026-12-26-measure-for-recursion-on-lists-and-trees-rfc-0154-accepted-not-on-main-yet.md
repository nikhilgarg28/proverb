# `measure`, for recursion on lists and trees (RFC 0154, accepted, not on main yet)

2026-12-26

- The number that the compiler gives each value of a struct or enum, so that a recursive logic fn can say
  why it ends, is `T::measure(x)` and `T::measure_by(x, ..)`, not `size` and `size_by`
  (`types.logical.size`, `types.snapshot.size`).
- A type's own member of that name wins. It was the error P0219.
- `measure_by` asks for a function only for a type parameter whose values the type holds, and an array
  counts as the list of its elements.
