# A memory cell records the exact type of its value (RFC 0166, accepted, not built)

2026-12-26

- The record of a stored value also says which type it was stored with, logical arguments included (`mach.type`). This
  closes a soundness hole: a claim to a cell of one type could become one to a cell of another.
- A type with a value among its arguments that holds typed records, such as `Holding<HeapStake, Heap, x>`, can't be given
  to a type parameter of a function (`mach.type.arg`, P0336).
- The core compares a model that is an argument by the type it is the model of (`core.type.logical`).
