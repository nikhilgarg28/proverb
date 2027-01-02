# Let tuples and arrays hold a typed record

- **Kind:** design
- **Status:** open
- **Blocks:** structs with a tuple or an array of values that hold a `Rec`
- **Rules:** `logic.level.param`, `types.logical.model.structural`

## Problem

```proverb
use foundation::typed::Rec;

struct Note { count: u32, seen: Rec }
struct Outer { other: (Note, u32) }
struct Three { other: [Note; 3] }
```

Each of the last two ends in P0907, an internal error, with
`(Rec, u32)` as well. A function that takes and returns a `(Note, u32)` or a
`[Note; 2]` cannot prove `r === x` (P0312).

A record of typed memory is one universe above ordinary types. The snapshot
type of a tuple takes the levels of its components. The type of its model does
not: both kernels write it as pairs `PSigma.{1, 1}`
(`runtime_model::product_type` and `Lo::tuple_parts` in Rust, the tuple's
model in `lean/Proverb/CoreSpec/Kernel.lean`). An array's snapshot is a
`List.{1}` with a proof of its length, in many places of both.

## To do

Write both at the level of their elements, in the Lean model first, and in the
elaborator. The numbers `[1, 0]` and `[1, 1]` on `PSigma` for integers,
characters and layouts stay as they are, since those hold numbers.

## Log

### 2026-12-31

Found with the fix for structs and enums that hold a struct with a record,
which is separate: there the level of a declaration's snapshot type was wrong.

### 2026-12-31, both take their elements' level

A tuple's model is pairs at the levels of its components, and the list of an
array or a slice is at the level of its element, in the Lean model, Core and
the elaborator. For elements of ordinary types every term is what it was: no
recorded Lean program changed.

Not part of this:

- `a[i]` at run time on an array of such values is P0336, because they are not
  `Copy`.
- A slice pattern on an array whose elements are not `Copy`, and `[n]` in
  logic, are P0300, with or without a record.
- A generic struct or enum with an array of its parameter, as in
  `struct W<T> { a: [T; 2] }`, still refuses such a type for `T` (P0336),
  though `logic.level` allows it. Elaboration's `require_ordinary` for arrays
  and slices in `type_levels.rs` does that. Without it, facts about the model
  of a `W` are P0312 at any `T`: `SnapDecl::variants_at`, and `variantsAt` in
  the Lean model, put the arguments into a declaration's fields without their
  levels.
- `fn g<T>(a: Option<S<T>>) {}`, where `S<T>` holds a `T` and a record, is
  P0907 (`core.level.check`) from the drop of `a`. Older than this change.
