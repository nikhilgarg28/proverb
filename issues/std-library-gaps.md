# What the standard library cannot be written without

- **Kind:** decision
- **Status:** open
- **Blocks:** `std::mem`, `std::alloc`, `std::vec`, `std::iter`, `std::lifetime`, and the contracts the integer methods leave out
- **Rules:** `mem.trusted`, `ops.int.variants`, `ops.int.bit-methods`, `ops.int.convert`, `ops.int.bytes`, `types.never`, `gen.std`

## Question

The first files of `std` are written: `Option`, `Result`, `Drop`, the
comparison interfaces, `Clone`, `Model`, `assert`, and the methods of the
integer types. Writing the rest as declarations the front end checks needs
answers the specification does not give:

1. **Free names in the trusted primitives' contracts.** `cell_ref` takes
   `&PointsTo<T>(p.addr, f)` and `range_at` takes `&Range<T>(p.addr, lo,
   hi, f)`, with `f`, `lo` and `hi` declared nowhere. Are such names bound
   implicitly, for every value, or written as logical generic parameters,
   `fn cell_ref<T: ?Discard, f: Frac>(..)`? This blocks `std::mem` and so
   everything that allocates.
2. **The type of a fraction**, the `f` above and the `1/2` of
   `PointsTo<u8>(p.addr, 1/2)`.
3. **`%` on `Int` in the logic.** The signed wrapping methods are stated
   as `(x + pow2(W - 1)) % pow2(W) - pow2(W - 1)`, which is two's
   complement only if `%` is Euclidean: never negative for a positive
   divisor.
4. **The width of `usize` and `isize` in contracts.** The generated files
   take 64 bits, as type checking does for literals. On a 32-bit target
   the contracts would be false.
5. **Contracts the specification does not state:** shifts of a negative
   integer; what a saturating shift is (`ops.int.variants` gives every
   operation four non-aborting forms, shifts included, and a shift has no
   obvious bound to saturate to); the bit methods, over which logic
   functions; the byte conversions for widths other than `u32`'s example;
   `PartialOrd::partial_cmp`; and the order `Ord::cmp` agrees with, which
   needs `TotalOrder`'s `le`.
6. **`unreachable` returns `!`** (`types.never`), and the grammar has no
   `!` type yet.
7. **`T::truncate(x)` and `T::try_from(x)` take an integer of any type.**
   That is one interface over the integer types, or one function for each
   pair of types; neither exists.
8. **The bounds of `gen.std`.** `PartialEq` builds on `Model` "with
   `ModelOf<Self>: PartialEquiv`": a condition on an associated type of
   the interface it builds on. The files write `PartialEq: Model` and
   leave the condition out until there is a way to write it.

## Options

For each, an answer, or "leave it" to keep the declaration without the
contract until the area is designed.

## Log

### 2026-11-30, the standard library's first files

Found writing `std` from the specification.
