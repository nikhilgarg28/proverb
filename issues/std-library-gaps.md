# What the standard library cannot be written without

- **Kind:** decision
- **Status:** open
- **Blocks:** `std::mem`, `std::alloc`, `std::vec`, `std::iter`, `std::lifetime`, and the contracts the integer methods leave out
- **Rules:** `mem.trusted`, `ops.int.variants`, `ops.int.bit-methods`, `ops.int.convert`, `ops.int.bytes`, `types.never`, `gen.std`

## Question

The first files of `std` are written: `Option`, `Result`, `Drop`, the
comparison traits, `Clone`, `Model`, `assert`, and the methods of the
integer types. Writing the rest as declarations the front end checks needs
answers the specification does not give:

1. **Free names in the trusted primitives' contracts.** `cell_ref` takes
   `&PointsTo<T>(p.addr, f)` and `range_at` takes `&Range<T>(p.addr, lo,
   hi, f)`, with `f`, `lo` and `hi` declared nowhere. Are such names bound
   implicitly, for every value, or written as logical generic parameters,
   `fn cell_ref<T: ?Discard, f: Frac>(..)`? This blocks `std::mem` and so
   everything that allocates. The signature-determinacy rule and primitive
   repairs are now tracked in [PR #46](https://github.com/nikhilgarg28/proverb/pull/46),
   RFC 0003 F3/F7/F8; do not decide them again here. That RFC is still draft.
2. **The type of a fraction**, the `f` above and the `1/2` of
   `PointsTo<u8>(p.addr, 1/2)`.
3. **`%` on `Int` in the logic.** The signed wrapping methods are stated
   as `(x + pow2(W - 1)) % pow2(W) - pow2(W - 1)`, which is two's
   complement only if `%` is Euclidean: never negative for a positive
   divisor. [T15](type-checking-choices.md#t15-signed-division-and-remainder-in-code-and-logic)
   now accepts truncating `/` and `%` in both runtime and logical code.
   The wrapping contracts must use an explicit named Euclidean remainder
   instead. The convention is settled; library and proof reconciliation
   remain pending.
4. **The width of `usize` and `isize` in contracts.** The generated files
   take 64 bits, as type checking does for literals. On a 32-bit target
   the contracts would be false. The width choice is now accepted in
   [T12](type-checking-choices.md#t12-target-widths-for-usize-and-isize):
   use the compilation target's pointer width. Reconciliation remains
   pending. T12a accepts selected-target proof checking, and T12b requires
   concrete-width lowering and emission for that target.
5. **Contracts the specification does not state:** shifts of a negative
   integer; what a saturating shift is (`ops.int.variants` gives every
   operation four non-aborting forms, shifts included, and a shift has no
   obvious bound to saturate to); the bit methods, over which logic
   functions; the byte conversions for widths other than `u32`'s example;
   `PartialOrd::partial_cmp`; and the order `Ord::cmp` agrees with, which
   needs `TotalOrder`'s `le`. [T17](type-checking-choices.md#t17-whether-to-provide-saturating-shift-methods)
   now accepts omission of the saturating shift pair; removal remains for
   reconciliation. [T18](type-checking-choices.md#t18-results-and-flags-of-the-retained-shift-methods)
   accepts count-only checked/overflowing shifts, wrapping counts and the
   signed bit contracts, preserving `ops.int.bits` sign extension.
   [T19](type-checking-choices.md#t19-zero-inputs-to-leading_zeros-and-trailing_zeros)
   accepts both leading/trailing zero counts on zero, returning the width.
   Their logical definitions and implementations remain to be reconciled.
   [T21](type-checking-choices.md#t21-rotation-counts-at-or-beyond-the-integer-width)
   accepts every `u32` rotation count modulo the integer width. These
   numeric decisions are complete; their contracts and pipeline coverage
   continue in [type-checking-reconciliation](type-checking-reconciliation.md).
   The comparison relation laws and associated bounds still belong to
   their generic/trait work; this does not close the wider issue.
6. **`unreachable` returns `!`** (`types.never`), and the grammar has no
   `!` type yet.
7. **`T::truncate(x)` and `T::try_from(x)` take an integer of any type.**
   That is one trait over the integer types, or one function for each
   pair of types; neither exists. RFC 0003 owns the assurance-based
   `narrow` method and `as` policy. Pair coverage and the contracts of
   `try_from`/`truncate` still need reconciliation without introducing a
   competing conversion/assurance trait.
   [T20](type-checking-choices.md#t20-signed-sources-and-wider-destinations-in-truncate)
   now accepts `truncate` as the source mathematical value modulo the
   destination width, with the destination signedness interpretation.
   Reconcile the signed contracts and pair declarations accordingly.
8. **The bounds of `gen.std`.** `PartialEq` builds on `Model` "with
   `ModelOf<Self>: PartialEquiv`": a condition on an associated type of
   the trait it builds on. The files write `PartialEq: Model` and
   leave the condition out until there is a way to write it.

## Options

For each, an answer, or "leave it" to keep the declaration without the
contract until the area is designed.

## Log

### 2026-11-30, the standard library's first files

Found writing `std` from the specification.

### 2026-12-01, owner, type-related numeric review (T12)

Item 4's width choice is settled: `usize` and `isize` follow the compilation
target's pointer width, not the compiler host and not an unconditional
64-bit convention. Cross-recorded the accepted decision from
[type-checking-choices](type-checking-choices.md). The generated contracts
and pipeline have not yet been reconciled; the wider issue stays open.

### 2026-12-01, owner, target proof checking and lowering (T12a/T12b)

Accepted proof checking for the selected compilation target and early
concrete-width lowering, including fixed-width output for future exports
to Rust. Target-specific library bounds and contracts must use the same
width as snapshots, proof checking and generated code. Cross-recorded
T12a/T12b without changing the generated library or implementation.

### 2026-12-02, owner, deduplicate needs and assurance with PR 46

Linked item 1's needs/permission-determinacy questions to RFC 0003 F3/F7/F8
and separated item 7's remaining method coverage from that RFC's assurance
conversion policy. The owner authorized deduplication and expects a
separate implementation for the contracts work. This cross-record does
not accept the draft RFC or close the remaining library gaps.

### 2026-12-02, numeric review continued (T15)

Cross-linked item 3 to the pending division/remainder brief. The brief
compares logical Euclidean versus truncating arithmetic together with the
runtime convention and requires operator contracts to model the chosen
runtime result correctly. No remainder convention is newly accepted by
this entry; the other library gaps remain open.

### 2026-12-02, owner, truncating logical operators (T15)

Settled item 3 through T15 option B: logical `Int` operators use the same
truncating convention as runtime signed operators, explicitly mapped to
Lean's truncating definitions. Signed wrapping contracts must use a named
Euclidean remainder. Cross-recorded the accepted decision; generated
library files and proofs remain unchanged pending reconciliation.

### 2026-12-02, numeric review continued (T17)

Cross-linked item 5's saturating shift gap to pending T17 and distinguished
the existing sign-extension rule from missing signed shift contracts.
The other shift-family contracts and library gaps remain open. No method
or normative rule is removed by this recording-only brief.

### 2026-12-02, owner, saturating shifts omitted (T17)

Cross-recorded accepted T17 option A: omit the two saturating shift
methods during reconciliation. Linked the retained families' result/flag
and signed-model contracts to pending T18. Other bit-method, byte and
library gaps remain open; generated declarations and proofs are unchanged.

### 2026-12-02, owner, retained shift contracts (T18)

Cross-recorded accepted T18 option A and linked the zero-count input
boundary to pending T19. Shift semantics are settled; their library and
model reconciliation is still pending. Other bit-method, byte and
conversion gaps remain open.

### 2026-12-02, owner, zero counts and signed conversion review (T19/T20)

Cross-recorded accepted T19 option A and linked the unresolved signed
`truncate` result contract to pending T20. The latter does not create a
second needs/assurance design or decide its generic-call syntax. Other
bit, byte and library reconciliation work remains open.

### 2026-12-02, owner, truncate result contract (T20)

Cross-recorded accepted T20 option A and linked rotation count admission
to pending T21. Conversion declaration mechanisms remain coordinated with
RFC 0003. No library or compiler implementation is claimed complete.

### 2026-12-02, owner, rotation counts and numeric handoff (T21)

Cross-recorded accepted T21 option A. The reviewed numeric choices are
settled; precise contracts, byte/bit definitions and implementation remain
in the type-checking reconciliation task. The other library gaps remain
open, including comparison-interface laws and associated bounds.

### 2026-12-02, type/numeric build progress

The integer template now instantiates selected pointer width and native
byte order. It states finite-bit shifts, counts, rotations, byte conversion
and signed wrapping contracts, with explicit Euclidean normalization that
does not change truncating logical `%`. Saturating shifts are removed.
Option and Result have conditional ordinary comparison bodies.

The independent mathematical integer model exercises these contracts at
8/16/32/64 bits. Frontend checking of declarations is not verification of
their contracts or runtime bodies: generic core, proof checking, intrinsic
dispatch and RFC 0003 conversion declarations/calls remain prerequisites.
The wider library gaps and this issue remain open.

### 2026-12-05, written empty result

The parser and both frontend checkers recognize `!`. Core validates it as
an empty enum, including when calls returning it compose. Item 6 still needs
checked elimination of a proof argument in the source body of `unreachable`.

The body of the prelude's `std::ops::unreachable(p: @False) -> !` now compiles
with callers. An empty proof match checks its subject and supplies a typed
Core elimination. An unproved call rejects and the proof parameter erases.
This completes the library definition in item 6.

### 2026-12-08, Option, Result and `std::mem` on the foundations of #109

`Option` and `Result` carry Rust's API adapted to proofs, and `std::mem`
declares `replace` and `swap` as ordinary functions; their names leave the
provisional list. `Option::take` and `Option::replace` are written over
`mem::replace`. The `Try` declarations of RFC 0002 are left out until that
RFC is accepted. Each line below was observed by compiling and running a
client program against this `std` with `proverb run` (Cranelift, dev).

Run with their contracts checked:

- `Option`: `is_some`, `is_none`, `unwrap`, `unwrap_or`, `or`, `and`, `xor`,
  `flatten`, `ok_or`, `get`, `get_mut` through `let r = &mut o.get_mut()`,
  `take`.
- `Result`: `is_ok`, `is_err`, `ok`, `err`, `unwrap`, `unwrap_err`,
  `unwrap_or`, `and`, `or`, `flatten`, `get`; `unwrap` of a linear payload.
- `mem::swap` and `mem::replace`, for `Copy` and linear values.
- An `unwrap` of `None`, and a false claim about `unwrap_or`'s result, are
  rejected.

Rejected, with what stops each:

| Client | Stops at |
|---|---|
| `map`, `and_then`, `filter`, `unwrap_or_else` and every other method taking a closure | A closure value is not translated |
| `==`, `eq`, `clone` | "the declared equivalence of this logical type" and "a runtime associated type in logical code": the law `self == other` over `ModelOf<Self>` is not translated |
| `zip` | Tuples are not translated |
| `transpose` | A nested logical match pattern, and a logical match whose result type depends on a payload |
| `*o.get()` and `o.get_mut() = v` | A dereference of a returned place, and an assignment through one |
| `insert`; `Option::replace`; two `prove`s after `mem::swap` on `Copy` values | "a runtime body in a typed postcondition" |
| `prove(a === None)` after `take`; `b.unwrap()` when `b === Some(5)` is known | A fact stated with `===` does not establish a requirement stated with `match` on the same value |
| `get_or_insert`, `take_if`, `Result::get_mut` | Not written: they need the rows above |

A failed call requirement is reported against the whole calling function
("cannot establish `fn main() ..`") and not at the call, without the goal
or the facts in scope.

Elaboration does not hold a `Ptr<T>` value, a `Seq<A>` in a logical
signature, a source struct with a proof or permission field, a pure
logical function with a contract over a permission, or a recursive logical
enum. These stop every program that would use the memory permissions, the
allocator or a container, so `std::mem`'s permissions, `std::alloc` and
`std::vec` are not written in this change.
