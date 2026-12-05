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

### 2026-12-04, Option, Result and the proposed Try protocol

`Option` and `Result` now carry Rust's API, adapted: extraction is proved
(`unwrap`, `unwrap_err`, `get`, `get_mut`; no `expect`), there is no
`Option<&T>` because `&` is a call mode, and methods that may drop a payload
they were given sit in an `impl` whose parameters are `Discard`. Contracts
state shapes with `match`, since a proposition calls no runtime method.
`std::ops` declares `Branch`, `TryView` and `Try` as RFC 0002 proposes,
with `NoneResidual`, `ResultResidual<E>`, both carrier impls and the
`try_view` lemmas. RFC 0002 stays proposed ([try-blocks](try-blocks.md)).

Found while writing them, each still open:

- No surface `!` type, so `unreachable` and `abort` cannot be declared in
  `std`; `unreachable` is still found through the provisional names, and
  `unreachable(5u32)` type-checks.
- Closure types (`|T| -> U`) reach type checking as unknown: a call with
  the wrong number or types of arguments is accepted.
- Types inside propositions are not checked (`@(r === 5u32)` for an
  `Option` result is accepted), and contracts and `Try` laws are not
  verified: a `from_output` that breaks its law is accepted.
- Exhaustiveness does not see nested patterns (`Some(Ok(x))`) and does not
  use a `needs` fact to drop an arm.
- No `Default`, `From`/`Into` or closure-trait family (see
  [closure-interface-family](closure-interface-family.md)), so
  `unwrap_or_default`, `?` with error conversion and storable callbacks
  have no declaration yet.

### 2026-12-05, Option and Result reach the core

Elaboration now translates the `std` structs and enums a program names and
the inherent `std` methods it calls. `Option`/`Result` values, constructors
and `match` run end to end. With contracts removed, the by-value method
bodies run too (`unwrap_or`, `or`, `and`, `xor`, `flatten`, `ok_or`, `ok`,
`Result::unwrap_or`, `Result::and`); with the contracts as written, every
method is rejected. What blocks them, each still open:

- A `needs` is translated by the plain-term path: no constructor paths,
  `match` or logic fn calls, so `unwrap`/`get` cannot state their
  precondition.
- A `gives` with a `match` reaches proof search, which does not establish
  it; the explicit unfold/rewrite style works only for `Copy` payloads,
  because after a by-value `match` moves `self` a proof cannot name it.
- `match` on a borrow is not translated, so no `&self` method (`is_some`,
  `is_ok`, `PartialEq`) can inspect the value.
- Closures are not translated (`map`, `and_then`, `unwrap_or_else`, ...).
- `std` cannot call `replace` (a provisional prelude name `std::mem` does
  not declare), so `take`/`replace` keep `{ .. }` bodies.
- Trait impls of `std` types are not selected (`==` on options), and `?`
  is not elaborated.
- `Ref<k, Option<T>>::as_ref` (the Project rule for a variant payload)
  needs a core intrinsic; see [shared-ref-projection-api](shared-ref-projection-api.md).
