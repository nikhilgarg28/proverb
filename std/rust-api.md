# Standard library coverage against Rust 1.101

This is a planning guide for the public modules in [lib.prvb](lib.prvb).
The comparison uses the stable [Rust 1.101 library](https://doc.rust-lang.org/1.101.0/std/)
shipped with the compiler toolchain. It groups related gaps. A matching name
can still have a different contract, receiver or failure mode. In particular,
a declaration with a pending body does not supply runnable code.

## Stable method names

Count each distinct stable inherent method name once, excluding trait
implementations and nightly APIs. Include same-named free functions in
the corresponding module, including conversions and loan adapters. The counts measure discoverability by name.
They say nothing about proof strength or identical signatures.

| Rust type | Matching public names | Remaining names |
|---|---:|---|
| [Option](https://doc.rust-lang.org/1.101.0/std/option/enum.Option.html) | 40 of 46 | as_mut_slice, as_pin_mut, as_pin_ref, as_slice, expect, unwrap_unchecked |
| [Result](https://doc.rust-lang.org/1.101.0/std/result/enum.Result.html) | 30 of 36 | as_deref_mut, as_mut, expect, expect_err, unwrap_err_unchecked, unwrap_unchecked |
| [Ordering](https://doc.rust-lang.org/1.101.0/std/cmp/enum.Ordering.html) | 9 of 9 | None |
| [bool](https://doc.rust-lang.org/1.101.0/std/primitive.bool.html) | 5 of 5 | None |
| [Range](https://doc.rust-lang.org/1.101.0/std/ops/struct.Range.html) | 2 of 2 | None |

## Scoped loans and defaults

[Foundation](../foundation/lifetime/api.prvb) owns the lifetime key,
its state and Dead. [The std lifetime module](lifetime/api.prvb) re-exports
the key and Dead. It retains the sealed Alive capability beside the
trusted functions that issue it, and the reference types beside the
crate's slice iteration methods.

Use the [option](option.prvb) and [result](result.prvb) functions inside
a loan. The [client](../compiler/crates/testkit/tests/source-runs/borrowed-values.prvb)
exercises the two modules with ordinary and boxed payloads.

```proverb
let mut value = Some(1u32);
using value.lend_mut() as r {
    match std::option::as_mut(r) {
        Some(mut x) => { x.deref_mut() = 42; },
        None => {},
    }
}
```

* as_ref preserves the variant. iter and iter_mut yield just the Some or
  Ok payload. Reading a handle requires Alive for the same key.
* copied and cloned read shared handles. Use copied_mut and cloned_mut
  to consume exclusive handles. Result keeps its error unchanged.
* as_deref and Option as_deref_mut work with Deref targets whose Needs
  is unit. An additional permission could expire before the loan.
* Result try_as_mut returns the original handle on projection failure.
  try_as_deref_mut returns None on projection failure and Some(Err(e))
  for a projected error. Neither counts as an exact Rust name. A total
  conversion needs proof that if one projection fails the other succeeds.
  The model of RefMut records the original value and can be stale.
* Option slice views need a safe conversion from an ordinary borrowed
  place to an empty or singleton slice. The raw range helpers require
  a storage claim that a loan alone does not provide. Pinning separately
  requires a guarantee against movement.

[Default](../foundation/default.prvb) constructs unit, false, zero for
integers and None for Option. It supports unwrap_or_default, map_or_default,
Option get_or_insert_default and mem::take. The generic trait does not
yet state a law about the model of the returned value.

## Values and control flow

| Surface | Available | Remaining work |
|---|---|---|
| [Option](../foundation/option/option.prvb) | Predicates, eager and lazy alternatives, mapping, chaining, filtering, inspection, insertion, extraction, zip, unzip, flatten, borrowed views, iteration and defaults | Slice views, pinning and diagnostic failure messages. |
| [Result](result.prvb) | Predicates, proved extraction on both arms, projections, mapping either arm, alternatives, inspection, flatten, transpose, borrowed views, iteration and defaults | Total mutable projection and diagnostic failure messages |
| [Ordering](cmp.prvb) | All six predicates, reverse, then and then_with. Free min and max functions support direct, comparator and key selection. | A generic clamp needs a stated policy for reversed bounds. PartialOrd still lacks a logical order contract. |
| [Clone](clone.prvb) and marker | Clone preserves the model. The clone_from helper overwrites a discardable destination. | Custom in-place clone implementations and allocator-aware cloning need suitable trait contracts. |
| [Iterator](iter/api.prvb) and [Range](range.template) | The existing stable Iterator method inventory, half-open range membership and emptiness | Collection support depends on implementations of Gather. Fallible allocation and exact-size proofs matter for new collectors. |
| ops and tuple | Operators, calls, Try, dereferencing and generated tuple comparisons | Tuple implementations have a generated arity limit. New operator laws are language work. |

Option belongs to foundation. Use `std::option::ok_or(value, error)`,
`ok_or_else(value, make_error)` and `transpose(value)` for conversions to
Result. The defining crate cannot depend on std. The reverse conversions
are methods on Result. Use `std::clone::clone_from(&mut dest, &source)`
for replacement. A callback returning another type can require explicit
type arguments, for example `Some(2u32).map<bool>(|n| n > 0)`.

## Data and storage

| Surface | Available | Remaining work |
|---|---|---|
| [Primitives](prim.template), ascii and num | Boolean choices, integer bounds and widths, unsigned checked and saturating addition and subtraction, unsigned absolute difference, signed sign queries, byte classifiers, parsing and NonZero | Signed overflow proofs, powers, bit operations and byte conversions still have pending bodies. Division variants must account for zero and signed minimum divided by minus one. String parsing needs text. |
| [Slice](slice/api.prvb) and [array](array/api.prvb) | Indexing with proofs, partitions, windows, chunks, iteration, search, sorting and bulk writes | Fixed-size chunk conversions need length evidence. Owned joins and copies need allocation. Cached-key sorting needs scratch storage. |
| [Vec](vec.prvb) | Storage reuse, push, pop, views, clearing, emptiness, truncation and extension from a slice | Reserve and shrink need failure and allocation guarantees. Insert, remove, retain and drain need proofs about the live prefix and ownership of removed values. |
| [Box](boxed.prvb) | Explicit allocation, extraction, reuse and equal-layout mapping | Mapping across incompatible layouts needs a fallible allocation path. Pinning requires a movement guarantee. |
| mem, alloc, heap and arena | Layout by type or borrowed value, replace, take, swap, representation conversions and typed grants | Raw reconstruction requires provenance, initialization and allocator evidence. |
| ffi and any | Target-specific C aliases and existential trait values | C strings need termination and lifetime proofs. Rust-style runtime type identification and downcasting need a type identity design. |
| [convert](convert.prvb) | From, Into, TryFrom, TryInto, AsRef, AsMut, identity and Infallible | Some pointer-width pairs and automatic reverse implementations |
| [hash](hash.prvb) | Hash, Hasher, BuildHasher, DefaultHasher and DefaultBuilder | Signed values, tuples, container implementations, text and randomized builders |
| fmt and text | Reserved names | The modules still need implementations. See the priorities below. |
| test | Test reports, expect and termination | Rich assertion messages depend on formatting. |

Proverb-specific modules for proofs, logical models, permissions, lifetime
keys, loans, inline storage, memory blocks and mutable statics support these
APIs. They have no direct module-for-module Rust equivalent.

## Conversions and hashing

Import the conversion traits from `std::convert`. All 100 ordered pairs
of fixed-width integers support `TryFrom` and `TryInto`. Including size
types, the generated table has 123 checked pairs. Its 55 infallible
pairs also have `From` and `Into`. These counts include identity pairs.
A failed range check returns `TryFromIntError`. An infallible pair has
error type `Infallible`. Conversions requiring different bounds on
32-bit and 64-bit machines still need target specialization.

Proverb disallows general blanket implementations. For a custom
`From<T>` implementation on U, use `std::convert::into<T, U>(value)`.
The corresponding `try_into` helper uses `TryFrom<T>`. Arrays and Vec
implement `AsRef<[T]>` and `AsMut<[T]>` for borrowed slice access.

`Hash::trace` describes an ordered list of unsigned words.
`Hash::hash` must leave the hasher in the state computed by feeding
that trace. The `same_trace` lemma proves consistency for models with
`ExactEquiv`. For a coarser equality relation, require a separate proof
before using that type as a key. Unsigned integers, bool, Option and
Result implement Hash. The high word of a u128 comes first, and the
variant tag precedes the payload. `hash_slice` streams items without
a length prefix. Frame variable-length fields before combining them.

`DefaultBuilder` starts each stream at zero. The polynomial accumulator
is deterministic and intended for trusted data. It offers no defense
against deliberate collisions. The [client](../compiler/crates/testkit/tests/source-runs/convert-hash.prvb)
uses a custom conversion and compares streaming and one-shot hashing.

## Where a literal port would break a guarantee

* A discarded fallback, payload or old value must implement Discard.
  Taking or replacing an Option can return the old value intact, even for
  a linear payload. Callback traits currently require discardable arguments.
* A borrowed place cannot be stored directly inside an Option or Result.
  Use a scoped loan or an accessor with a proof. Returning a reference
  handle also requires tracking its Alive capability.
* Unchecked extraction, raw pointer writes and arbitrary length changes
  cannot bypass proofs. Use proved unwrap, indexing and typed storage
  operations. A panic with a formatted message needs a failure policy and
  formatting support. Abort is an explicit permission.
* Allocation can fail and a container does not store its allocator.
  APIs that grow storage must say how to return ownership on failure.
  See [the library gaps](../issues/std-library-gaps.md) and
  [lifetime work](../issues/std-lifetime-build.md).

## Recommended order for new modules

1. **text**. Start with validated borrowed UTF-8, character boundaries
   and byte views. Add growable strings over Vec once growth has an
   explicit failure contract. ASCII and numeric parsers can reuse the views.
2. **fmt**. Write to a caller-provided sink. Start with integers, booleans,
   text and Debug for Option and Result. This supports useful diagnostics
   without requiring a heap for every message.
3. **collections**. Start with a Vec-backed binary heap using Ord. Maps
   and sets need growth contracts and an appropriate choice of hasher.

I/O is also valuable, but the [runtime and I/O decision](../issues/runtimes-io-and-simulation.md)
is still open. These three priorities can advance without a host driver.

## Checking the comparison

Run `proverb test --std` from the checkout for the library tests.
The [callback client](../compiler/crates/testkit/tests/source-runs/value-combinators.prvb)
exercises lazy choices and comparison ties. The
[storage client](../compiler/crates/testkit/tests/source-runs/vec-empty.prvb)
checks layout queries, truncation and mapping a box. The
[negative cases](../compiler/crates/testkit/tests/std-refusals/results.prvb)
exercise proof and ownership requirements. From `compiler/`, run

```sh
cargo test -p proverb-driver --test chapter13_runs source_programs_meet_their_runtime_expectations
cargo test -p proverb-testkit --test std_refusals results_require_variant_and_discard_evidence
cargo test -p proverb-elab --test std_coverage
```
