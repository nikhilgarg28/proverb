# Standard library coverage against Rust 1.101

This is a planning guide for the public modules in [lib.prvb](lib.prvb).
The comparison uses the stable [Rust 1.101 library](https://doc.rust-lang.org/1.101.0/std/)
shipped with the compiler toolchain. It groups related gaps. A matching name
can still have a different contract, receiver or failure mode. In particular,
a declaration with a pending body does not supply runnable code.

## Stable method names

Count each distinct stable inherent method name once, excluding trait
implementations and nightly APIs. The Option count includes its three
free conversion functions. The counts measure discoverability by name.
They say nothing about proof strength or identical signatures.

| Rust type | Matching public names | Remaining names |
|---|---:|---|
| [Option](https://doc.rust-lang.org/1.101.0/std/option/enum.Option.html) | 29 of 46 | as_deref, as_deref_mut, as_mut, as_mut_slice, as_pin_mut, as_pin_ref, as_ref, as_slice, cloned, copied, expect, get_or_insert_default, iter, iter_mut, map_or_default, unwrap_or_default, unwrap_unchecked |
| [Result](https://doc.rust-lang.org/1.101.0/std/result/enum.Result.html) | 22 of 36 | as_deref, as_deref_mut, as_mut, as_ref, cloned, copied, expect, expect_err, iter, iter_mut, map_or_default, unwrap_err_unchecked, unwrap_or_default, unwrap_unchecked |
| [Ordering](https://doc.rust-lang.org/1.101.0/std/cmp/enum.Ordering.html) | 9 of 9 | None |
| [bool](https://doc.rust-lang.org/1.101.0/std/primitive.bool.html) | 5 of 5 | None |
| [Range](https://doc.rust-lang.org/1.101.0/std/ops/struct.Range.html) | 2 of 2 | None |

## What scoped loans can cover

Of the 17 missing Option names and 14 missing Result names, 12 are
candidates for [existing lifetime handles](lifetime/api.prvb). This is a
design estimate. The [executable example](../compiler/crates/testkit/tests/source-runs/option-projection.prvb)
checks shared and exclusive projection of an Option of u32, including
recovery on None. It adds no public API.

| Names | Count | Work required |
|---|---:|---|
| as_ref, as_mut on both | 4 | Define Part and PartMut selectors for Some, Ok and Err. Return handles tied to the same key. |
| iter, iter_mut on both | 4 | Use empty or once over those handles. Only Some and Ok yield an item. |
| copied, cloned on both | 4 | Read through a live handle with Copy or Clone. Preserve Err. |
| as_deref, as_deref_mut on both | 4 | Also project through Deref or DerefMut with the target's required permissions. |
| Option as_slice, as_mut_slice | 2 | Provide safe empty and singleton views with the right provenance and exclusivity. |
| unwrap_or_default, map_or_default on both and Option get_or_insert_default | 5 | Define a default constructor trait. |
| expect on both and Result expect_err | 3 | Decide how to report failure, including Abort and formatting the opposite Result payload. |
| unwrap_unchecked on both and Result unwrap_err_unchecked | 3 | Prefer the existing proof-requiring extraction operations. |
| Option as_pin_ref, as_pin_mut | 2 | Guarantee that the payload cannot move. A live loan alone does not establish pinning. |

Keep the adapters in std because foundation defines Option and cannot
depend on std. A scoped loan can supply a Ref or RefMut and the Alive
capability for its key. A plain borrowed place cannot be stored in a variant.
For mutable Result, project_mut returns the original handle on failure
but gives no proof that the other arm must succeed. A total conversion
needs evidence for that step or a selector that handles both arms directly.

## Values and control flow

| Surface | Available | Remaining work |
|---|---|---|
| [Option](../foundation/option/option.prvb) | Predicates, eager and lazy alternatives, mapping, chaining, filtering, inspection, insertion, extraction, zip, unzip and flatten | Borrowed views and iterators need a lifetime-carrying representation. Default-valued operations need a default constructor trait. |
| [Result](result.prvb) | Predicates, proved extraction on both arms, projections, mapping either arm, alternatives, inspection, flatten and transpose | Borrowed views and iterators, default-valued operations and diagnostic failure messages |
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
| mem, alloc, heap and arena | Layout by type or borrowed value, replace, swap, representation conversions and typed grants | A generic take needs a default value. Raw reconstruction requires provenance, initialization and allocator evidence. |
| ffi and any | Target-specific C aliases and existential trait values | C strings need termination and lifetime proofs. Rust-style runtime type identification and downcasting need a type identity design. |
| fmt, text and hash | Reserved names | The modules still need implementations. See the priorities below. |
| test | Test reports, expect and termination | Rich assertion messages depend on formatting. |

Proverb-specific modules for proofs, logical models, permissions, lifetime
keys, loans, inline storage, memory blocks and mutable statics support these
APIs. They have no direct module-for-module Rust equivalent.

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

1. **default**. Define a constructor and its model contract. Start with
   scalars, Option and empty containers. This unlocks mem::take,
   unwrap_or_default, map_or_default and get_or_insert_default.
2. **text**. Start with validated borrowed UTF-8, character boundaries
   and byte views. Add growable strings over Vec once growth has an
   explicit failure contract. ASCII and numeric parsers can reuse the views.
3. **fmt**. Write to a caller-provided sink. Start with integers, booleans,
   text and Debug for Option and Result. This supports useful diagnostics
   without requiring a heap for every message.
4. **hash**. Define Hash and a streaming hasher with an equality consistency
   law. Start with integers, slices and text so keys have tested contracts.
5. **collections**. Start with a Vec-backed binary heap using Ord, then
   maps and sets once the hashing and allocator contracts are in place.

I/O is also valuable, but the [runtime and I/O decision](../issues/runtimes-io-and-simulation.md)
is still open. The first four priorities can advance without a host driver.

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
