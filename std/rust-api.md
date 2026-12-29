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
| [Ordering](cmp.prvb) | All six predicates, reverse, then and then_with. Free min and max functions support direct, comparator and key selection. Direct selection preserves the first minimum and the last maximum, down to the snapshot. | A generic clamp needs a stated policy for reversed bounds. |
| [Clone](clone.prvb) and marker | Clone preserves the model and Copy clones preserve the snapshot. The free clone_from helper forwards both proofs. | Custom in-place clone implementations and allocator-aware cloning need suitable trait contracts. |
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
| [Vec](vec.prvb) | Storage reuse, try_reserve_total, push, pop, views, clearing, emptiness, truncation and extension from a slice | Relative reserve and shrink need failure and allocation guarantees. Insert, remove, retain and drain need proofs about the live prefix and ownership of removed values. |
| [Box](boxed.prvb) | Explicit allocation, extraction, reuse and equal-layout mapping | Mapping across incompatible layouts needs a fallible allocation path. Pinning requires a movement guarantee. |
| mem, alloc, heap and arena | Layout by type or borrowed value, replace, take, swap, representation conversions and typed grants | Raw reconstruction requires provenance, initialization and allocator evidence. |
| ffi and any | Target-specific C aliases and existential trait values | C strings need termination and lifetime proofs. Rust-style runtime type identification and downcasting need a type identity design. |
| [borrow](borrow.prvb) | Borrow, BorrowMut, ToOwned, Cow and checked key compatibility | Blanket implementations and container views |
| [convert](convert.prvb) | From, Into, TryFrom, TryInto, AsRef, AsMut, identity and Infallible | Automatic reverse implementations for user types |
| [collections](collections.prvb) | [HashMap and logical Map](#hash-maps). Reservation, checked lookups, mutable values, insertion, removal, borrowed entries, consuming keys and values, and drain. | [Remaining APIs](../issues/hash-map-api.md) include projected borrowed iterators, disjoint mutable lookup, shrinking, filtering and arbitrary hash builders. |
| [hash](hash.prvb) | Hash, Hasher, BuildHasher, DefaultHasher, SipHasher13, BuildHasherDefault and DefaultBuilder | Longer tuples, container implementations, text, derive and randomized builders |
| [text](text.prvb) | Byte length and emptiness of str, UTF-8 validation, checked character boundaries, `String<A>` with an explicit allocator type. The owned constructor reuses the buffer and returns it intact on error. | [Shared str conversions](../issues/text-byte-views.md), character iteration, growth, automatic disposal |
| fmt | Reserved name | The module still needs an implementation. |
| test | Test reports, expect and termination | Rich assertion messages depend on formatting. |

Proverb-specific modules for proofs, logical models, permissions, lifetime
keys, loans, inline storage, memory blocks and mutable statics support these
APIs. They have no direct module-for-module Rust equivalent.

## Cloning

Every `clone` establishes `r === self` on the models. It also returns a
proof of `Self::is_clone(snap!(self), snap!(r))`. For a Copy type, apply
`copy_exact` to that proof to recover snapshot identity, including fields
that the model omits. Both facts concern a single call.

```proverb
use std::clone::Clone;

fn duplicate<T: Clone + Copy>(x: &T) -> (r: T) gives(@(snap!(r) === snap!(x))) {
    let y # (_same, link) = x.clone();
    let _exact: @(snap!(y) === snap!(x)) = T::copy_exact(link);
    y
}
```

The [executable example](../compiler/crates/testkit/tests/source-runs/clone.prvb)
also uses `clone_from` and shows two readings with the same public model.
One copies the tag. The other discards it when rebuilding its cache.

The default predicate is `true`. Inherited definitions stay opaque under
chapter 22. To use the trivial body in a proof, supply it explicitly
and write `unfold!(Self::is_clone(...))` in the implementation.
Copy implementations can choose `r === x` on snapshots and return the
input proof in `copy_exact`, repeating `where Self: Copy`.

## Borrowed representations

`Borrow<Q>` identifies the exact logical view returned by `borrow`.
`BorrowMut<Q>` also ties the final view to the final returned place.
Neither operation requires equality.

When a law applies, the implementation supplies it directly on
`Borrow<Q>`, repeating the method conditions. The compiler checks these
obligations even when no caller uses the view.

| Operation | Caller bounds and available methods |
|---|---|
| Read or update | `K: Borrow<Q>` or `K: BorrowMut<Q>` |
| Compare keys | `K: Borrow<Q> + Eq, Q: Eq` gives `preserves` and `reflects`. |
| Hash lookup | `K: Borrow<Q> + Hash, Q: Hash` gives `preserves_trace`. |
| Ordered lookup | `K: Borrow<Q> + Ord, Q: Ord` gives `preserves_le` and `reflects_le`. |

The [lookup example](../compiler/crates/testkit/tests/source-runs/borrow.prvb)
compares keys by ID and borrows their ID field. Borrowing an ignored field can
split equal keys. A constant view can collapse distinct keys. The compiler
checks the law bodies when admitting each implementation. The example
also forwards each law through its declared bound. For instance, a
generic hash lookup can call
`<K as Borrow<Q>>::preserves_trace(x)` to transport the trace from
the stored key to its view.

All twelve integer types and bool have identity views, all three compatibility
proofs and `ToOwned`. A singleton tuple borrows its element, including
through a mutable reference. For `(T,)`, equality and ordering compare
the sole field and hashing emits exactly its trace, with no tuple tag.
Characters have identity views, equality and ordering proofs, and
`ToOwned`. A slice borrows itself for reading or writing. Arrays of any
length borrow as shared or mutable slices. The mutable view keeps
its original length. After release the array has exactly the elements
of the final view, including for an empty array. General blanket
implementations are unavailable.
`ToOwned::to_owned` and `clone_into` both guarantee the original model when
the owned result is borrowed again.

### Hash maps

The [collections spec](collections.prvb) defines the contract. The
[implementation](collections_impl.prvb) handles allocation and probing.
`HashMap::view(snap!(m))` projects a runtime map to
`std::logical::Map<ModelOf<K>, Snap<V>>`. This explicit view works around
[bounded model elaboration](../issues/bounded-container-model.md). It
keeps the dense order of bindings and ignores the seed, cached hashes
and directory. `Map::binds` compares keys by model equivalence and
values by exact snapshot equality.

* Construction and clear give `Map::empty()`. The runtime count agrees
  with `Map::len`. Capacity counts total entries. On return from
  `reserve(extra)`, or a true result from `try_reserve(extra)`, capacity
  covers the old count plus `extra`. Failure preserves the entire entry
  sequence and view. One buffer may already have grown.
* Both `insert` and `try_insert` prove the new binding. On addition the new view is
  `Map::extend` of the old view. Replacement proves the returned value
  was bound in the old view and changes one pair, keeping the stored key.
  On allocation failure, `insert` aborts and `try_insert` returns
  both inputs with the view unchanged. The latter is a fallible upsert.
  Rust's unstable method of the same name rejects an occupied key.
* Removal proves the old binding and the precise change in dense order.
  The final pair fills the gap when a different pair is removed.
  Unsuccessful removal preserves the view.
* Successful lookups give a binding. `position` and `position_borrowed`
  return a dense index on success. `entry_at(i)` reads the stored key
  and value without copying either one. The bounds proof refers to the
  current map. A removal may change which key occupies a valid index.
* `get_checked`, `get_key_value`, `contains_key_checked` and `entry`
  prove absence on a miss. They scan the dense entries only after the
  fast path misses. The entry lookup works for move-only keys and values.
* `get_mut` needs a proof that some value is bound to the key. At release
  it proves the old and new bindings, `Map::replaced` and unchanged length.
  For a single lookup, match on `entry(&key)` and use `value_at_mut(i)`.
  The latter proves the exact edit at that index. `HashMap::write_back`
  lifts it to `Map::write` and to a binding under any equivalent key.
* `or_insert(key, fallback)` gives a mutable place. Either its initial
  value is an old binding and the count stays fixed, or there was no
  binding, the initial snapshot equals the fallback and the count grows
  by one. The final map binds the key to the last value written.

A membership check suffices for mutation, including when V is move-only.
The [client tests](../compiler/crates/testkit/tests/source-runs/hash-map.prvb)
also show the single-lookup variant and its explicit proof.

```proverb-loose
fn update(m: &mut HashMap<u32, u32, Malloc>, key: &u32, value: u32) {
    if m.contains_key_checked(&key) {
        m.get_mut(&key) = value;
        let _stored: @(Map::binds(HashMap::view(snap!(m)), key, snap!(value))) = _;
    }
}
```

| Rust operation | Proverb API and difference |
|---|---|
| `new`, `with_capacity` | Both available. Supply the allocator through `needs` when allocating. Use `with_keys` or `with_capacity_and_keys` for keyed hashing. |
| `get`, `get_key_value` | The convenience results own copies. Use `entry` and `entry_at` to read in place. `get_borrowed` copies V. |
| `entry`, `get_mut` | A checked position and a proof-gated place replace a stored borrow handle. `or_insert` is a map method. |
| `iter` | Returns a shared slice in dense order with its complete snapshot and map projection. Keys cannot be overwritten. |
| `into_iter`, `into_keys`, `into_values` | Owning cursors yield the final remaining entry first. Their `next`, `len` and `is_empty` contracts track the exact remainder. Call `deinit` even on early exit. These are inherent methods. |
| `drain` | Returns the same owning entry cursor. The map is immediately empty and reusable and keeps its directory. The cursor takes the dense allocation, so map capacity may drop. |

The [API backlog](../issues/hash-map-api.md) lists the rest of the
stable surface. Internal [performance work](../issues/hash-map-performance.md)
is tracked separately.

The [directory proof](../issues/hash-map-directory-proof.md) is open.
The model currently allows repeated keys. A fast miss alone supplies no
absence proof. A successful append proves the edit without proving that
the old view lacked an equivalent key.

For untrusted input, use `HashMap::with_keys(k0, k1)` with a fresh,
unpredictable private 128-bit key supplied by the caller. This selects
[SipHash-1-3](hash/sip.prvb) for the entire event stream, including
borrowed lookups. Distinct keys that emit identical traces remain
indistinguishable to every hasher, so give custom keys a well-framed
trace that covers all fields used in equality.

`new` and `with_seed` are deterministic constructors for trusted inputs.
The latter changes the placement of an existing digest. It keeps all
collisions of the underlying polynomial accumulator. Automatic key
generation awaits the runtime's Random permission.

The [comparison with Rust](../perf/hash-map/README.md) exercises both
hashing modes. The [execution test](../compiler/crates/testkit/tests/source-runs/hash-map.prvb)
checks word-stream vectors against Rust, collisions, borrowed queries,
repeated deletion and allocation failure.

### Ordered lookup

Use `s.is_sorted()` for the executable check and `@(sorted(snap!(s)))`
for the proof. Import `std::slice::sorted`. The snapshot carries a
length bound alongside the list returned by `snapshots<T>(snap!(s))`.
The ordering applies to the model of each element. Every earlier element must be
at most every later one. The proof can be passed through a function's
`needs`, produced by either sort, or built with `sorted_intro`. Use
`sorted_pairs` to get the comparison at any two ordered positions.
The same-key `binary_search` requires only `Ord`. There is no general
identity implementation of `Borrow<T>` for all ordered types.

The executable check needs only `PartialOrd`. Incomparable neighbors fail this test. The
existing `check_sorted()` for total orders delegates to it. On an unchanged
slice of `K: Ord + Borrow<Q>`, use this fact with `binary_search_borrowed`
and a query of type `Q: Ord`. The method compares the borrowed view without
copying the key. It returns the last equal index or the insertion point
between strictly smaller and strictly greater views. The
[external client](../compiler/crates/testkit/tests/source-runs/ordered-lookup.prvb)
checks the public guarantees and searches tuple keys by their inner value.

### Copy on write

Within a lending scope, `borrowed(r)` infers `Cow<Ref<k, T>, T::Owned>`.
`From<Ref<k, T>>` constructs the borrowed arm when the destination type
specifies its owned representation. The inherent `as_ref` and the
`Deref` implementation expose the same model, either the one captured
by the handle or the owned value's `Borrow<T>` view. Both require
`Alive<k>`. The `Deref` trait carries this permission as `Needs`.

`to_mut` converts a borrowed arm once, then reuses the owned value.
`into_owned` consumes the wrapper. Both require the live handle's
permission even in the owned arm. `ToOwned::clone_into` defaults to
replacing the destination with `to_owned()`. Implementations can reuse
storage if they prove the same round trip.

`Clone` preserves the entire model of the enum, including the arm.
Cloning a shared handle copies the handle without reading the referent.
Cloning an owned value requires its own `Clone` implementation. Rebuilding
it from the borrowed view could lose information, as the revision field
in the [client](../compiler/crates/testkit/tests/source-runs/cow.prvb)
illustrates. All integer types, bool and char support cloning.

`Borrow`, `AsRef`, `PartialEq`, `Ord` and `Hash` have no slot for the
permission to read a handle. Code in a live scope can use the view from
`as_ref()` for comparison, ordering and hashing. A `Cow` cannot itself
satisfy those generic bounds by reading through the handle.

### Where conditional laws help

A [guarded method](../spec/183-guarded-methods.md) can require that two
operations agree. The trait defines the method. Each implementation
repeats its conditions, unless they are provably impossible and the
implementation omits that method. Callers use the method on the original
trait with the stated bounds. For example, equality lookup needs only
`K: Borrow<Q> + Eq` and `Q: Eq`.

| Contract | Recommendation |
|---|---|
| `PartialEq`, `Eq` | Keep both. The first decides model equivalence. The second supplies reflexivity, which IEEE NaN lacks. |
| `Clone` with `Eq` | Use `r === self` and reflexivity to prove `r == self`. The Cow client checks that derivation generically. The separate Copy law concerns all snapshot fields. |
| `PartialOrd` with `Ord` | Both use `PartialOrder::le`. The four branches of `partial_cmp` and the four Boolean methods have checked contracts, including incomparable pairs. `Ord` inherits `PartialOrd`. [`compare_agreement`](cmp.prvb) proves that the partial result is always `Some` of the total result for the same operands. No conditional law is needed. |
| `Hash` with `Eq` | Keep `same_trace` on `Hash` while `Hash: Eq`. A conditional law would only add value if hashing were independently available without `Eq`. |
| `Borrow` | Keep the distinct equality, hash and ordering conditions. Consider extending preservation and reflection to `PartialEq` pairs if partial comparisons become a use case. That would impose new proofs on existing implementations. |
| `BorrowMut`, `ToOwned` | Keep the final-view and round-trip laws in their signatures. Both apply unconditionally. |
| `AsRef` and `Borrow` | A cheap projection need not identify a key. Only add an agreement law if both operations promise the same view. |
| `TryFrom<T>` with `From<T>` | A law on `TryFrom` under `where Self: From<T>` could require every source to fit and every infallible result to satisfy `preserves`. All 55 integer pairs with both conversions already have these properties. Omission for a guard with type arguments needs compiler support first. |
| `Iterator` with `FusedIterator` | A law on `Iterator::step` under `where Self: FusedIterator` could require the next step after `None` to produce `None` again. Induction gives permanent exhaustion. The marker supplies no proof. Start by strengthening the step relations that currently accept every transition. |
| `Iterator` with `ExactSize` | First relate `len()` to a logical count. Then require that a successful step consumes exactly one and an empty step starts at zero. This also needs a contract for `size_hint` before clients can rely on its bounds. |
| `AddAssign<Rhs>` with `Add<Rhs, Output = Self>` | Both already give the same widened result. A possible extra law concerns agreement of `add_assign_ok` and `add_ok`. Check whether user-defined operators should always share their domains before requiring this. |
| `From` and `Into` | The free `into` and `try_into` functions already derive the reverse operation. A method condition does not generate a reverse implementation. |

For example, `u8` to `u16` has both conversions. Its `fits` predicate is
`true`, and `converts` and `preserves` both require model identity.
In the other direction only `TryFrom` exists. The omission checker
currently leaves a requirement such as `u8: From<u16>` unresolved
because the trait takes an argument. A required law would therefore
demand a proof even for the narrowing conversion. A useful regression
pair would accept omission here and reject omission for widening.
A free argument that could acquire an implementation downstream must
still keep the obligation open.

## Conversions and hashing

Import the conversion traits from `std::convert`. All 144 ordered integer
pairs support `TryFrom` and `TryInto`, including identity. The 55 pairs
that preserve every input on both supported pointer widths also have
`From` and `Into`. The generated bounds follow the compilation target.

| Conversion | Contract |
|---|---|
| `u32::from(x)` for a byte | The result has the same value. No proof or permission is needed. |
| `x as u8` | The caller must establish that x fits. A preceding test can supply the proof. |
| `u8::narrow<Proved>(x)` | Requires the fit proof through `Assurance`. |
| `u8::narrow<Asserted>(x)` | Requires `&Abort` and aborts if x does not fit. |
| `u8::try_from(x)` | Returns `Some` with the converted value exactly when x fits, otherwise `None`. |
| `u8::truncate(x)` | Keeps the low eight bits, even when x does not fit. |

Both assurances use the same `try_from` implementation. Use `as` for a
proved cast without a runtime test. Signed-to-unsigned pairs check the
range before calling `truncate`. The core exposes the resulting bit
equation for that operation. It currently supplies no value equation for
a proved cast from signed to unsigned.

Generic code can use the destination's `fits` and `preserves` predicates
on the two models. `From` declares its own `converts` relation. Proverb
disallows general blanket implementations. The free functions `into` and
`try_into` use the destination trait and carry its guarantees to the
caller. Reverse methods require explicit implementations. Arrays and
Vec implement `AsRef<[T]>` and `AsMut<[T]>` for borrowed slice access.

### Hash laws

All 18 stable Rust 1.101 trait method names are available. That covers
2 on `Hash`, 14 on `Hasher` and 2 on `BuildHasher`. Implementations cover
all integer widths, bool, Option, Result, unit, one-element tuples and
pairs. A pair concatenates its fields' traces in order.

`Hash` requires `Eq`. Every implementation proves `same_trace` from
model equivalence. This matters for a key whose equality ignores a field.
The [client](../compiler/crates/testkit/tests/source-runs/convert-hash.prvb)
hashes such a key. Option and Result use the payload's proof and
prefix its trace with the variant tag.

* `trace` describes an ordered list of unsigned words. `hash` must leave
  the hasher in the state computed by `feed` from that list.
* Integer writes up to 64 bits apply one `step`. Signed values are
  sign-extended to 64 bits. Both 128-bit writes feed two words, high
  first, using the two's complement bits. A byte write feeds the bytes in
  order. `hash_slice` applies each element's trace in order without a
  length prefix. Frame variable-length fields before combining them.
* `finish` observes `digest` without changing the state. Equal traces from
  the same initial state imply equal digests. Collisions are permitted.
* `BuildHasher` names its hasher with the associated type `Output`.
  Each build starts in the state specified by `initial` on the builder
  model. Both `BuildHasher::hash_one` and the generic `std::hash::hash_one`
  return the digest of the key's trace from that initial state.

`BuildHasherDefault<H>` uses `FreshHasher::fresh`. Its contract fixes the
initial model to `H::seed()`. Proverb's `Default::default` alone makes
no promise about the returned state.

`DefaultBuilder` starts each stream at zero. The polynomial accumulator
is deterministic and intended for trusted data. It offers no defense
against deliberate collisions.

`SipHasher13::new_with_keys(k0, k1)` implements `Hasher` over Proverb
events. Each event contributes eight little-endian bytes. For example,
`write_u8(1)` contributes the same event as `write_u64(1)`. A Rust
byte-slice hash can use different framing. The checked contract specifies
the initial state, every word transition and the final digest. Resistance
to deliberate collisions relies on the algorithm, key source and trace
design.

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

1. **text**. Add shared byte views of str and a borrowed text view of a
   validated slice. Extend owned strings with fallible growth. ASCII and numeric parsers can reuse the views.
2. **fmt**. Write to a caller-provided sink. Start with integers, booleans,
   text and Debug for Option and Result. This supports useful diagnostics
   without requiring a heap for every message.
3. **collections**. Extend HashMap with borrowed key and value iterators,
   disjoint mutable lookup and a randomized builder. A binary heap can use Ord.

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
