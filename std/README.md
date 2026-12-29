# The standard library

The crate `std` (`mod.std`), in Proverb. Its design is
[design/standard-library.md](../design/standard-library.md); which of its
names need no import is the table of `mod.prelude`.

See the [Rust API comparison and module priorities](rust-api.md) for coverage,
blocked APIs and the recommended next modules.

## Source layout

Declare a single-file module in [lib.prvb](lib.prvb) and put its contents
in `std/<module>.prvb`. `cargo xtask std` writes the explicit integer
pairs in [convert/int.prvb](convert/int.prvb). The compiler specializes
that file for 32-bit targets only when its source matches the shipped copy.
The generator keeps `prim.template` and
`range.template` beside their generated files. The two blocks of
`std::iter`, `std::ascii` and `std::num` share a directory each and have
explicit paths in the crate root.

## What is here

| Module | Holds |
|---|---|
| `option`, `result` | Value operations, defaults and scoped projections of either variant |
| `default` | Re-exports the foundation constructor trait for unit, bool, integers and Option |
| `marker` | `Drop`. `Copy`, `Discard` and `Logical` are declared by `mod.std.builtin` |
| `cmp`, `clone` | The comparison traits and `Ordering`, and `Clone` (`gen.std`) |
| `logical` | `Model`, `PartialEquiv`, and the logic functions on `Nat` that the integer methods are stated with. `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `model`, `snap` and `final` are declared by `mod.std.builtin` |
| `lifetime` | Opaque `Lifetime`, shared `Ref`, borrowed `Alive`, copy reads and shared accessors |
| `ops` | `assert`, the operator traits, the traits of calls, and `Deref` and `DerefMut` for a type that leads to another value |
| `test` | Consuming test reports, unit and Result conversions, and the Boolean `expect` helper |
| `prim` | Integer methods and the Boolean total order |
| `perm` | Checked `Charter` laws, opaque assets, and primitive shares |
| [`iter`](iter/README.md) | Lazy adapters and consumers over `Iterator::next`, plus the owning conversion `Consume::into_iter`, publicly re-exported as `std::IntoIterator` |
| [`ascii`, `num`](num/README.md) | ASCII classes and case of bytes and byte slices, and integers read from bytes |
| `slice` | [Borrowed slice signatures](../spec/slice.md), bounds predicates, shared and exclusive loans, checked writes and exact partitions |
| `array` | [Array reference iterators, ranges and borrowed steps](../spec/array.md) |
| [`mem`](mem.prvb) | Layout queries, replacement, exchange and conversions through a shared representation |
| [`heap`](heap/heap.prvb), [`alloc`](alloc.prvb) | Typed cells and runs, allocation, carving and return |
| [`boxed`](boxed.prvb), [`vec`](vec.prvb) | Linear containers, mutable access and storage reuse |
| [`borrow`](borrow.prvb) | Borrowed views, comparison and hash compatibility proofs, owned round trips and copy on write |
| [`convert`](convert.prvb) | Owned and checked conversions, identity and borrowed slice views |
| [`collections`](collections.prvb) and [implementation](collections_impl.prvb) | Logical Map, HashMap, reservation, borrowed and checked lookups, mutable values, entry insertion, removal, iteration and drain |
| [`hash`](hash.prvb) | Logical event traces, streaming hashers, keyed SipHash-1-3 and a deterministic builder |
| [`text`](text.prvb) | UTF-8 validation, character boundaries, `str::is_empty` and owned `String<A>` with explicit disposal |
| `fmt` | Planned module |

`Ptr`, `size_of` and `align_of` in `mem` are declared by
`mod.std.builtin`. What the other modules will declare waits on the
questions in [issues/std-library-gaps.md](../issues/std-library-gaps.md);
until it is written, the compiler finds those names in their modules with
no declaration (`PLANNED` in `compiler/crates/resolve/src/names.rs`,
[issues/compiler-reads-std.md](../issues/compiler-reads-std.md)), so that
programs import them from where they will be.

## Converting values and reusing storage

[`std::mem::representation`](representation.prvb) supplies
`convert<R, T, U>(x)`. The caller proves
`U::accepts(T::encoded(snap!(x)))`. A type can expose a lemma or a
constructor that discharges this from a simpler precondition. The
[checked client](../compiler/crates/elab/tests/representation.prvb)
uses a nonzero word and preserves a function-valued history.

* The source implements `Encode<R>`. It moves the actual representation
  out and proves the snapshot agrees with its logical description.
* The destination implements `Decode<R>` and `Encode<R>`. Its decoder
  consumes that representation, restores any proof fields and proves
  that encoding the result describes the same representation. A linear
  holding must travel in the value. A proof about its snapshot cannot
  supply it.
* Choose R to express what must survive. Equality in R alone says
  nothing about padding or the physical layout of a struct.

For IEEE floats, use `u32` as the representation for `f32` and `u64`
for `f64`. The [word codecs](../compiler/crates/testkit/tests/source-runs/word-codecs.prvb)
preserve every bit, including signed zero and NaN payloads. Calling
`to_bits()` on a float snapshot gives the matching unsigned snapshot.
`TotalDecode` provides the destination proof for every word.

```proverb
use std::mem::representation::{Encode, TotalDecode, convert};

let bits = 0x7fc01234u32;
let legal = f32::accepts_all(u32::encoded(snap!(bits)));
let x = convert<u32, u32, f32>(bits) # (legal);
```

`std::boxed::convert_box<R, T, U, A>(b)` converts the payload in the
same allocation. Supply the destination proof above for `Box::value`,
plus equal size and alignment. For user-defined types the layout queries
are opaque. The [Box client](../compiler/crates/testkit/tests/representation-box.prvb)
compares `size_of` and `align_of` and calls the function in the branch
where both equalities hold. The checks belong to the caller. The helper
takes the old value, converts it and writes the result with `fill`.
It does not promise a zero-instruction cast.

For other conversions, `into_parts` returns the value and a vacant box.
Use `fill` for a new value of equal size and alignment, or `release` to
return the vacancy to the original allocator.

An empty Vec supports `retype_empty<U>()` for equal element widths and
a destination alignment no stricter than the original. Both paths keep
the original allocator receipt private. Neither requires a new allocation
to change the type.

## Returning storage to an allocator

`Raw<a, n>` keeps the pointer, its location proof, the bytes, a linear
receipt and the proof `paired` that the receipt and bytes agree on alignment.
The indices already require the same base and length. The receipt holds
the machine's original birth record. Keep it while carving the bytes into
cells. A full set of empty cells and the matching `Spent` recover the bytes.

When unpacking a raw allocation, keep `paired` in scope. Reconstruct it
with `Raw { ptr, at, bytes, ticket, paired: _ }` after proving the returned
bytes kept their alignment. The standard carving and return operations
give this equality. The proof and receipt are erased. Box and Vec carry
both internally. Callers of those containers need no additional arguments.
An empty synthetic allocation returns through `forget_nothing`.

## Sharing a Heap cell and changing its type

`halves(grant)` gives two read grants for the same slot. Each works with
`p.via(&g)`. The grants can travel independently through `range`, `join`,
`split_at` and `single`. The library tracks each cell’s side privately,
so joining adjacent ranges does not require their sides to match.
Use `whole(l, r)` in either order with a proof of `l.slot === r.slot`.
Only the full grant supports mutation, taking the value or changing
the cell’s type.

The [cell example](../compiler/crates/testkit/tests/source-runs/half-reads.prvb)
reads twice and then calls `convert_at<u32, u32, f32>(a, grant, p, old)`.
The type arguments select the representation, source and destination.
The caller establishes that the pointer addresses the grant, that the
slot holds the snapshot `old`, that the decoder accepts the encoding
and that both layouts have equal size and alignment. The method takes
the actual value, retypes the empty cell and installs the decoded value.
It returns the new pointer, the decoded snapshot and a full grant for
the same location. The original allocation receipt stays with the caller.

## Logical equality

In logical code, `a == b` calls `std::logical::PartialEquiv::equiv` on
the logical values. `a != b` negates that proposition. Use `===` for
exact equality, including inside the definition of a relation.

```proverb
use std::logical::{ModelOf, PartialEquiv};

struct Record { key: u32, ignored: u32 }

impl PartialEquiv for ModelOf<Record> {
    logic fn equiv(a: Self, b: Self) -> Prop { a.key === b.key }
}

logic fn same_key(a: ModelOf<Record>, b: ModelOf<Record>) -> Prop { a == b }
```

Runtime `PartialEq` requires `ModelOf<Self>: PartialEquiv`. A function
with `T: PartialEq` can therefore compare two `ModelOf<T>` values.
A generic logical value needs its own `PartialEquiv` bound.
`Equiv` adds reflexivity. The runtime trait `Eq` requires that guarantee
on the model.

```proverb
use std::logical::{PartialEquiv, Equiv};

#[derive(Logical, Copy, PartialEquiv, Equiv)]
struct Point { x: Nat, y: Nat }

#[derive(Model, PartialEq, Eq)]
#[model(derive(PartialEquiv, Equiv))]
struct Pixel { x: u32, y: u32 }
```

The model exists even without `derive(Model)`. Its comparisons are
opt-in. List the laws you need along with their prerequisites. Each
structural derive compares matching fields or matching variant payloads
and requires its own guarantee on each component.

## How it is written

- **Declarations first.** Each function is declared with the contract the
  specification gives it. Its body is `{ .. }` until the logic and a
  backend can check and build it (`mod.std.pending`). Where the
  specification states no contract yet, the declaration has none, and the
  gap is listed in the issue above: a missing contract promises less, and
  is never trusted.
- **Generated files.** `cargo xtask std` generates the `prim.prvb` module
  from `prim.template`, the Boolean implementations in `prim-bool.template` and
  the methods only `u8` has in `prim-u8.template`.
  Tuple comparison uses `tuple/order.template` for the logical laws and
  `tuple/compare.template` to prove the direction of each runtime
  comparison.
  The helpers compare borrowed components in order and inspect the last
  component only if the prefix compared equal. `cargo xtask check` checks
  the generated files.
- **Built in.** Manifest builds load the embedded crate from `lib.prvb` and
  follow its module declarations. The primitive inherent implementations
  share the `std::prim` module. `proverb typecheck --std std` checks
  the on-disk library using the same declarations.
- **Checked.** `cargo test -p proverb-types` parses, resolves and type
  checks the package, and fails on any error; `cargo test -p
  proverb-resolve` fails if a name of the prelude is missing.

Referenced std free functions and shared reference methods with implemented
source bodies enter the same elaboration and Core checks as user functions.
A declaration with a pending body cannot supply code.

```proverb
fn read_held(n: &u32) -> u32 {
    using n.lend() as r {
        let value = r.get();
        prove(value === n);
        value
    }
}
```

Lending requires a written `using` block. For example,
`using x.lend_mut() as mut r { r.deref_mut() = 42u32; }` holds the owner
through the store. A missing method on the owner is an error. To iterate
over a borrowed collection, open the block around the loop and call the
handle's iterator method. A loop head never opens a loan or inserts an
`into_iter()` call.

Shared lending captures the held value's model. The checked read and
accessor contracts relate the result to that model. The captured model
is erased together with the key and capability.

A helper that reads a reference writes `needs(&Alive(k))`. A lending scope
can supply that borrowed capability and consumes it during cleanup. The
reference can move through generic helpers and aggregates within the
scope. `r.deref()` yields a read-only place, including for a non-Copy
referent or a slice. An alias such as `let view = &r.deref();` borrows the
capability for as long as the alias is in scope. Both build profiles erase
the capability and key. Use
`proverb build --trust-report assumptions.json` to inspect the trusted
declarations used by the build. The [lifetime task](../issues/std-lifetime-build.md)
tracks the rest of the library.

`using place.lend_mut() as mut r { … }` holds a mutable place exclusively.
`r.deref_mut()` yields a mutable place, and `r.freeze()` consumes the
exclusive reference and returns a shared one of the same lifetime.
The updated referent stays in the owner's storage. The checker forgets
stale facts about its original value. Scoped cleanup consumes `Alive(k)`
and establishes `Dead(k)` for the same key while the place is still held.
Pure logical functions can carry a proof of `Dead(k)` they receive. Owned
lending, reclaiming and returning a first-class death proof remain tracked
in the lifetime task.

[Foundation](../foundation/lifetime/api.prvb) defines `Lifetime` and `Dead`.
`std::lifetime` re-exports both and owns the sealed `Alive` capability,
the lending functions and the reference handles. The private lifetime
carrier implements the checked `Charter` laws. A
live stake is exclusive, and ended stakes can coexist. The
library creates a live share with `Share::create` and uses `Share::update`
with a proof that changing live to ended preserves validity in every frame.
The transition keeps the exact asset. The public `Lifetime`, `Alive`
and `Dead` interfaces still need to connect to this carrier.

`std::perm::Charter` lets a source implementation prove the laws of its
logical type, including `valid_empty`. Generic pure logical functions can
call those laws through a `Charter` bound. `Asset<R>` retains its carrier
type in logical signatures. An erased `logic fn` can take
`Share<R>(asset, value)` by value or shared borrow, take it through `needs`,
and return owned shares and checked logical results. A named result tuple
can give the asset for a returned share and a proof about an earlier
logical result. Calls between these helpers carry the selected `Charter`
witness. Pass share requirements explicitly using `# (..)`.

A share helper can call `Share::create(value, valid)` to obtain a fresh
asset and its owned share. The validity proof uses the checked
`Charter` implementation for the value's type. `Share::split(a, b, share)` consumes a combined share and returns its two
stakes. `Share::join(first, second)` combines owned shares from one
asset. `Share::update(share, value, frame)` consumes a share and
returns the new stake when the frame proof checks.
`Share::validate(&share)` gives a validity proof for the stake.
`Share::validate_two(&first, &second, distinct)` gives a validity proof
for the join of distinct borrowed stakes at one asset. A free
runtime function can call these operations and share helpers in
statements and bindings, including in branches and loops. The lifetime
task tracks runtime snapshots and general permission wrappers. A
source permission step with only borrowed `Alive` requirements
erases at its call site. Its caller fixes each lifetime key
before looking for a permission of the exact type.

## Type/numeric reconciliation status

The integer template now states the finite-width contracts for signed and
unsigned shifts, counts, rotations, byte permutations and LE/BE/NE byte
conversion. Signed wrapping explicitly normalizes a Euclidean remainder;
it does not reuse truncating `%` on negative intermediates. Saturating
shifts are absent. `logical::count_finite` has an ordinary terminating
recursive definition used by the public population-count contracts; it is
not a trusted declaration. The Lean integer model independently executes
the accepted edge/width matrix. Source logical definitions and runtime
`{ .. }` bodies still await full core/proof checking.

On-disk generated size files use 64 bits and byte contracts use little
endian. Package loading specializes the exact shipped generated sources
from the same template for the selected width and endianness, preserving
file and declaration identity. A supplied library whose generated sources
have been edited retains its own declarations; no textual rewriting is
applied to arbitrary replacement code.

Option and Result now contain ordinary conditional comparison bodies, with
None before Some and Ok before Err independently of enum declaration order.
Frontend checks are not verification of these generic implementations.
Checked unbounded-arity tuple implementation generation and all generic
conversion pairs still require the generic-core/RFC 0003 streams. These
gaps remain open in the reconciliation task and std-library issue.

## Unit tests

Run `proverb test --std` from the checkout. To keep test sources out of
the embedded library, declare a separate file from its parent module.

```proverb
#[cfg(test)]
mod tests;
```

Put ordinary `#[test]` functions in that file, or in modules that it
declares when there are many, as [slice/tests.prvb](slice/tests.prvb)
does. See [test/tests.prvb](test/tests.prvb). Only files selected from
`lib.prvb` with tests disabled are embedded. Inline test text in a production
file would still be part of that file.

A test in std sees what is private to its module and cannot show that
something is refused. Programs that have only std's public contracts are
in the compiler's
[source-runs](../compiler/crates/testkit/tests/source-runs), such as
`slice-contracts.prvb`, and calls that the contracts must exclude are in
[std-refusals](../compiler/crates/testkit/tests/std-refusals).
