# RFC 0252: Move a vector or box between Proverb and Rust

- **Status:** draft
- **Issue:** issues/rust-owned-conversions.md
- **Supersedes:** none

## Summary

A program calling Rust can give Rust an allocation it already owns and
take one back. It writes the conversion at the point where ownership
changes. This proposal covers `Vec` and `Box` over `Malloc`, in builds
where the two allocators are known to agree. It proposes library
implementations of the common conversion trait. It adds no compiler cast.

[Chapter 252](../../spec/252-proposed-rust-ownership.md) contains the proposed
rules. The design needs review, a decision on the common trait, and evidence
for the trust boundary. No implementation or new trusted operation is
authorized by this draft.

## Motivation

A program has already read a million numbers into its vector. A Rust
library takes a vector by value, may sort or grow it, and returns a vector.
Copying both ways would make the cost of calling the library depend on the
size of the input even if the library did nothing.

```proverb-loose
use rust::std::vec::Vec as RustVec;
use rust::prelude::Rust;

fn round_trip(v: Vec<u32, Malloc>) -> Vec<u32, Malloc> needs(&Rust) {
    let r: RustVec<u32> = RustVec::from(v);
    Vec::from(r)
}
```

The program can put a call between the two conversions. The final
`Vec::from` takes what that call actually returns. It cannot assume the
original pointer, length, order or elements.

## Design

### One trait in the library

```proverb-loose
use std::boxed::Box;
use rust::std::boxed::Box as RustBox;
use rust::prelude::Rust;

fn send(b: Box<u32, Malloc>) -> RustBox<u32> needs(&Rust) {
    RustBox::from(b)
}
```

Use the conversion trait being designed for representations. The following
names describe the interface this RFC needs. They are provisional. This RFC
does not declare another trait, change the meaning of `IntoBytes`, or give
a program a way to implement a cast by fiat.

```text
A implements Transmute<B>
    when(x: Snap<A>) -> Prop
    becomes(x: Snap<A>, y: Snap<B>) -> Prop
    transmute(self) -> (out: B)
        needs the proof of when(snap!(self)) and the rights for the operation
        gives the proof of becomes(snap!(self), snap!(out))
```

For each pair, the destination's ordinary library function `from` calls
that implementation. Its precondition follows from ownership of a whole
source, the element bound and the build checks. There is no conversion by
inference. An implementation for `A` to `B` supplies neither a reverse
operation nor one for a nested type. Both directions here are explicit
implementations. The trait design must accommodate the `&Rust` requirement
without imposing it on unrelated conversions.

For a box, `becomes` relates the same allocated cell and its initialized
value. For a vector it relates the same block, capacity, length, and each
element of the initialized prefix. This is a relation at the instant of
transfer. The library can keep the Rust side opaque. It provides no
inspection of a Rust snapshot and no postcondition for a subsequent
foreign call (`rust.claims`). In particular, safe Rust may take or forget a
value. The element must meet `rust.generic.types`, including the rules for
drop rights. Passing a linear permission inside a vector is still forbidden.

### What moves

The operation does constant work. A vector transfers a pointer, length and
capacity through the two libraries' constructors and destructors for raw
parts. A box transfers a pointer. Neither operation reads spare elements.
Keep the allocation live throughout. A move invalidates the source before
the destination can be used, and the transfer must have no exit that leaves
two destructors or loses an obligation. Return from Rust establishes a new
Proverb owner for the current storage. If Rust reallocated, the old receipt
cannot be reused. A reserved but empty vector has a block to transfer.

The implementation should use Rust's public raw parts operations even
when the two headers happen to have identical bytes. Matching sizes alone
cannot establish field order, validity, provenance, allocator identity or
the authority to free. The bridge already checks the representation of
`T` under [RFC 0234](0234-generic-rust-functions.md). A vector of Proverb
vectors cannot become a vector of Rust vectors by changing the outer
header. A tuple or an option that the bridge would normally translate by
value must also keep its exact element representation here.

### Capacity and zero-sized values

For a nonzero width prove `cap * width <= isize::MAX` with mathematical
multiplication. Check the requested minimum before any allocation or move.
If geometric growth alone exceeds the limit, try the minimum. Carry the
bound through construction, growth, storage reuse and the import from Rust.
Keep a direct proof about the stored word so [RFC 0219](0219-niches-from-proofs.md)
can use it. Verify each target's chosen spare value and offset against
the pinned Rust toolchain. Equal sizes of the two options do not establish
that their tags agree.

A vector of zero-sized elements has room for `usize::MAX` values. Store
zero in the capacity word, derive the public capacity from the width, and
keep the actual length. A zero-byte block grants no right to free a
sentinel. A zero-sized element can still have a destructor. A box has one
such obligation and a vector has one per live element.

### Three independent allocator checks

1. The type specifies `Malloc`. An arena backed by `Malloc` still owns
   its suballocations. Even an empty vector from that arena cannot convert.
2. Check the whole resolved Rust build for an active `#[global_allocator]`.
   Ask rustc about the configured crates, including dependencies and macro
   output. An attribute in a transitive crate named `pool` should produce
   an error such as “cannot convert this vector because crate `pool`
   selects the global allocator”. Point to the call and, when available,
   to the selection. Suggest moving the elements into a fresh Rust vector.
   Code without a conversion can still select its allocator.
3. Require a positive result for the target, runtime and exact Rust release.
   On an unknown combination reject the conversion. Absence of an attribute
   alone says too little about the default allocator.

A library using the operation carries the requirement to its final link.
The resolution, configured allocator choices, toolchain, target and
compatibility record are inputs to checking and to reuse of compiled code.
Changing a feature in a dependency must invalidate an earlier approval.
Apply the check before execution in development, release and live sessions.

### Trust and permissions

On acceptance, add two narrowly scoped entries to the trust model.

* **Rust's System is malloc and free** (`assumed.rust-system-malloc`).
  On a listed configuration the actual default Rust allocator and
  Proverb's `Malloc` use compatible allocation, reallocation and release
  operations in both directions. This includes alignment, allocator
  metadata, allocation size, provenance and the same runtime instance.
  A Unix target name or a successful test run cannot establish this.
  Audit the pinned implementation and its contracts for every configuration.
  Leave the list empty until that evidence exists.
* **Transfer of a whole allocation** (`trusted.rust-owned`). The two
  library implementations for each container exchange exactly one right
  to the live storage and initialized values for the corresponding Rust
  ownership, or the reverse. The boundary must account for the heap claim,
  initialization and allocator receipt together. No caller can request a
  claim by presenting a pointer. No user-defined implementation gains this
  authority.

A trusted declaration in another module that returns a sealed value or
changes one can be refused by P0290 (`env.birth`). A checked body can move
an existing permission. A proof alone cannot manufacture it. The hard
case is a block made in Rust or changed by Rust. Require a reviewed
operation at the authority for the storage, with an input consumed exactly
once, before building that direction. Do not extend the C exception for
returning boxes to arbitrary trusted declarations. Keep Rust's private
cell opaque (`rust.generic.values`).

### What the trial tells us

The [trial](../../spikes/rust-owned-trial/README.md) ran on Linux x86-64.
A temporary std module supplied all four implementations with `when` and
`becomes`. Each body took a snapshot before the move and proved that the
result held the same owner. The caller could recover the vector, including
its capacity and element, and the boxed value. Removing the bodies gave
four P0290 errors. Returning or mutating either whole container from
ordinary bodyless trusted declarations gave four more.

The Rust types in that test were stand-ins that kept a Proverb owner.
A separate Rust program recovered the same pointers through the public
raw parts operations and counted three drops. Neither test established
authority to import a Rust allocation. That remains a condition for
acceptance.

A pointer, length and capacity occupied 24 bytes. With or without a proof
on the capacity, an option around that header also took 24 bytes. The
pointer already excludes null. A **second** option distinguished the two
headers. With the proof it stayed at 24 bytes. Removing the proof made it
larger. The current Proverb vector gave 24, 24 and 32 bytes respectively.
A test for the proposed representation should check which word encodes
absence as well as checking sizes.

### Maps, references and slices

Use `rust::std::collections::HashMap` when a Rust library needs a Rust
map. Proverb can choose its own buckets, control bytes and hashing. A
separate library routine could allocate a destination and insert each
entry, with explicit behavior on duplicate keys and allocation failure.
This RFC supplies no layout conversion for maps.

Borrowed conversions wait for the compiler limitations reported as P0300
to be resolved and for a design that preserves the loan. A mutable borrow
would have to restore the current header on every exit after Rust possibly
reallocates. A shared borrow cannot supply ownership. Existing slice calls
under `rust.generic.bytes` stay available.

## Rules

| Rule | Examples |
|---|---|
| `rust.owned` | `litmus-packages/rust-owned/different-elements.reject.json`, `litmus-packages/rust-owned/explicit.accept.json`, `litmus-packages/rust-owned/implicit.reject.json`, `litmus-packages/rust-owned/other-allocator.reject.json` |
| `rust.owned.allocator` | `litmus-packages/rust-owned/default.accept.json`, `litmus-packages/rust-owned/transitive.reject.json`, `litmus-packages/rust-owned/without-conversion.accept.json` |
| `rust.owned.capacity` | `litmus-packages/rust-owned/large-stored.reject.json`, `litmus-packages/rust-owned/zero-stored.accept.json` |
| `rust.owned.map` | `litmus-packages/rust-owned/own-map.reject.json`, `litmus-packages/rust-owned/rust-map.accept.json` |
| `rust.owned.parts` | `litmus-packages/rust-owned/box.accept.json`, `litmus-packages/rust-owned/reserved.accept.json`, `litmus-packages/rust-owned/second-owner.reject.json` |
| `rust.owned.target` | `litmus-packages/rust-owned/certified.accept.json`, `litmus-packages/rust-owned/unverified.reject.json` |

The package cases are proposed outcomes. The files named `target.txt`
and `candidate.txt` describe the environment or implementation being
judged. The repository checker can parse the source but cannot test those
properties.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Four directed implementations, exact element identity, no blanket conversion |
| Contracts, logic and proofs | A relation at transfer time and a stored capacity bound, no new facts about arbitrary Rust calls |
| Ownership and permissions | Consume one owner, respect the element drop contract and the ordinary Rust rights |
| Erasure and runtime behavior | Only the header moves. Drop, growth and reuse operate on the recipient's allocation |
| Modules, compilation and caching | RFC 0249 supplies the names. A dependency can invalidate the allocator check |
| C interoperability | No new C signature or permission to return a sealed type |
| Diagnostics | Distinguish an unsupported element or allocator type, a crate selecting an allocator, and missing target evidence |
| Trust model and Lean model | Model the transfer of the right before implementing the library and bridge. The external allocator fact needs a separate audit |

[RFC 0248](0248-readable-rust.md) lets the final Rust program choose an
allocator. Its `rustout.copy-allocation` requires a fresh allocation when
crossing storage domains. Applying this proposal there would conflict with
that rule. Keep the existing restriction on printed Rust. The decision
about [supplying Malloc for drop](../decisions/rust-drops-may-use-malloc.md)
does not certify interchangeability. The [derive requirement](../decisions/transmute-needs-a-derive.md)
still applies to ordinary byte conversions. This proposal grants no byte
trait to a type that owns a block.

## Alternatives

* **Move each element.** Works across allocators. The receiver needs a
  second block and the operation takes linear time.
* **Share the header layout.** Useful for compact options, but Rust can
  reorder private fields. An equal layout also leaves the transfer of
  claims and the allocation contract unresolved.
* **Check capacity at the boundary.** A fallible `try_from` can return the
  original vector intact. It complicates callers and does not give the
  layout algorithm a bound on every stored capacity.

## Prior art

Rust documents the exact layout and ownership requirements of
[`Vec::from_raw_parts`](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.from_raw_parts)
and [boxed values](https://doc.rust-lang.org/std/boxed/index.html#memory-layout).
Its [System documentation](https://doc.rust-lang.org/std/alloc/struct.System.html)
warns that using the backing allocator directly can bypass extra work.
A passing experiment cannot turn this into a portable guarantee.
[The raw parts experiment](https://github.com/nikhilgarg28/proverb/pull/1330)
exercises the idea on one platform. It supplies no guarantee about another
target or the proof obligations of a checked program.

## Unresolved questions

[The decision issue](../../issues/rust-owned-conversions.md) compares a
bounded representation, a fallible transfer and element moves. Prefer the
bounded representation if every construction path can carry the proof
and the authority for the allocation can express the transfer. Keep
unverified configurations disabled. The common trait and this trust
boundary both need review before implementation.

1. Settle the common library interface and model the transfer in Lean.
   Reject a second owner, a forged receipt and a changed element type.
2. Prove the byte and capacity bounds. Compare the option's size and
   actual spare word for empty, reserved, populated and zero-sized vectors
   with the selected rustc. Remove the proof to check the test fails.
3. Audit each allocator configuration before enabling it. Test both
   directions, growth, shrinking, over-alignment and a counted destructor.
   Change a dependency to select an allocator, then remove the selection.
   Compare rejection and recovery in fresh and incremental builds.
4. Exercise the four conversions through actual Rust calls, including
   reallocation, abandonment in Rust and return of a different block.
   Count allocations and verify that the transfer itself does none.
