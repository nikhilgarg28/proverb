# 252. Proposed conversions of owned Rust containers

**Draft [RFC 0252](../design/rfcs/0252-rust-ownership.md). These rules await a decision.**
This chapter concerns programs that call Rust through the bridge in
[chapter 228](228-proposed-rust-crates.md). Chapter 248 governs printing Rust.

## Which values cross

r[rust.owned]
With Rust's library in scope (`rust.std`), a program can explicitly convert
`std::vec::Vec<T, Malloc>` to `rust::std::vec::Vec<T>` and back, and
`std::boxed::Box<T, Malloc>` to `rust::std::boxed::Box<T>` and back.
The destination's `from` takes the source by value. Each direction requires
the same `T` on both sides, with `rust::prelude::Type` and the same
representation and drop behavior under `rust.generic.bytes`. The ordinary
rights for a Rust call apply. There is no implicit conversion at a call,
assignment or return, and no such implementation for a different allocator,
a borrowed container or a slice.

These are library implementations of the common conversion trait. The draft
uses `Transmute<B>` as its working spelling. The library's `from` discharges
the trait's precondition from the owning value and the conditions below.
No source operation makes an opaque Rust value from arbitrary bytes.

r[rust.owned.parts]
A conversion consumes one whole owner and yields one whole owner of the
same allocation, without copying elements, allocating, freeing or running
a destructor. A box transfers its one initialized value. A vector transfers
its length, its capacity and the initialized elements in order. Only the
first `len` elements are initialized. The recipient alone has the right and
obligation to dispose of the storage under its own language's rules. A
conversion from Rust takes the current parts, including any changes made
in Rust. No fact about an earlier owner survives an intervening Rust call
except what its contract establishes (`rust.claims`).

An allocated block retains its provenance, exact allocation size and
alignment. Empty allocations use a non-null aligned sentinel suitable for
the receiving type. An empty vector with reserved storage keeps that
storage. A zero-sized box still owns its value. A vector of zero-sized
elements still has a length and that many elements to dispose of.

r[rust.owned.capacity]
For a vector over `Malloc` with nonzero element size the capacity times
the element size is at most the target's `isize::MAX`. A request that
would exceed the bound fails through the existing allocation failure
result and leaves the vector unchanged. The stored capacity word is at
most `isize::MAX` also for zero-sized elements, where it is zero and the
public capacity is `usize::MAX`. The bound on the stored word is a proof
field visible to `layout.spare.read`. No bit of the length is reserved.

## Which builds can use the conversion

r[rust.owned.allocator]
If a build uses a conversion under `rust.owned`, an active
`#[global_allocator]` in any Rust crate in that build is an error.
The diagnostic names the crate and points to the conversion. This includes
transitive dependencies and a declaration selecting `System` explicitly.
The check uses the resolved crates after configuration and macro expansion.
A build without these conversions has no such restriction.

r[rust.owned.target]
A conversion requires a toolchain and target for which the trust report
names the fact **Rust's System is malloc and free**. The selected Rust
allocator must be System. Both libraries must use the same allocation
domain and permit each other's blocks to be grown, shrunk and freed with
the original layout, including over-aligned blocks. Without that fact the
build rejects the conversion and names the target. A reusable library
records the requirement. The final build must check it again.

## Maps

r[rust.owned.map]
A Rust function that takes a hash map accepts the matching Rust map type,
`rust::std::collections::HashMap`. A program's own map has an independent
representation. It cannot pass as a Rust map by changing the type of its
storage. A library can offer an explicit operation that moves entries into
a new map, subject to the destination's bounds, hashing and allocation
rules. Such an operation has no constant-time or allocation guarantee.
