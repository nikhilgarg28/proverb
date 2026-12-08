# RFC 0021: A pointer to no memory

- **Status:** proposed
- **Issue:** issues/dangling-pointer.md
- **Supersedes:** none

## Summary

A container that has not allocated still has a pointer field. `Ptr<T>` is
never null (`types.ptr`), and the only source of a pointer today is an
allocation or a lent place. This RFC adds one function,
`Ptr::dangling<T>()`, whose result is a well-aligned, non-null pointer to
no memory: no permission for a byte, or for a cell of positive size,
reached through it ever exists.

Accepting this RFC authorizes the rule `mem.ptr.dangling` of
[chapter 25](../../spec/25-proposed-dangling-pointer.md), the revisions of
`mem.model`, `mem.trusted` and `mod.std.trusted` listed there, one trusted
declaration in `std::mem`, and a changed row in the trust model. It is the
answer RFC 0020 recommends for its question V2, in a record of its own
because it touches the memory model. Nothing in it has been run.

It depends on RFC 0020 (pull request 117), which holds the record of V2
and the `Vec` this pointer is for, and on RFC 0003 (accepted in pull
request 114) for `Vec<a, T>`. It should merge after both; until then the
link from its issue to `sequences-constants-vec.md` has no target on
`main`.

## Motivation

`Vec::new` allocates nothing (RFC 0020):

```
pub fn new() -> (v: Vec<a, T>) gives(@(model(v) === Seq::empty())) {
    let buf = ..;                                   // a Ptr<T>, from where?
    Vec {
        buf, len: 0usize, cap: 0usize,
        block: Block::none(buf.addr),               // Block(a, buf.addr, 0): mem.alloc.block
        init:  Range::empty(buf.addr, 0),           // Range<T>(buf.addr, 0, 0, 1): mem.empty
        spare: UninitRange::empty(buf.addr, 0),     // UninitRange<T>(buf.addr, 0, 0): mem.empty
    }
}
```

The three permissions are available from nothing at any address. The
pointer is not: nothing in the language makes a `Ptr<T>` without an
allocation.

`Block::none`, `Range::empty` and `UninitRange::empty` are written as
`examples/vec.prvb` writes them. Chapter 9 gives the rules (`mem.empty`,
`mem.alloc.block`) and names only the discarding functions; the
declarations of the creating ones belong to the build of the range
permissions and are not decided here.

## Design

```
// std::mem
impl<T: ?Discard> Ptr<T> {
    pub trusted "A pointer to no cell: aligned, not null, and never given a permission"
    fn dangling() -> (p: Ptr<T>)
        gives(@(aligned(p.addr, align_of<T>())), @(p.addr !== Addr::NULL));
}
```

- **In the model.** `mem.model` gains, for each alignment, one block of
  no bytes that exists for the whole run and is never allocated or freed.
  `Ptr::dangling<T>()` is the pointer to offset zero of the block for
  `align_of<T>()`. Each call makes a new origin with no cells and no
  ownership, which is `mem.cell.origin`'s creation of an empty region, and
  the pointer's cell identity (`mem.cell.identity`) is that origin with
  the empty path.
- **What cannot exist at it.** No byte ownership: the block has no bytes,
  and bytes come only from an allocation. So no permission for a cell of
  positive size or for a nonempty range of such cells: `as_cells` needs
  `n * size_of<T>()` bytes, and `append` and `join` need cells that
  already exist.
- **Zero-sized cells can.** For a zero-sized `T`, `as_cells` takes zero
  bytes and an alignment proof (`mem.retype`), and `mem.empty` gives zero
  bytes at any address. Until now an alignment proof came only with an
  allocation; `dangling` gives one from nothing. So
  `as_cells<()>(Ptr::dangling<u8>(), n)` makes `n` zero-sized cells at the
  dangling address with no allocation. They are a fresh region with its
  own origin and slots, they describe no bytes, and `init` and `take` on
  them touch no memory. This is what a `Vec` of a zero-sized type needs
  (RFC 0020's V3, deferred there), and it is sound for the reason
  zero-sized cells are sound anywhere: authority follows the erased cell
  identity, not the address.
- **What may be done with it.** Everything that needs no memory: copy it,
  compare it, store it, and hold empty ranges and `Block(by, p.addr, 0)`
  at its address (`mem.empty`, `mem.alloc.block`). `cast` keeps its
  identity. `offset(p, 0)` is `p`. `free` needs a `Block` of positive
  size, which only an allocator gives.
- **At run time.** The pointer's bits are the alignment of `T`: the lowest
  non-null address aligned for `T`. No memory is read or written through
  it. `Option<Ptr<T>>::Some(Ptr::dangling())` is not the null pointer.
  This assumes `align_of<T>()` is a nonzero power of two that is a valid
  address value on the target, and that the backend may form a pointer
  from that constant without an object behind it.
- **Equality.** Two calls for one `T` return pointers that compare equal.
  On a target that places objects at low addresses, or for a `T` of large
  alignment, it may compare equal to a pointer from an allocation. Both
  are facts about placement (`mem.model`) that no proof can use: the
  contract gives no fact that relates two results or a result and another
  pointer, and authority follows cell identity.
- **Copying nothing.** `move_range(src, dst, 0)` is accepted today at any
  pointers, with empty ranges, and `mem.trusted` says it is `memcpy`. C17
  makes `memcpy` with an invalid pointer undefined even for length zero.
  With a dangling pointer that call becomes reachable, so this RFC revises
  `mem.trusted`: a primitive that copies or moves `n` cells touches no
  memory and calls no C function when `n` is zero. D1 cannot be accepted
  without an answer to D2.
- **It is a function, not a constant.** Its result depends on a type
  parameter, and `logic const` (RFC 0020) names logical values, not
  runtime ones.
- **The non-null fact.** `mem.model` says no pointer has `Addr::NULL`, but
  no rule today hands a proof that fact for a given pointer. The contract
  states it so that a caller can use it; if a general rule is added
  later, the conjunct is redundant and harmless.

`Vec::new` then writes `let buf = Ptr::dangling();`. Growing from no
capacity allocates a block, moves zero cells, and discards the empty block
and ranges; no step treats the dangling pointer as memory.

## Rules

`mem.ptr.dangling` is new and proposed, in
[chapter 25](../../spec/25-proposed-dangling-pointer.md). `mem.model`,
`mem.trusted` and `mod.std.trusted` are revised as that chapter's last
section says.

| Rule | Examples |
|---|---|
| `mem.ptr.dangling` | `litmus-packages/mem-dangling/returns-the-aligned-fact.accept.json`, `litmus-packages/mem-dangling/stronger-alignment.reject.json`, `litmus-packages/mem-dangling/write-through-it.reject.json` |
| `mem.model` | `litmus-packages/mem-dangling/holds-empty-ranges.accept.json`, `litmus-packages/mem-dangling/write-through-it.reject.json` |
| `mem.trusted` | `litmus-packages/mem-dangling/moves-nothing.accept.json`, `litmus-packages/mem-dangling/stronger-alignment.reject.json` |
| `mod.std.trusted` | `litmus-packages/mem-dangling/returns-the-aligned-fact.accept.json`, `litmus-packages/mem-dangling/stronger-alignment.reject.json` |

The rule's line is what the contract grants. A caller may use the two
facts and nothing more: `stronger-alignment` claims an alignment the
contract does not give and is rejected because the claim cannot be
proved. `write-through-it` is rejected by the existing permission lookup
(`perm.find`): no `Uninit<u32>` for the cell is in scope. It is listed to
show that `dangling` adds nothing the lookup could find, not as a
rejection the new rule performs.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One associated function on `Ptr<T>`. `types.ptr` stands: the result is not null |
| Contracts, logic and proofs | The result's address is aligned and not `Addr::NULL`. Nothing else is known of it |
| Ownership and permissions | None is created. Empty ranges and an empty block at its address come from `mem.empty` and `mem.alloc.block` as at any address |
| Erasure and runtime behavior | A constant: the alignment of `T` as a pointer. No allocation, no access. A zero-length `move_range` compiles to nothing |
| Modules, compilation and caching | None |
| C interoperability | A dangling pointer may reach C as a `T*` with a length of zero through an imported function, whose contract is its author's to state. The language's own primitives do not pass it to C (D2) |
| Diagnostics | An access through it fails as any access without a permission does. The message may add that the pointer is `Ptr::dangling` where that is known from the source |
| Trust model and Lean model | One new trusted primitive, added to the list of `mem.trusted` and so to `trusted.memory`; see below |

### Trust

`design/TRUST.md` says of `trusted.memory` that "no new primitive is
trusted". This RFC adds one. If it is accepted, that row changes:

| | |
|---|---|
| Rules | The memory primitives (`mem.trusted`), which now include `Ptr::dangling` |
| What it asserts, added | `Ptr::dangling<T>()` returns a pointer whose address is aligned for `T` and is not null, in a block of no bytes, with an origin that holds no cells; a zero-length copy or move touches no memory |
| What it relies on, added | `align_of<T>()` is a nonzero power of two and a valid address value on the target; the backend forms a pointer from that constant without an object behind it and never passes it to a C library function |
| What would detect a violation | Random programs run by the interpreter; sanitizers on the compiled program |
| Discharged by | Not proved. To prove in the Lean model: with the empty blocks added, every step preserves "no byte of an empty block is owned", from which no permission for a positive-sized cell at a dangling pointer follows. Zero-sized cells there are covered by the existing treatment of zero-sized cell identities, which itself awaits reconciliation |

Nothing is added to `std` or to `design/TRUST.md` by this pull request.

## Alternatives

- **`buf: Option<Ptr<T>>`.** No new primitive, and the layout is one
  pointer. Every access then matches on the option, in the code and in
  every proof about the buffer, and the permissions' indices
  (`buf.addr`) need a case for `None`.
- **`Vec::new` takes an allocator and allocates.** Then `new` can fail,
  needs `&A::Needs`, and an empty vector costs an allocation.
- **A null `Ptr`.** `types.ptr` says a pointer is not null, and
  `Option<Ptr<T>>` relies on that for its layout.
- **A pointer from a static.** A zero-sized static per type gives an
  address, but its alignment must be that of `T` for every `T`, and
  `static` items are not generic.
- **A general "pointer from an address".** Far more than is needed, and
  it reverses "no casts between pointers and integers".
- **An unspecified address.** The rule could say only "some aligned,
  non-null address" and leave the bits to the implementation. Then
  pointer comparison of two dangling pointers is not determined by the
  specification, and the model and backend must still agree on it
  (`mem.model`). Fixing the address is the smaller thing to get right;
  it is D4.

## Prior art

Rust's `NonNull::dangling()` returns the alignment of `T` as a non-null
pointer, used by `Vec::new` and `RawVec`; its soundness rests on never
dereferencing it. Zig's `ArrayListUnmanaged` starts from an undefined
many-pointer with length zero. C has no such value: a null pointer with a
zero length is undefined for `memcpy` before C2y (N3322).

## Unresolved questions

Each is a row of the [decision issue](../../issues/dangling-pointer.md).

- **D1.** Is `Ptr::dangling` the answer, as a new trusted primitive?
  It makes zero-sized cells possible with no allocation.
- **D2.** May a primitive that copies or moves `n` cells be called with a
  dangling pointer when `n` is zero? `mem.trusted` already accepts the
  call, so "no" changes an accepted contract and "yes" changes what the
  primitive compiles to. Recommended: yes, and no C function is called
  for a zero length. D1 needs this answered.
- **D3.** `offset(p, i)` has no stated precondition, only the comment
  "within the block". `offset(Ptr::dangling(), 1)` is therefore callable
  today and would leave a block of no bytes, against `mem.model`. The
  same hole exists for every pointer; this RFC relies only on
  `offset(p, 0)` and leaves the general contract to the build of the
  range permissions. Recommended: decide it there, before `offset` is
  declared in `std`.
- **D4.** Is the run-time address fixed at `align_of<T>()`, or
  unspecified? Recommended: fixed.

Implementation sequence: the empty block per alignment and the no-cell
proof in the Lean model; the trusted declaration in `std::mem` with its
compiler operation and trust-report entry; `Vec::new` once RFC 0020 and
the memory permissions are built.
