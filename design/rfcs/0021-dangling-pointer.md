# RFC 0021: A pointer to no cell

- **Status:** draft
- **Issue:** issues/dangling-pointer.md
- **Supersedes:** none

## Summary

A container that has not allocated still has a pointer field. `Ptr<T>` is
never null (`types.ptr`), and the only source of a pointer today is an
allocation or a lent place. This RFC adds one function,
`Ptr::dangling<T>()`, whose result is a well-aligned, non-null pointer to
no cell: no permission for a cell reached through it ever exists.

Accepting this RFC authorizes the rule `mem.ptr.dangling` of
[chapter 25](../../spec/25-proposed-dangling-pointer.md), one trusted
declaration in `std::mem`, and an entry for it in the trust model. It is
the answer RFC 0020 recommends for its question V2, in a record of its
own because it touches the memory model. Nothing in it has been run.

## Motivation

`Vec::new` allocates nothing (RFC 0020):

```
pub fn new() -> (v: Vec<a, T>) gives(@(model(v) === Seq::empty())) {
    let buf = ..;                                   // a Ptr<T>, from where?
    Vec {
        buf, len: 0usize, cap: 0usize,
        block: Block::none(),                       // Block(a, buf.addr, 0): mem.alloc.block
        init:  Range::empty(),                      // Range<T>(buf.addr, 0, 0, 1): mem.empty
        spare: UninitRange::empty(),                // UninitRange<T>(buf.addr, 0, 0): mem.empty
    }
}
```

The three permissions are available from nothing at any address. The
pointer is not: nothing in the language makes a `Ptr<T>` without an
allocation.

## Design

```
// std::mem
impl<T: ?Discard> Ptr<T> {
    pub trusted "A pointer to no cell: aligned, not null, and never given a permission"
    fn dangling() -> (p: Ptr<T>)
        gives(@(aligned(p.addr, align_of<T>())), @(p.addr !== Addr::NULL));
}
```

- **In the model.** For each alignment there is one block of no bytes,
  which is never allocated and never freed. `Ptr::dangling<T>()` is the
  pointer to offset zero of the block for `align_of<T>()`. Its cell
  identity (`mem.cell.identity`) has an origin of its own with no slots.
  The block has no cells, so no step creates a permission for a nonempty
  range or a cell at it: `mem.cell.origin` creates ownership only with a
  new origin, and `as_cells` only from byte ownership, of which the block
  has none.
- **What may be done with it.** Everything that needs no cell: copy it,
  compare it, store it, and hold empty ranges and `Block(by, p.addr, 0)` at
  its address (`mem.empty`, `mem.alloc.block`). `cast` keeps its identity.
  `offset(p, 0)` is `p`. `init`, `take`, `cell_ref`, `cell_mut` and the
  range accessors need a permission for a cell, and there is none.
- **At run time.** The pointer's bits are the alignment of `T`: the lowest
  non-null address aligned for `T`. No memory is read or written through
  it. `Option<Ptr<T>>::Some(Ptr::dangling())` is not the null pointer.
- **Equality.** Two calls for one `T` return the same pointer. Whether it
  compares equal to a pointer from an allocation is a fact about placement
  (`mem.model`) that no proof can use: authority follows cell identity,
  and the dangling pointer's origin is not an allocation's.
- **It is a function, not a constant.** Its result depends on a type
  parameter, and `logic const` (RFC 0020) names logical values, not
  runtime ones.

`Vec::new` then writes `let buf = Ptr::dangling();`. Growing from no
capacity allocates a block, moves zero cells, and discards the empty block
and ranges; no step treats the dangling pointer as memory.

## Rules

| Rule | Examples |
|---|---|
| `mem.ptr.dangling` | `litmus-packages/mem-dangling/holds-empty-ranges.accept.json`, `litmus-packages/mem-dangling/write-through-it.reject.json` |

The rejected example is rejected by the existing permission lookup: no
permission for the cell is in scope, and none can be made. The rule's
claim is that nothing changes that, which is what the example shows. No
program can be rejected by `mem.ptr.dangling` alone, since the rule
grants a pointer and withholds nothing that was available before.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One associated function on `Ptr<T>`. `types.ptr` stands: the result is not null |
| Contracts, logic and proofs | The result's address is aligned and not `Addr::NULL`. Nothing else is known of it |
| Ownership and permissions | None is created. Empty ranges and an empty block at its address come from `mem.empty` and `mem.alloc.block` as at any address |
| Erasure and runtime behavior | A constant: the alignment of `T` as a pointer. No allocation, no access |
| Modules, compilation and caching | None |
| C interoperability | A dangling pointer may reach C as a `T*` with a length of zero. C17 requires a valid pointer for `memcpy` even when the length is zero; see D2 |
| Diagnostics | An access through it fails as any access without a permission does. The message may add that the pointer is `Ptr::dangling` where that is known from the source |
| Trust model and Lean model | One new trusted declaration, `trusted.dangling`: the returned pointer is aligned, not null, and reaches no cell. The Lean model gains the empty block per alignment and the proof that no permission step produces a cell in it |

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

## Prior art

Rust's `NonNull::dangling()` returns the alignment of `T` as a non-null
pointer, used by `Vec::new` and `RawVec`; its soundness rests on never
dereferencing it. Zig's `ArrayListUnmanaged` starts from an undefined
many-pointer with length zero. C has no such value: a null pointer with a
zero length is undefined for `memcpy` before C2y (N3322).

## Unresolved questions

Each is a row of the [decision issue](../../issues/dangling-pointer.md).

- **D1.** Is `Ptr::dangling` the answer, as a trusted declaration?
- **D2.** May a primitive that copies or moves `n` cells be called with a
  dangling pointer when `n` is zero? Recommended: yes in Proverb, and the
  compiler does not call the C library for a zero length. This fixes what
  `move_range` compiles to.
- **D3.** `offset(p, i)` has no stated precondition ("within the block").
  This RFC relies only on `offset(p, 0)`. The general contract is not
  decided here.

Implementation sequence: the empty block per alignment and the no-cell
proof in the Lean model; the trusted declaration in `std::mem` with its
compiler operation and trust-report entry; `Vec::new` once RFC 0020 and
the memory permissions are built.
