# Custom allocators

A study of whether Proverb can support custom allocators from the ground
up: an allocator written in Proverb, standard containers that work with any
allocator, and static rejection of the usual mistakes. Everything here is
on paper. Nothing has been checked by a tool.

## Findings

1. **The design fits allocator-per-call, as in Zig, and makes it safe.** A
   container does not store its allocator; each allocating call is passed
   one. The container's type carries the allocator's identity, so passing a
   different allocator is a type error, and the container is linear, so
   forgetting to release it is a compile error. Zig finds both mistakes at
   run time, if at all.
2. **Storing the allocator in the container, as Rust does, does not fit.**
   An arena is normally shared by many containers through a reference, and
   Proverb values cannot hold references.
3. **An allocator can be written in Proverb with no trusted code** beyond
   the memory primitives. A bump arena is about forty lines. Its `free` has
   no run-time work, so releasing a container allocated in it compiles to
   nothing beyond dropping the elements.
4. **Four things are missing from the specification.** The block token
   must name its allocator. Memory needs a byte-level view and a rule for
   turning uninitialized bytes into uninitialized typed cells. Interfaces
   need logical parameters. The memory library needs a token for a set of
   cells that is not an interval.
5. **Freeing a whole arena while objects in it are still alive is a
   different mechanism.** It cannot be done with tokens alone, because the
   objects would keep tokens for freed memory. It needs the lifetime
   library and a different handle type. That is not worked out here.

## What an allocation is

Three things come back from a successful allocation: a pointer, the right to
use the bytes, and the right to give them back. The third is the block
token. Today it reads `Block(a, n)`, with the system allocator assumed.

**Proposal: the block token names its allocator.**

```
// "Allocator `by` handed out n bytes at a, and will take them back."
perm Block(by: AllocId, a: Addr, n: Nat) = Token<AllocMap>(by.loc, Frag(Map::one(a, n)));
```

`AllocId` is an opaque logical type, one value per allocator instance.
`AllocMap` is an authoritative map, the same construction as the arena
example's authoritative set: the allocator holds the map of everything it
has handed out, and each allocation's owner holds one entry. So `Block` is a
library permission built from the five token rules, not a trusted one.

For the system allocator there is a constant `SYS: AllocId`. Its entries are
minted and consumed by the trusted declarations of C's allocation functions.
For every other allocator they are minted and consumed by Update steps in
verified code.

This is also the proper form of the rule that an empty block is not
authority to free: authority is an entry in a particular allocator's map.

## Bytes and typed cells

An allocator deals in bytes. A container wants cells of `T`. The
specification's memory model has only typed cells, so it needs two
additions.

**A byte-level view.** Addresses count bytes. `Range<T>(a, lo, hi, f)`
covers the bytes from `a + lo * size_of<T>()`. `size_of<T>()` and
`align_of<T>()` are constants given by C's layout rules.

**One trusted rule, in both directions**, for memory that holds nothing:

```
logic fn as_cells<T>(p: Ptr<u8>, n: Nat)
    needs(UninitRange<u8>(p.addr, 0, n * size_of<T>()), @(aligned(p.addr, align_of<T>())))
    gives(UninitRange<T>(p.addr, 0, n))

logic fn as_bytes<T>(p: Ptr<T>, n: Nat)
    needs(UninitRange<T>(p.addr, 0, n))
    gives(UninitRange<u8>(p.addr, 0, n * size_of<T>()))
```

Both are resource steps with no run-time effect. Initialized memory is not
covered: reinterpreting a value's bytes is a separate question.

## The interface

```
struct Raw<by: AllocId> {                          // a successful allocation
    ptr: Ptr<u8>,
    size: usize,
    align: usize,
    block: Block(by, ptr.addr, size),
    bytes: UninitRange<u8>(ptr.addr, 0, size),
    aligned: @(aligned(ptr.addr, align)),
}

interface Allocator<by: AllocId> {
    fn alloc(&mut self, size: usize, align: usize) -> (r: Option<Raw<by>>)
        needs(@(size > 0 && is_pow2(align)))
        gives(@(match r { Some(m) => m.size === size && m.align === align, None => true }));

    fn free(&mut self, p: Ptr<u8>, size: usize)
        needs(Block(by, p.addr, size), UninitRange<u8>(p.addr, 0, size), @(size > 0));
}
```

The interface takes a logical parameter, the identity of the allocator that
implements it. That is new: so far only structs take logical parameters.

`free` cannot be called with memory from another allocator, because the
block token would have the wrong identity. It cannot be called twice,
because the token is consumed. It cannot be skipped, because the token is
linear.

## The system allocator

```
struct System;                                     // zero-sized; anyone may make one

import "stdlib.h" {
    trusted "C aligned_alloc: size bytes aligned to align, or null"
    fn aligned_alloc(align: usize, size: usize) -> Option<Raw<SYS>>;

    trusted "C free: releases a block obtained from aligned_alloc"
    fn free(p: Ptr<u8>)
        needs(Block(SYS, p.addr, n), UninitRange<u8>(p.addr, 0, n), @(n > 0));
}

impl Allocator<SYS> for System {
    fn alloc(&mut self, size: usize, align: usize) -> Option<Raw<SYS>> { aligned_alloc(align, size) }
    fn free(&mut self, p: Ptr<u8>, size: usize) { free(p) }
}
```

Replacing the process-wide allocator is a link-time matter, since these are
C symbols.

## A bump arena, written in Proverb

```
struct Bump<a: AllocId, up: AllocId> {             // a: its own identity; up: where its region came from
    base: Ptr<u8>,
    cap: usize,
    used: usize,
    live: Map<Addr, Nat>,                          // logical: what is handed out
    returned: Set<Nat>,                            // logical: byte offsets given back or skipped
    region: Block(up, base.addr, cap),
    rest:   UninitRange<u8>(base.addr, used, cap),
    stash:  UninitCells<u8>(base.addr, returned),  // bytes given back, in any order
    auth:   Token<AllocMap>(a.loc, Auth(live)),
    tiles:  @(partition(returned, spans(live, base.addr), cap, used)),
}

impl<a: AllocId, up: AllocId> Allocator<a> for Bump<a, up> {
    fn alloc(&mut self, size: usize, align: usize) -> Option<Raw<a>> {
        let start = align_up(self.used, align);
        if start > self.cap || size > self.cap - start { return None; }
        let (pad, tail) = split_at(self.rest, start);           // alignment padding
        let (bytes, rest) = split_at(tail, start + size);
        let p = self.base.offset(start);

        // Ledger: one more entry. Update Auth(live) to Both(live + p, {p}), then split.
        let grown = self.live.insert(p.addr, size);
        let (auth, block) = split(update(self.auth, Both(grown, Map::one(p.addr, size)), ..));

        let kept = absorb(self.stash, pad);                     // the padding joins the stash
        self.returned = self.returned.union(span(self.used, start));
        self.used = start + size;
        self.live = grown;
        self.rest = rest;
        self.stash = kept;
        self.auth = auth;
        self.tiles = ..;
        Some(Raw { ptr: p, size, align, block, bytes: rebase(bytes), aligned: _ })
    }

    // No run-time work. The bytes join the stash and the entry leaves the ledger.
    fn free(&mut self, p: Ptr<u8>, size: usize)
        needs(block: Block(a, p.addr, size), bytes: UninitRange<u8>(p.addr, 0, size), @(size > 0))
    {
        let shrunk = self.live.remove(p.addr);
        let auth = update(join(self.auth, block), Auth(shrunk), ..);
        let kept = absorb(self.stash, bytes);
        self.returned = ..;
        self.live = shrunk;
        self.stash = kept;
        self.auth = auth;
        self.tiles = ..;
    }
}

impl<a: AllocId, up: AllocId> Bump<a, up> {
    logic fn outstanding(self) -> Nat { self.live.len() }

    // The only way to end an arena. Nothing allocated from it may remain.
    fn destroy<P: Allocator<up>>(self, parent: &mut P)
        needs(@(self.outstanding() === 0))
    {
        // live is empty, so by `tiles` the stash and the rest cover every byte.
        let whole = cells_to_range(join_cells(self.stash, self.rest), ..);
        parent.free(self.base, self.cap) # (self.region, whole);
    }
}
```

What this shows:

- **No trusted code.** The arena uses range splitting, the token rules and
  the parent's `free`.
- **`free` is erased.** Its body is resource steps and assignments to
  logical fields. A caller pays nothing at run time.
- **Why the stash is a set of cells.** Allocations come back in any order,
  so the returned bytes are not an interval. A range token cannot describe
  them. `UninitCells<T>(a, S)` is the same heap resource indexed by a set of
  offsets, with `UninitRange` as the interval case. It is derivable in the
  memory library; it is not in the specification yet.
- **The cost is in the proofs.** `tiles` says the returned bytes, the live
  spans and the unused tail partition the region. Re-establishing it in
  `alloc` and `free` is set reasoning that I have marked `..` and not
  written. It is written once, by the allocator's author.

## A container over any allocator

```
struct VecIn<a: AllocId, T> {
    buf: Ptr<T>,
    len: usize,
    cap: usize,
    block: Block(a, buf.addr, cap * size_of<T>()),
    init:  Range<T>(buf.addr, 0, len, 1),
    spare: UninitRange<T>(buf.addr, len, cap),
}

impl<a: AllocId, T> VecIn<a, T> {
    fn new() -> VecIn<a, T> { .. }                             // allocates nothing

    fn push<A: Allocator<a>>(&mut self, alloc: &mut A, x: T) -> Result<(), T> { .. }

    fn at(&self, i: usize) -> &T                               // no allocator needed
        needs(@(i < self.len()))
    { .. }

    // The only way to end a VecIn.
    fn deinit<A: Allocator<a>>(self, alloc: &mut A) { .. }
}
```

`VecIn` holds a linear token and has no `Drop`, so it is linear: every one
must be passed to `deinit`. It is three words, the same as a vector that
knows nothing of allocators.

The vector for everyday use wraps it and needs no new rule:

```
struct Vec<T> { inner: VecIn<SYS, T> }

impl<T> Vec<T> {
    fn push(&mut self, x: T) { self.inner.push(&mut System, x).or_abort() }
}

impl<T> Drop for Vec<T> {
    fn drop(&mut self) { self.inner.deinit(&mut System); }     // drop may move fields out
}
```

## What is rejected

```
fn demo() {
    let mut sys = System;
    let (a, mut arena) = Bump::new(&mut sys, 1 << 20).or_abort();
    let (b, mut other) = Bump::new(&mut sys, 4096).or_abort();

    let mut v: VecIn<a, u32> = VecIn::new();
    v.push(&mut arena, 1).or_abort();

    v.push(&mut other, 2);          // reject: Bump<b, SYS> is not an Allocator<a>
    arena.destroy(&mut sys);        // reject: outstanding() is 1; v still holds its block

    v.deinit(&mut arena);           // accept; for u32 this compiles to nothing
    v.push(&mut arena, 3);          // reject: v was moved into deinit

    arena.destroy(&mut sys);        // accept: outstanding() is 0, by linear arithmetic over the calls
    other.destroy(&mut sys);
}                                   // omitting either destroy is an error: an arena is linear
```

| Mistake | Rust | Zig | Proverb |
|---|---|---|---|
| Free with the wrong allocator | Undefined behaviour, in `unsafe` code | A run-time bug | Type error |
| Forget to release a container | Not possible; `Drop` runs | A leak, found by a testing allocator | Compile error |
| Use after release | Not possible | A run-time bug | Use of a moved value |
| Destroy an arena with live objects | Rejected by lifetimes | A run-time bug | Compile error |
| Bug inside an allocator | Unchecked: allocators are `unsafe` | Unchecked | Checked against the token rules |

Rust avoids the middle three by storing the allocator in the container and
tying arena references to lifetimes. That is the design that needs a
reference inside every container.

## Freeing a whole arena at once

The arena above must have every allocation returned before it is destroyed.
The returns cost nothing at run time, but each must be written, and a
container of a million nodes must be walked to return them. The usual reason
to use an arena is to avoid that walk.

Dropping the walk means freeing memory while objects still hold tokens for
it, which tokens alone must not allow. The sound form is the lifetime
library's: the region is lent for a lifetime, objects in it are usable only
while the lifetime is alive, and when it ends the Reclaim rule returns the
whole region. Objects would be held through a handle such as
`ArenaBox<k, T>`, not through raw tokens, so `VecIn` as written would not
work inside such an arena. Values with destructors could not be abandoned
there.

This needs its own study. The open question is whether one container
definition can serve both kinds of arena.

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| A1 | The block token names its allocator, as a library permission over an authoritative map; `SYS` entries come from the trusted C declarations | Yes. It replaces `mem.block` and `mem.block.authority` |
| A2 | A byte-level memory model, `size_of` and `align_of`, and the trusted rule between uninitialized bytes and uninitialized cells | Yes. Nothing else lets an allocator be written |
| A3 | An interface may take a logical parameter of an opaque type | Yes |
| A4 | Library convention: each container exists as `XIn<a, ..>`, linear, with the allocator passed per call, and as `X<..>`, a wrapper over the system allocator with `Drop` | Yes |
| A5 | Explicit-allocator methods return a `Result` on allocation failure; the wrappers abort | Yes |
| A6 | `UninitCells<T>(a, S)`, a token for a set of cells, in the memory library | Yes |
| A7 | Arenas freed all at once, through the lifetime library | A separate study |

## Not done

- The proofs marked `..`, in particular `tiles`. They are set identities
  and I expect them to be long.
- `VecIn::push` and `deinit` in full. They are the Vec study's code with
  `as_cells` and `as_bytes` around the allocator calls.
- Reallocation in place.
- How `cap * size_of<T>()` behaves under the hole, which treats a product
  of two unknowns as an atom.
