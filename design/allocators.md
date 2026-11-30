# Custom allocators

- **Status:** study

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
5. **Freeing a whole arena without walking it needs two small additions.**
   A walk that is erased costs nothing. Making it erasable needs a derived
   type for "what a value holds" and one trusted step. The alternative,
   through the lifetime library, would need a second definition of every
   container.

## What an allocation is

Three things come back from a successful allocation: a pointer, the right to
use the bytes, and the right to give them back. The third is the block
token. Today it reads `Block(a, n)`, with the system allocator assumed.

**Proposal: the block token names its allocator.**

```
// "Allocator `by` handed out n bytes at a, and will take them back."
perm Block(by: AllocId, a: Addr, n: Nat) = Token<AllocMap>(by.loc, frag(Map::one(a, n)));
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
struct Raw<by: AllocId>: !Discard {                        // a successful allocation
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
    trusted "C17 aligned_alloc: size bytes aligned to align, or null"
    fn aligned_alloc(align: usize, size: usize) -> (r: Option<Ptr<u8>>)
        needs(@(size > 0 && is_pow2(align)))
        gives(Block(SYS, base(r), got(r, size)),
              UninitRange<u8>(base(r), 0, got(r, size)),
              @(r.is_some() ==> aligned(base(r), align)));

    trusted "C free: releases a block obtained from aligned_alloc"
    fn free(p: Ptr<u8>)
        needs(Block(SYS, p.addr, n), UninitRange<u8>(p.addr, 0, n), @(n > 0));
}

logic fn base(r: Option<Ptr<u8>>) -> Addr { match r { Some(p) => p.addr, None => Addr::NULL } }
logic fn got(r: Option<Ptr<u8>>, n: Nat) -> Nat { match r { Some(_) => n, None => 0 } }

impl Allocator<SYS> for System {
    fn alloc(&mut self, size: usize, align: usize) -> Option<Raw<SYS>> {
        let r # (block, bytes, aligned) = aligned_alloc(align, size);
        match r {
            Some(ptr) => Some(Raw { ptr, size, align, block, bytes, aligned: aligned(_) }),
            None => {
                Block::discard_none(block);                // Block(SYS, _, 0): no allocation
                UninitRange::discard_empty(bytes);
                None
            }
        }
    }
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
    auth:   Token<AllocMap>(a.loc, auth(live)),
    tiles:  @(partition(returned, spans(live, base.addr), cap, used)),
}

impl<a: AllocId, up: AllocId> Allocator<a> for Bump<a, up> {
    fn alloc(&mut self, size: usize, align: usize) -> Option<Raw<a>> {
        let start = align_up(self.used, align);
        if start > self.cap || size > self.cap - start { return None; }
        let (pad, tail) = split_at(self.rest, start);           // alignment padding
        let (bytes, rest) = split_at(tail, start + size);
        let p = self.base.offset(start);

        // Ledger: one more entry. Update auth(live) to both(live + p, {p}), then split.
        let grown = self.live.insert(p.addr, size);
        let (auth, block) = split(update(self.auth, both(grown, Map::one(p.addr, size)), ..));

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
        let auth = update(join(self.auth, block), auth(shrunk), ..);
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
struct VecIn<a: AllocId, T: ?Discard>: !Discard {
    buf: Ptr<T>,
    len: usize,
    cap: usize,
    block: Block(a, buf.addr, cap * size_of<T>()),
    init:  Range<T>(buf.addr, 0, len, 1),
    spare: UninitRange<T>(buf.addr, len, cap),
}

impl<a: AllocId, T: ?Discard> VecIn<a, T> {
    fn new() -> VecIn<a, T> { .. }                             // allocates nothing

    fn push<A: Allocator<a>>(&mut self, alloc: &mut A, x: T) -> Result<(), T> { .. }

    fn at(&self, i: usize) -> &T                               // no allocator needed
        needs(@(i < self.len()))
    { .. }

    // The only way to end a VecIn.
    fn deinit<A: Allocator<a>>(self, alloc: &mut A) needs(@(self.len == 0)) { .. }
}
impl<a: AllocId, T> VecIn<a, T> {
    fn clear(&mut self) gives(@(final(self).len == 0)) { .. }      // only where elements may be let go
}
```

`VecIn` holds a linear token and has no `Drop`, so it is declared
`!Discard`: every one must be passed to `deinit`. It is three words, the
same as a vector that knows nothing of allocators.

The vector for everyday use wraps it and needs no new rule:

```
struct Vec<T> { inner: VecIn<SYS, T> }

impl<T> Vec<T> {
    fn push(&mut self, x: T) { self.inner.push(&mut System, x).or_abort() }
}

impl<T> Drop for Vec<T> {
    fn drop(&mut self) { self.inner.clear(); self.inner.deinit(&mut System); }     // drop may move fields out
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

    v.clear();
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
The returns cost nothing at run time, but a structure of a million nodes
would have to be walked to make them. The usual reason to use an arena is
to avoid that walk.

There are two ways to avoid it. The second needs less.

### Through the lifetime library

The region is lent for a lifetime. Objects in it are usable only while the
lifetime is alive, and when it ends the Reclaim rule returns the whole
region. This is how Rust's arena crates work.

The cost is that an object in such an arena does not hold plain memory
tokens; it holds tokens wrapped in a borrow, which must be opened with
`Alive(k)` at every use. `VecIn` as written holds plain tokens, so every
container would need a second, borrow-wrapped definition. That doubles the
library.

### By an erased walk

The walk is the problem only because it runs. If it is erased, it is free.

`Bump::free` is already erased: it moves tokens and updates logical fields.
What is missing is a way to reach the tokens of values that are sitting in
memory without reading that memory. Two additions give it.

**`Held<T>`: what a value of `T` holds.** A logical type derived from `T` by
the compiler, as `Snap<T>` is. Where `Snap<T>` keeps the data and describes
the permissions, `Held<T>` keeps the permissions and drops the data: a
scalar or pointer field becomes nothing, a permission field stays, and a
struct or enum is taken field by field. `held(x)` turns an owned runtime
value into its `Held`, consuming `x`. It compiles to nothing.

**One trusted step, `abandon`.** It takes the permission for an initialized
cell and gives back the cell as uninitialized, plus what the stored value
held.

```
logic fn abandon<T>(p: Ptr<T>) -> (h: Held<T>)
    needs(cell: PointsTo<T>(p.addr, 1))
    gives(Uninit<T>(p.addr), @(describes(cell.value, h)))
```

It is `take` followed by taking the value apart and discarding its data,
with the read left out. A read whose result is discarded has no effect, so
leaving it out is sound.

Three cases, from simplest to hardest, show what is erased.

**One box of a `u32`.** The ordinary release reads the value out of the
cell, drops it, and returns the cell to the arena. In a bump arena the last
step is bookkeeping, and dropping a `u32` is nothing, so the only
instruction is a read whose result is unused. The erased release has no
read:

```
// h = held(b): { block: Block(a, p, 4), cell: PointsTo<u32>(p, 1) }
let nothing = abandon(b.ptr) # (h.cell);       // Held<u32> is empty; the cell is now Uninit
book.free(h.block, as_bytes(..));              // the entry leaves the arena's ledger
```

**A vector of a million `u32`.** The ordinary release pops each element in
a loop. The erased release is three steps and no loop, because a `u32`
holds nothing: the initialized range becomes uninitialized as a whole, is
joined with the spare capacity, and goes back with the block.

**A linked structure.** Each node holds the tokens for the next. The
ordinary release follows the pointers, which is a loop that reads memory.
The erased release follows the same structure in the logic. The checker
already knows what each cell contains, because a cell's token carries the
stored value as its state; it does not need the machine to read it.

The linked case is a recursive resource step, written once per type:

```
struct Cell<a: AllocId> { val: u32, next: Option<BoxIn<a, Cell<a>>> }

#[decreases(count(h))]
logic fn dissolve<a: AllocId>(h: Held<Option<BoxIn<a, Cell<a>>>>, book: &mut Book<a>)
    gives(@(final(book).outstanding() + count(h) === book.outstanding()))
{
    match h {
        None => {}
        Some(b) => {
            let inner = abandon(b.ptr) # (b.cell);         // Held<Cell<a>>; the cell is now Uninit
            book.free(b.block, as_bytes(..));              // the erased free, on the arena's logical part
            dissolve(inner.next, book);
        }
    }
}

fn build_and_free(sys: &mut System) {
    let (a, mut arena) = Bump::new(sys, 1 << 20).or_abort();
    let mut list: Option<BoxIn<a, Cell<a>>> = None;
    let mut all: @(arena.outstanding() === count(list)) = _;
    for i in 0..1000 {
        list = Some(BoxIn::new(&mut arena, Cell { val: i, next: list }).or_abort());
        all = _;                                           // both sides grew by one
    }
    arena.release(list);        // erased: dissolve(held(list), ..). No code runs.
    arena.destroy(sys);         // outstanding() === 0, from `all` and dissolve's contract
}
```

At run time `build_and_free` allocates a thousand cells by bumping a
counter and then makes one call to the parent's `free`. The proof that
nothing is left is checked at compile time.

What this needs:

- `Held<T>` and `held(x)` in the language.
- `abandon` among the trusted memory primitives.
- The arena's bookkeeping gathered into one logical part (`Book<a>`) so
  that `free` is a resource step on it and can be called from erased code.
- A convention: every method that takes an allocator states how the
  allocator's outstanding count and the container's own block count moved.
  That is what lets `all` be re-established by the hole.
- A `dissolve` for each type. It is structural, so the mechanism that
  derives `Eq` and `Ord` could derive it.

What it does not do:

- **It skips destructors.** A value with a `Drop` that does more than free
  memory (closing a file) is abandoned without running it. That is the same
  as in Zig's and Rust's arenas. A value of a type declared `!Discard` cannot
  be abandoned: its `Held` is linear and nothing discharges it, so the
  compiler rejects the release.
- **It is not proved sound here.** The argument for `abandon` is the one
  sentence above.

The erased walk is the better fit. It keeps one definition of each
container, keeps the lifetime library out of allocation, and its cost is
proof text in the library, not machinery in every user's code.

## One vector type or two

The everyday vector, bound to the system allocator and freed by `Drop`, is a
wrapper:

```
struct Vec<T> { inner: VecIn<SYS, T> }

impl<T> Vec<T> {
    fn push(&mut self, x: T) { self.inner.push(&mut System, x).or_abort() }
    fn as_in(&self) -> &VecIn<SYS, T> { self.inner }
    fn into_in(self) -> VecIn<SYS, T> { .. }
}

impl<T> Drop for Vec<T> {
    fn drop(&mut self) { self.inner.clear(); self.inner.deinit(&mut System); }     // drop may move fields out
}
```

The alternative was one type generic over the allocator with a default,
`Vec<T, a: AllocId = SYS>`, as Rust has. Two things decide against it.

- **The two vectors have different interfaces, not only different
  allocators.** `VecIn::push` takes an allocator and returns a `Result`,
  because its caller chose the allocator and can act on its exhaustion.
  `Vec::push` takes neither and aborts. One type would carry both sets of
  methods under different names.
- **The wrapper needs no language rule.** One generic type needs a default
  for a logical parameter, an `impl` given at a named constant, and
  linearity decided per instantiation.

The cost of the wrapper is that a function written over `&VecIn<a, T>` does
not accept a `Vec<T>` directly. `as_in` converts at no cost, and most
functions over a vector's contents take a slice, which both provide.

`Deref` from the wrapper to the inner vector would not help: Proverb has no
automatic dereference, so every read would be written `(*v).len()`.

## Decisions

Adopted, and now in the specification (chapter 9 and `gen.interface.logical`):
the block token names its allocator; the byte-level view and the retyping
steps; interfaces with a logical parameter; containers that take their
allocator per call and are linear; `Result` on allocation failure for
functions that take an allocator; `UninitCells`; the everyday containers
as wrappers over the system allocator; release by an erased walk.

Open:

| # | Decision | Recommendation |
|---|---|---|
| B3 | Derive `dissolve` with the same mechanism as `Eq` and `Ord` | Yes, once that mechanism is decided |

## Not done

- The proofs marked `..`, in particular `tiles`. They are set identities
  and I expect them to be long.
- Reallocation in place.
- How `cap * size_of<T>()` behaves under the hole, which treats a product
  of two unknowns as an atom.
- The contract convention for counting blocks, stated as an interface.
