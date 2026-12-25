# RFC 0090: Allocators feed the Heap; containers need their allocator

- **Status:** proposed
- **Issue:** issues/allocators-feed-the-heap.md
- **Supersedes:** none

## Summary

RFC 0082 (accepted) gives memory to a Corp only through a trusted C
declaration in the Corp's own module, and gives the Heap one allocator,
the system's. The owner decided (2026-12-19) that `Box` and `Vec` are
generic over their allocator from the start, so that a program can back
them with an arena, `mmap`ed pages or a static buffer, while the `Heap`
Corp keeps the books of every cell. Being generic over the Corp itself is
recorded for later (`issues/containers-generic-over-corp.md`).

This RFC splits birth in two:

1. **A fresh block belongs to no Corp.** `foundation::corp::Fresh<a, n, al, from>`
   is the right to a live block at `a` that no Corp keeps yet. Any
   module's trusted declaration may give or take one, because it holds no
   Corp's Shares. A local of the current function gives one too.
2. **A Corp adopts it.** `foundation::corp::adopt` tags the block as
   `K`'s and gives the Share at `K::born(a, n, al)`; `release`
   takes the whole born stake back and gives the `Fresh` back. Each is
   declared once, for every Corp, and any module may call it.

The Heap's module wraps them as `Heap::adopt` and `Heap::release` over a
public interval claim `Bytes<a, n>` and a separate receipt for the
whole block. An allocator (chapter 9's `Allocator` trait, revised) hands out
`Raw<a, n>` containing Heap `Bytes` and a receipt naming the allocator
that takes them back. `Box<T, A>` turns
whole `Bytes` into a `Grant<T, a, FULL>` by an exchange in Heap's books, as
RFC 0082's `try_alloc` does today. `Vec<T, A>` holds a range of cells,
`Grants<T, a, n, FULL>`, the range permission RFC 0082 left as Q4.

A container stores no allocator (the owner's decision, 2026-12-19). There
is one `Box<T, A>` and one `Vec<T, A>`, and neither has a default allocator
(below). Every call that
may allocate or free, `Drop` included, takes the allocator through
`needs(&mut A)`. An allocator is therefore `Fungible`: an arena is branded
by the ledger asset it creates, so two `Arena<k>` never exist together. For
an arena to satisfy it, the law of `Fungible` changes to speak of two values
held at once (`perm.fungible`), where RFC 0080 (D22) made it speak of every
two snapshots.
`Global` is *ambient*: a call that needs it finds one without the caller
holding it, so code over `Box<T, Global>` and `Vec<T, Global>` lists no
allocator in its `needs`.

The allocator parameter has no default (the owner's decision, 2026-12-25). With
one, `fn total(v: &Vec<u32>)` would look general and accept only `Global`'s
vectors, and libraries written that way would not work with any other
allocator. Without one, the signature says which it is:

```
fn total<A: ?Discard + Allocator>(v: &Vec<u32, A>) -> u32   // any allocator
fn total(v: &Vec<u32, Global>) -> u32                       // only Global's
```

A reference that leaves the allocator out is an error, whose help names the
general form first. The cost is one `Global` where a container is made and
nothing else fixes its allocator: `let v: Vec<u32, Global> = Vec::new()`. The
same holds for every type of std, for now: none has a default for a generic
parameter. A default can be added later without breaking code, and cannot be
removed without breaking it. Traits keep theirs, such as `Add<Rhs = Self>`.

Accepting this authorizes changing `env.birth` (accepted with RFC 0082,
not yet built), `mem.alloc.trait`, `mem.alloc.sys` and `mem.containers`
(chapter 9), and adding `env.fresh`, `corp.adopt` and `heap.bytes`. Nothing
here has been built or run; the examples are paper examples.

## Motivation

A request handler allocates many small values and frees them all at once.
With only the system allocator every `Box` costs a `malloc` and a `free`:

```
fn handle<k: ArenaKey>(req: &Request) -> Response needs(&mut Arena<k>) {
    let header: Box<Header, Arena<k>> = Box::try_new_in(parse_header(req))?;  // bump, no malloc
    let body: Box<Body, Arena<k>> = Box::try_new_in(parse_body(req))?;
    respond(&header, &body)
}   // both boxes drop here, back into the arena the function needs;
    // the arena frees its pages once, when its owner ends it
```

And a kernel or embedded program has no `malloc` at all: its memory is a
linker-provided region or pages from `mmap`. Under RFC 0082 neither can
give the Heap memory, because only `std::heap` may bind a C declaration
that gives Heap's Shares, and it binds only `aligned_alloc`. A program can
write its own Corp, but then it cannot use `Box`, `Vec`, or any code
written over `Grant`.

## Design

### Fresh blocks (`env.fresh`)

```
// foundation::corp
#[derive(Phantom, !Discard)]
pub struct Fresh<a: Loc, n: Nat, al: Nat, from: AllocId> { _seal: () }
```

`Fresh<a, n, al, from>` is the right to the live block of `n` bytes at `a`,
aligned to `al`, while no Corp keeps it: its bytes are uninitialized and it
has no ghost record. `a` is the block's first byte: its offset is 0.
`from` is the allocator it goes back to. All four are
part of its type, so no code can change what a `Fresh` claims. It is sealed
(RFC 0080 `perm.struct`) and linear, so a fresh block is never lost without
an explicit `leak`. It is `Fungible`: its type says all there is to know
of it, so two `Fresh` of one type are equal, and `needs` may name one. A location includes the allocation's identity, so the
`a` of a new block is new even where its address was used before.

The machine's invariant (`mach.model`) gains one clause: every live block
is either tagged by exactly one Corp or held by exactly one `Fresh`. The
block is at least as large and as strictly aligned as that `Fresh` says.

`env.fresh`: a trusted declaration in any module may give a `Fresh` in its
results or `gives`; giving one states that the block is fresh, with the
size, alignment and origin its type names. A trusted declaration may take
a `Fresh` by value, as a parameter or in `needs`. One without a body must
then name its origin with a constant whose initializer is a call of
`AllocId::named`, or the name of another such constant: that is the C
function's statement of which allocator it returns memory to. `INLINE`, the
origin of a stack block, is no such constant under any name. No trusted
declaration takes a `&mut Fresh`. `Fresh` is the only sealed type a
trusted declaration outside its declaring module may give, and that is
safe because a `Fresh` holds no Corp's Shares, so no Corp's books depend
on it.

```
const LIBC: AllocId = AllocId::named(1);

use "stdlib.h" {
    trusted "aligned_alloc(3): size fresh bytes at the alignment, or null"
    fn aligned_alloc(align: usize, size: usize)
        -> Option<(a: Loc, n: Nat, p: Ptr<c_void>, f: Fresh<a, n, 4096, LIBC>, at: @(p.loc() === a && n === size))>
        needs(@(align === 4096 && size > 0));
    trusted "free(3): takes back a block aligned_alloc gave"
    fn free<a: Loc, n: Nat, al: Nat>(p: Ptr<c_void>, f: Fresh<a, n, al, LIBC>) needs(@(p.loc() === a));
}
```

`free` takes the `Fresh` as a parameter, not in `needs`, because the call
finds the size and alignment from the value it is given. `mmap` reports a
failure as `MAP_FAILED`, which is not the null pointer that `None` stands
for, so a program binds it through a C function that returns null instead.

With the origin in the `Fresh`, the guarantees of `mem.alloc.guarantees`
(not freed twice, not freed to the wrong allocator, not freed through an
interior pointer) hold for C allocators without a separate `Block`:
chapter 9's `Block` stays for allocators written in Proverb, which keep
their own ledger (`mem.alloc.ledger`).

### Memory of the program's own (`mem.block`)

C is not the only source of a block. A value is memory too, and an arena may
want one as its first page.

**A value.** `MemBlock` is uninitialized storage that lies in the value
itself: in the function's frame for a local, on the heap for a field of a
boxed struct. A `using` block lends it:

```
// std::mem
#[repr(align(ALIGN))]
pub struct MemBlock<const N: usize, const ALIGN: usize> { .. }

impl<const N: usize, const ALIGN: usize> ScopeMut for MemBlock<N, ALIGN> {
    type Key = Loc;
    type Inside<a: Loc> = Ptr<u8>;
    type Held<a: Loc> = Fresh<a, N, ALIGN, INLINE>;

    logic fn entered<a: Loc>(s: ModelOf<Self>, p: ModelOf<Ptr<u8>>) -> Prop {
        p.loc() === a && aligned(a, ALIGN) && N > 0 && is_pow2(ALIGN)
    }

    trusted fn enter(&mut self) -> (a: Loc, p: Ptr<u8>)
        gives(Self::Held<a>, @(p.loc() === a && aligned(a, ALIGN) && N > 0 && is_pow2(ALIGN)));
    trusted fn exit<a: Loc>(&mut self) needs(Self::Held<a>);
}
```

Each entry gives a new `a`, and the facts that `adopt` needs of the block:
where the pointer is, and that the size is positive and the alignment a
power of two. `exit` runs on every way out of the block (RFC 0087) and needs the `Fresh`, so a program that leaves while part of
the block is in use does not compile:

- A container over the block still owns part of its bytes, so no `Fresh`
  can be made.
- A `Fresh` that was leaked is not there for `exit` to take.
- Proverb has no unwinding, and `abort` ends the process, so there is no
  way out that skips `exit`.

The body consumes the `Fresh` in `adopt` and gets an equal one from
`release`. RFC 0109 allows this: the block must hold a permission of the type
`Held<a>` at every exit, whichever value it is.

`Heap::release` says that the block it gives has the alignment and origin
it was adopted with as facts about the claim, not in the type. The caller
moves the block to the type it owes with those proofs,
`block by (same_align, same_origin)`. A block for `free` needs the same
step.

The origin `INLINE` says that the bytes belong to the value and go back to
no allocator. No C function takes it, so the block cannot reach `free`.
A frame larger than a page must touch each of its pages in order
(`mem.block`), so that it reaches the guard page and does not
pass over it.

**A static.** This RFC says nothing about static memory, except that a
static's bytes get no type of their own. RFC 0128 states `static mut` and how
an arena starts on a static page. Until it is accepted and built, an arena's
first page is a mem block, memory from C or a block of another allocator.

### Adoption (`corp.adopt`)

```
// foundation::corp
#[derive(Phantom, !Discard)]
pub struct Born<K: ?Discard, a: Loc, n: Nat, al: Nat, from: AllocId> { _seal: () }

#[attr(Erase)]
pub trusted "Every Corp keeps its books when a fresh block is born to it"
fn adopt<S: Charter, K: Corp<Stake = S>>(
    a: Loc, n: Nat, al: Nat, from: AllocId, x: S, f: Fresh<a, n, al, from>)
    -> (born: Born<K, a, n, al, from>, claim: Holding<S, K, x>)
    needs(@(x === K::born(a.start(), n, al)));

#[attr(Erase)]
pub trusted "Every Corp keeps its books when a block's whole born stake retires"
fn release<S: Charter, K: Corp<Stake = S>, x: S, a: Loc, n: Nat, al: Nat, from: AllocId>(
    born: Born<K, a, n, al, from>, claim: Holding<S, K, x>) -> Fresh<a, n, al, from>
    needs(@(x === K::born(a.start(), n, al)), @(clean_on_return<K>(a.start().blk, x)));
```

`Holding<S, K, x>` is the claim to the stake `x` in `K`'s books, and
`a.start()` is the block's first address, `Addr { blk: a.addr().blk, off: 0 }`.
`adopt` tags the block `K`'s and gives the Holding of its born stake,
together with `Born`, a sealed linear record of the block. `release` needs
both: the record, so that the `Fresh` it gives back is the one that was
adopted, and the Holding of the whole born stake, so that no part of the
block stays in a live claim.

A `Holding` is linear (`!Discard`). Dropping one would lose whatever the
cells it covers hold, such as a linear value stored in them, and the block
could never be released. An empty claim is split off or joined back by
`Holding::exchange`; it is never dropped.

Both are declared once, in foundation, for every Corp, and any module may
call them. That is safe because the caller chooses nothing. The stake is
`K::born(a.start(), n, al)`, which `K`'s own module defines, and the laws that make
an adoption keep the books are obligations of the `Corp` trait, proved once
in the implementation. A module that adopts a block into a Corp it does not
own holds a claim to a born stake, and can do with it only what the Corp's
public functions allow. Checking the caller's module would add a rule to
the compiler and no safety.

From `K`'s side an adoption is a birth: `Mem<K>` did not contain the block
before, and `born_ok`'s `m.fresh(a, n, al)` holds of `Mem<K>` because an
untagged block is in no Corp's memory. So `K`'s books hold afterwards by
`born_ok`, and after a release by `retire_ok`, with `born_live` showing the
block is live. These laws do not say that the block has no records left, and
the next Corp to adopt it must find none, so `release` takes a proof of
`clean_on_return<K>(a.start().blk, x)`: in every view and frame that the books allow
with that stake, the block at `a` has no records. A Corp that cannot prove
it cannot use `release`. Releasing clears byte initialization before
removing the tag.

They are trusted, because no Proverb body moves a block's tag. What the
two state is a theorem of the machine model (`lean/Proverb/Machine`),
proved from the `Corp` obligations, and TRUST.md names both.

`env.birth` then loses its last clause. No trusted declaration gives a
Share at a Corp's asset, and none births memory into a Corp: memory
reaches a Corp only through `adopt`. Its first clause stays for sealed
types other than `Share` and `Fresh` (a device driver's register
permission): such a value is given only by a trusted declaration in the
module that declares its type, or a descendant. `Holding` and `Claim` are
such types, so no C function gives either.

### The Heap's bytes (`heap.bytes`)

```
// std::heap
#[derive(Phantom, !Discard)]
pub struct Bytes<a: Loc, n: Nat> { ... }     // private interval claim
#[derive(Phantom, !Discard)]
pub struct Receipt<a: Loc, n: Nat> { ... }   // private return authority
impl<a: Loc, n: Nat> Receipt<a, n> {
    pub logic fn issuer(self: Snap<Self>) -> AllocId;
    pub logic fn direct(self: Snap<Self>) -> Prop;
}
impl<a: Loc, n: Nat> Bytes<a, n> {
    pub logic fn align(self: Snap<Self>) -> Nat;
    pub logic fn align_at(self: Snap<Self>, k: Nat) -> Nat;
    pub logic fn origin(self: Snap<Self>) -> AllocId;
}

#[derive(Phantom, !Discard)]
pub struct Spent<a: Loc, n: Nat> { ... }     // what a cell made from Bytes leaves behind
impl<a: Loc, n: Nat> Spent<a, n> {
    pub logic fn origin(self: Snap<Self>) -> AllocId;
    pub logic fn align(self: Snap<Self>) -> Nat;
    pub logic fn size(self: Snap<Self>) -> Nat;   // width of one cell
    pub logic fn count(self: Snap<Self>) -> Nat;
}

impl Heap {
    pub fn adopt<a: Loc, n: Nat, al: Nat, from: AllocId>(p: Ptr<u8>, f: Fresh<a, n, al, from>)
        -> (b: Bytes<a, n>, ticket: Receipt<a, n>)
        needs(&Heap, @(p.loc() === a && n > 0))
        gives(@(ticket.direct() && ticket.issuer() === from), @(b.align() === al && b.origin() === from));
    pub fn release<a: Loc, n: Nat, al: Nat, from: AllocId>(b: Bytes<a, n>, ticket: Receipt<a, n>)
        -> Fresh<a, n, al, from>
        needs(@(ticket.direct() && ticket.issuer() === from && b.align() === al));
}

impl<a: Loc, n: Nat> Bytes<a, n> {
    // a cell of T over the whole block: the exchange RFC 0082's try_alloc makes
    pub fn into_grant<T: ?Discard>(self) -> (g: Grant<T, a, FULL>, rest: Spent<a, n>)
        needs(@(layout_size<T>() === n &&layout_align<T>() <= self.align()))
        gives(@(rest.size() === layout_size<T>() && rest.count() === 1),
              @(g.slot() === Slot::Uninit && rest.origin() === self.origin() && rest.align() === self.align()));
    pub fn from_grant<T: ?Discard>(g: Grant<T, a, FULL>, rest: Spent<a, n>) -> (b: Bytes<a, n>)
        needs(@(g.slot() === Slot::Uninit), @(rest.size() === layout_size<T>() && rest.count() === 1))
        gives(@(b.origin() === rest.origin() && b.align() === rest.align()));
}
```

`Bytes` is what RFC 0082 called the private Share of a block's bytes, made
public. The direct receipt keeps the linear `Born` record, including the
original base, size, alignment and backing origin. The Heap must combine
that receipt with the matching empty interval to recover the whole born
stake. A receipt cannot be split or copied. A strict prefix, an interior
suffix and a synthetic empty allocation cannot supply those inputs.
The location includes the allocation identity, even across address reuse.
Only positive intervals split, at a strictly interior offset. Join requires
adjacency in the same backing block and preserves its origin. A split and
reunion must restore the original alignment.
`into_grant` needs the cell to fill the block exactly, and leaves the
rest of what `Bytes` held in `Spent`, so `from_grant` returns the whole
block and never a smaller one. Both the cell width and the count must
agree on return. For example, one zero-sized cell and two zero-sized
cells use the same number of bytes but carry different permissions.
Ranges of cells, which a `Vec` needs, and
splitting `Bytes`, which an arena needs, are below (`heap.grants`,
RFC 0082's Q4). `Heap::adopt` needs the root permission `Heap`, as every
allocation does (D169, `heap.grant`).

### Allocators (`mem.alloc.trait`, revised)

```
// std::alloc
#[derive(!Discard)]
pub struct Raw<a: Loc, n: Nat> {
    pub ptr: Ptr<u8>, pub at: @(ptr.loc() === a),
    pub bytes: Bytes<a, n>, pub ticket: Receipt<a, n>,
}

// Heap::adopt and Heap::release, with the pointer kept beside what they give
impl<a: Loc, n: Nat> Raw<a, n> {
    pub fn adopt<al: Nat, from: AllocId>(p: Ptr<u8>, f: Fresh<a, n, al, from>) -> Self
        needs(&Heap, @(p.loc() === a && n > 0 && is_pow2(al)))
        gives(@(result.ticket.direct() && result.ticket.issuer() === from && result.bytes.align() === al),
              @(a.addr().off === 0));
    // what the block goes back with: its alignment and source, from the receipt
    pub fn release(self) -> (p: Ptr<u8>, al: Nat, from: AllocId, f: Fresh<a, n, al, from>)
        needs(@(self.ticket.direct()))
        gives(@(p.loc() === a && from === self.ticket.issuer() && al === self.bytes.align()));
}

pub trait Allocator: Fungible {
    logic fn id() -> AllocId;          // one identity per type: no two values coexist
    fn alloc(&mut self, size: usize, align: usize) -> Option<(a: Loc, n: Nat, r: Raw<a, n>)>
        needs(&Heap, @(size > 0 && is_pow2(align)))
        gives(@(match result {
            Some((a, n, r)) => n === size && r.bytes.align() >= align
                && r.ticket.issuer() === Self::id(),
            None => true }));
    fn free<a: Loc, n: Nat>(&mut self, r: Raw<a, n>) needs(@(n > 0 && r.ticket.issuer() === Self::id()));
}
```

The trait keeps chapter 9's `&mut self` (question D2): the first version
has no interior mutability (`spec/01-overview.md`), so an arena that bumps
a pointer must be borrowed mutably. What changes is what an allocation
is: Heap `Bytes` and the allocator's return receipt, in
place of chapter 9's `Block` and `UninitRange` (RFC 0082 retired the
latter). `free` needs the receipt to name this allocator, which is
what `mem.alloc.guarantees` asks.

An allocator is `Fungible`, because containers take it through `needs`
(`fn.contract.fungible`). Its identity is therefore a property of its
type, `A::id()`, not of a value. A zero-sized allocator (`System`,
`Global`) is `Fungible` because its snapshot is the unit value. An arena
is `Fungible` because it holds the whole Share at the ledger asset `k` it
created, and that Share's stake says what the arena's state is.

### The arena (`mem.alloc.arena`)

```
// std::alloc (sketch)
pub struct Arena<k: Asset<ArenaBook>, a: Loc, n: Nat> {
    first: Raw<a, n>,              // the caller's page
    later: Option<Ptr<Page>>,      // pages from Global; each starts with its own header
    next: Ptr<u8>, left: usize,    // bump position in the current page
    live: usize,                   // allocations not yet returned
    book: ArenaBook, says: @(book === ArenaBook::of(next, left, live, later)),
    whole: Share<ArenaBook, k, book>,
}

impl<k: Asset<ArenaBook>, a: Loc, n: Nat> Arena<k, a, n> {
    pub fn new(first: Raw<a, n>) -> (k: Asset<ArenaBook>, arena: Arena<k, a, n>);
    pub fn is_unused(&self) -> (r: bool) gives(@(r <==> self.live() === 0));   // reads the count
    pub fn finish(self) -> Raw<a, n> needs(&mut Global, @(self.live() === 0));
}
impl<k: Asset<ArenaBook>, a: Loc, n: Nat> Allocator for Arena<k, a, n> { logic fn id() -> AllocId { arena_id(k) } .. }
```

The first page is whatever the caller has: a mem block, pages
from `mmap`, or a block from another allocator. When a page is full, the
arena takes the next from `Global`, at least as large as the request. An
allocation is a bump of `next`; a return is a decrement of `live`, and no
memory is used again before the end. `finish` frees the later pages and
gives the first one back whole, so the caller can end the `using` block it
came from, or unmap it.

Code that is generic over `A: Allocator` cannot say what it leaves in an
arena, because it does not know that `A` is one. Its caller learns that
nothing is left from `is_unused`, a test of the count at run time, and so
can prove what `finish` needs.

The arena needs no record at run time of where a page goes back: the first
page has its own field, and every later one goes to `Global`. Later pages
come from an *ambient* allocator only, because `Allocator::alloc` has one
contract for every allocator and an arena cannot add a need to it. An arena
that grows from another arena waits for a way to state that.

### Two values held at once (`perm.fungible`)

RFC 0080 (D22) gave `Fungible` the law `same(a: Snap<Self>, b: Snap<Self>)
-> @(a === b)`. A snapshot outlives its value, so that law covers every
state an arena ever had, and an arena whose state changes cannot satisfy
it. The law becomes an ordinary function over the values:

```
pub trait Fungible {
    fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b));
}
```

A call holds a borrow of each value, so the two exist at once.

`a` and `b` may be the same value, as any two `&` arguments may. An
implementation therefore cannot take two borrowed Shares to be two parts of
the whole. `Share::validate_two` (`perm.rules.validate-two.borrowed`) asks
for a proof that the stakes differ, and an arena has one exactly when the
two states differ: their stakes then differ, are jointly valid, and `ArenaBook`
has no valid join of two states. So the states are equal. This is why the
arena keeps its state in its stake, and updates the Share when it allocates
and when it takes memory back. No trusted function is added.

`same` is not a logic fn, whose parameters are logical values only
(`logic.fn.signature`). It is not `#[attr(Erase)]` either: an arena has a
run-time representation, and an erased function takes none (`fn.erase`). It
runs, so an implementation that does not return proves nothing.

A logical or `Phantom` type implements the law as before. What is lost is a
call from a logic fn or an erased function that knows only `T: Fungible`. A
type whose equality is wanted there states it as its own logic fn over two
snapshots, and `same` calls that.

The arena retains the backing receipt and registers each positive slice
as one outstanding loan in its ledger. Issuing a loan consumes the free
interval entry and produces a sealed receipt for that exact base, length
and arena key. Returning it consumes the receipt and the uncarved slice and
clears that entry. Neither operation changes the backing origin on `Bytes`.
An arena ID is disjoint from direct allocator IDs. A positive receipt
issued by a direct allocator implies `direct()`. Only after all loans
return and the slices rejoin can the arena use the backing receipt.
The [Lean ledger](https://github.com/nikhilgarg28/proverb/pull/359) checks
exclusive loans and backing release. The build must still link each
ledger exchange with its source interval permission.

`AllocId` stays opaque (`mem.alloc.id`). `SYS` and `LIBC` stand for the
identities `System::id()` and `Pages::id()`: an opaque type has no
complete constant to write in a spec, so an identity is always an
allocator's `id`, and `Global::id()` is `System::id()` unless the program
names another;
an allocator written in Proverb takes its identity from a ledger `Asset`
it creates (`mem.alloc.ledger`), so two arenas never share one.

The system allocator (`mem.alloc.sys`, revised) is checked code over the
C binding, which gives and takes a `Fresh` whose origin is `SYS`:

```
// std::alloc
pub struct System;
impl Allocator for System {
    logic fn id() -> AllocId { SYS }
    fn alloc(&mut self, size: usize, align: usize) -> Option<(a: Loc, n: Nat, r: Raw<a, n>)>
        needs(&Heap)
    {
        let (a, n, p, f, at) = aligned_alloc(align, size)?; // trusted: gives Fresh<a, n, align, SYS>
        Some((a, n, Raw::adopt(p)))
    }
    fn free<a: Loc, n: Nat>(&mut self, r: Raw<a, n>) {
        let p = r.release();
        free(p)                                            // trusted: needs Fresh<a, n, al, SYS>
    }
}

#[lang = "global_allocator"]
#[derive(Ambient)]
pub struct Global;    // D168: delegates to the program's named allocator, System unless named
```

### Ambient entries (`fn.contract.ambient`)

`foundation::marker::Ambient` marks a type a call may need without the
caller holding a value of it. It is derived, and the derive is accepted
only for a public fieldless struct constructible by every module,
which is zero-sized, is `Fungible` because its snapshot is the
unit value, and has no `Drop`. A `needs` entry of type `T`, `&T` or `&mut
T` with `T: Ambient` that the caller's scope does not hold is filled with
a fresh value `T {}` made at the call, which ends after it. Nothing is
gained by holding one: any value of the type could be made anywhere. A
held one is used as any entry is, so `fn.contract.determined` is
unchanged. `Global` is the only ambient type in `std`; `Abort`, `Heap`
and the other roots are not, since they are made only by `start`.

### Containers (`mem.containers`, revised)

```
// std::boxed
pub struct Box<T: ?Discard, A: Allocator> {
    ptr: Ptr<T>, a: Loc, at: @(ptr.loc() === a),
    grant: Grant<T, a, FULL>, full: @(matches!(grant.slot(), Slot::Init(_))),
    n: Nat, sized: @(n === layout_size<T>()),
    rest: Spent<a, n>, carved: @(rest.size() === layout_size<T>() && rest.count() === 1),
    ticket: Receipt<a, n>,
    from: @(ticket.issuer() === A::id()),
    _alloc: PhantomData<A>,
}

impl<T: ?Discard, A: Allocator> Box<T, A> {
    pub fn try_new_in(x: T) -> Result<Self, T> needs(&Heap, &mut A);
    pub fn into_inner(self) -> T needs(&mut A);
}
impl<T> Box<T, Global> {
    pub fn new(x: T) -> Self needs(&Heap, &Abort);      // over Global, ambient; aborts on failure
}
impl<T: ?Discard, A: Allocator> Deref for Box<T, A> { ... }  // self.ptr.via(&self.grant)
impl<T: ?Discard, A: Allocator> DerefMut for Box<T, A> { ... }
```

A blanket destructor for `T: ?Discard` would silently consume linear
contents. Keep `into_inner` and empty-vector `deinit` available for all
element types. Automatic destruction requires a discharge operation for
each element with all its own required permissions, followed by disposal
of the empty storage with `&mut A`. Until RFC 0049 can express those
conditions, containers are linear and the implicit drops below describe
the intended surface only. Recover the byte pointer by casting the typed
pointer at the same location when returning storage.

The box stores no allocator (question D3, decided). It stores only what
ties its memory to the allocator's type: the erased receipt whose issuer
is `A::id()`. Every call that may allocate or free takes the allocator
through `needs(&mut A)`, and so does `drop` (RFC 0049, D45). This is
chapter 9's form (RFC 0003 F16, D6) with `drop` added, now that `drop`
may need, and with one type for every allocator in place of a separate
everyday wrapper.

- **Over `Global`**, nothing is written: `Global` is ambient, so
  `Box::new`, `v.push(x)` and the implicit drop at the end of a scope
  find it at the call. A `Box<T, A>` is one pointer at run time.
- **Over an arena**, the code that makes, grows or drops the container
  needs the arena: `needs(&mut Arena<k>)` on the function, or the arena
  as a local in scope. Dropping a `Box<T, Arena<k>>` where the arena is
  not in scope is an error at the drop (`fn.contract.entries`), so a box
  never outlives its way back to its arena unnoticed. Its lifetime is
  still bounded the usual way: the box cannot be dropped after the arena
  is ended, because ending the arena consumes the only `Arena<k>`.
- **Moving a container** moves no allocator: two vectors in one arena
  share it by each needing it at its own calls, which `&mut` allows one
  at a time.

A zero-sized `T` takes no memory: `try_new_in` does not call the
allocator, and the cell is a zero-sized cell of RFC 0082 (its own ghost
record, no block). `Drop` frees nothing for it.

`try_new_in` returns the value on failure, as `mem.alloc.failure` asks of
a function that may fail to allocate; only `Box::new` over `Global`
aborts.

`Vec<T, A: Allocator>` has the same shape, with a range of cells
in place of one `Grant`:

```
// std::vec
pub struct Vec<T: ?Discard, A: Allocator> {
    ptr: Ptr<T>, a: Loc, at: @(ptr.loc() === a),
    cap: usize, len: usize, fits: @(len <= cap),
    cells: Grants<T, a, cap, FULL>,
    filled: @(forall i: Nat. i < cap ==> (i < len <==> matches!(cells.slots()[i], Slot::Init(_)))),
    n: Nat, sized: @(n === cap * layout_size<T>()),
    rest: Spent<a, n>, carved: @(rest.size() === layout_size<T>() && rest.count() === cap),
    ticket: Receipt<a, n>,
    from: @(ticket.issuer() === A::id()),
    _alloc: PhantomData<A>,
}
impl<T: ?Discard, A: Allocator> Vec<T, A> {
    pub fn new() -> Self;                                    // no memory until the first push
    pub fn try_push(&mut self, x: T) -> (r: Result<(), T>) needs(&Heap, &mut A)
        gives(@(match r {
            Ok(_) => final!(self).elems() === self.elems() ++ [snap!(x)],
            Err(y) => snap!(y) === snap!(x) && final!(self).elems() === self.elems()
        }));
    pub fn pop(&mut self) -> Option<T>;
    pub fn deinit(self) needs(&mut A, @(self.len === 0));
    pub fn get(&self, i: usize) -> Option<&T>;               // split, read the one cell through `via`, join
}

```

Growing splits both runs at `len`, moves the two equal-length prefixes
with the machine's typed `move` (`mach.model`), then rejoins each suffix
unchanged. It returns the old block to `A` after every source slot is empty. A zero-sized `T` uses no
block: `cap` is the largest `usize` and every cell is a zero-sized cell.

### Ranges of cells (`heap.grants`)

```
// std::heap
#[derive(Phantom, !Discard)]
pub struct Grants<T: ?Discard, a: Loc, n: Nat, f: Frac> { .. }   // private: one Holding at the stake of its cells
impl<T: ?Discard, a: Loc, n: Nat, f: Frac> Grants<T, a, n, f> {
    pub logic fn slots(self: Snap<Self>) -> List<Snap<Slot<T>>>;
    pub fn counted(&self) -> @(len(self.slots()) === n);

    // a borrowed cell, without splitting the run (RFC 0107)
    pub fn get(&self, p: Ptr<T>, i: usize) -> (e: &T);      // cell i is initialized; e is its value
}
impl<T: ?Discard, a: Loc, n: Nat> Grants<T, a, n, FULL> {
    pub fn get_mut(&mut self, p: Ptr<T>, i: usize) -> (e: &mut T);   // and the run follows e
}

impl<a: Loc, n: Nat> Bytes<a, n> {
    // n bytes as `count` empty cells of T
    pub fn into_grants<T: ?Discard>(self, count: Nat) -> (g: Grants<T, a, count, FULL>, rest: Spent<a, n>)
        needs(@(count * layout_size<T>() === n && layout_align<T>() <= self.align()))
        gives(@(every_is(g.slots(), snap!(Slot::Uninit))),
              @(rest.size() === layout_size<T>() && rest.count() === count),
              @(rest.origin() === self.origin() && rest.align() === self.align()));
    pub fn from_grants<T: ?Discard, m: Nat>(g: Grants<T, a, m, FULL>, rest: Spent<a, n>) -> (b: Bytes<a, n>)
        needs(@(every_is(g.slots(), snap!(Slot::Uninit))),
              @(rest.size() === layout_size<T>() && rest.count() === m))
        gives(@(b.origin() === rest.origin() && b.align() === rest.align()));
    // the first k bytes, and the rest at a.offset + k
    pub fn split_at(self, k: Nat) -> (b: Loc, m: Nat, l: Bytes<a, k>, r: Bytes<b, m>)
        needs(@(0 < k && k < n))
        gives(@(l.origin() === self.origin() && r.origin() === self.origin()),
              @(b === a.byte(k) && m === n - k && m + k === n && l.align() === self.align()
                && r.align() === self.align_at(k)));
    pub fn join<b: Loc, m: Nat, k: Nat>(l: Bytes<a, n>, r: Bytes<b, m>) -> (j: Bytes<a, k>)
        needs(@(b === a.byte(n) && l.origin() === r.origin()), @(n > 0 && m > 0), @(k === n + m))
        gives(@(j.origin() === l.origin() && j.align() === l.align()));
}

pub fn split_at<T: ?Discard, a: Loc, n: Nat, f: Frac>(g: Grants<T, a, n, f>, k: Nat)
    -> (b: Loc, m: Nat, l: Grants<T, a, k, f>, r: Grants<T, b, m, f>)
    needs(@(k <= n))
    gives(@(b === a.elem<T>(k) && m === n - k
            && l.slots() === take(g.slots(), k) && r.slots() === skip(g.slots(), k)));
pub fn join<T: ?Discard, a: Loc, n: Nat, b: Loc, m: Nat, f: Frac>(
    l: Grants<T, a, n, f>, r: Grants<T, b, m, f>) -> (k: Nat, g: Grants<T, a, k, f>)
    needs(@(b === a.elem<T>(n)))
    gives(@(k === n + m && g.slots() === append(l.slots(), r.slots())));
// one cell as a range of one, and back
pub fn single<T: ?Discard, a: Loc, f: Frac>(g: Grants<T, a, 1, f>) -> (c: Grant<T, a, f>)
    gives(@(g.slots() === List::Cons(c.slot(), List::Nil)));
pub fn range<T: ?Discard, a: Loc, f: Frac>(c: Grant<T, a, f>) -> (g: Grants<T, a, 1, f>)
    gives(@(g.slots() === List::Cons(c.slot(), List::Nil)));
// halves and whole as for Grant

// `count` slots moved from one run to another, records with them
// (typed `move`, `mach.model`)
pub fn move_cells<T: ?Discard, a: Loc, b: Loc, n: Nat>(
    src: Ptr<T>, dst: Ptr<T>, count: usize,
    from: Grants<T, a, n, FULL>, to: Grants<T, b, n, FULL>)
    -> (emptied: Grants<T, a, n, FULL>, filled: Grants<T, b, n, FULL>)
    needs(@(src.loc() === a && dst.loc() === b && count === n),
          @(all_init(from.slots())),
          @(every_is(to.slots(), snap!(Slot::Uninit))))
    gives(@(every_is(emptied.slots(), snap!(Slot::Uninit))),
          @(filled.slots() === from.slots()));

// a zero-sized block, for a container of a zero-sized T: no allocation
pub fn nothing(origin: AllocId, align: Nat) -> (a: Loc, p: Ptr<u8>, b: Bytes<a, 0>, ticket: Receipt<a, 0>)
    needs(@(is_pow2(align)))
    gives(@(!ticket.direct() && ticket.issuer() === origin), @(p.loc() === a && b.origin() === origin && b.align() === align));
pub fn forget_nothing<a: Loc, n: Nat>(b: Bytes<a, n>, ticket: Receipt<a, n>) needs(@(n === 0));
```

Only the Heap module may change the slots or count of a run. Clients
can read their snapshots. Each `nothing` creates a fresh logical region,
even if the machine pointers compare equal. Empty bytes cannot split, join
with a positive interval, or be freed. A zero-width carve consumes this
unique empty permission, and its inverse requires every cell back. Empty
subruns of a positive allocation grant no cells or byte authority.

`via_at` and `via_at_mut` read and write cell `i` in place, as `via`
does for one `Grant`, so `Vec::get(&self, i)` needs no split. `nothing`
gives the zero-byte `Bytes` a container of a zero-sized `T` keeps, so a
`Box` or `Vec` has one shape whatever `T` is; it touches no memory, as a
zero-sized cell of RFC 0082 has no block. A sequence of slots is the
logical `List<Slot<T>>` of `foundation::logical` where this RFC writes
`Seq`.

`Grants<T, a, n, f>` is the right to `n` consecutive cells of `T` from
`a`, at fraction `f`, with `slots` saying which hold values. It is one
Share in Heap's books, at a stake `cells<T>(a, n, f, slots)` that is the
join of the `n` single-cell stakes, so a structural rearrangement is an
`exchange` that keeps the books, proved once from the Heap's laws. A
`Vec` can isolate cell `i` in an owned range by `split_at(i)`, `split_at(1)`, `single`,
`via` or `via_mut`, then the inverse, and all of that erases.

Cell `i` is at `a.elem<T>(i)`, the machine model's `Loc.elem`
(offset `a.offset + i * layout_size<T>()`, cell `a.cell + i`). The split
results' address and count are bound by name and tied by a fact, since
RFC 0080 allows only variables, constants and literals as logical type
arguments. `Bytes::split_at` keeps the left part's alignment and gives
the right part `self.align_at(k)`. This is the largest power of two
dividing both the backing block's alignment and `a.offset + k`.
Thus `self.align_at(0)` is `self.align()`. The interval retains the
backing alignment through carving and restoration.

For example, split a 16-byte block aligned to 8 at byte 2. The suffix
has alignment 2. Splitting that suffix at 6 starts the next interval
at byte 8 of the backing block, so it has alignment 8. Using only the
suffix alignment and the second split distance would give 2.

With the allocator
naming its Corp as an associated type (`type Corp: Corp = Heap`,
`issues/containers-generic-over-corp.md`), the same `needs(&mut A)` later
carries the Corp too.

## Rules

| Rule | Examples |
|---|---|
| `mach.model` | `litmus/machine/cell-fits.accept.prvb`, `litmus/machine/cell-misaligned.reject.prvb`, `litmus/machine/cell-past-end.reject.prvb`, `litmus/machine/cell-weak-block.reject.prvb`, `litmus/machine/store-only-live.reject.prvb`, `litmus/machine/store-over-linear.reject.prvb`, `litmus/machine/store-spares-linear.accept.prvb` |
| `env.fresh` | `litmus/allocator/fresh-from-any-module.accept.prvb`, `litmus/allocator/fresh-forged.reject.prvb`, `litmus/allocator/fresh-unstated.reject.prvb`, `litmus/allocator/origin-alias-of-inline.reject.prvb`, `litmus/allocator/origin-alias-in-parens.reject.prvb`, `litmus/allocator/origin-from-logic-fn.reject.prvb`, `litmus/allocator/origin-associated-const.reject.prvb`, `litmus/allocator/origin-alias-of-named.accept.prvb` |
| `mem.block` | `litmus/allocator/mem-block-arena.accept.prvb`, `litmus/allocator/mem-block-in-use.reject.prvb`, `litmus/allocator/mem-block-early-return.reject.prvb` |
| `mem.alloc.arena` | `litmus/allocator/mem-block-arena.accept.prvb`, `litmus/allocator/arena-finish-in-use.reject.prvb` |
| `corp.adopt` | `litmus/allocator/adopt-any-corp.accept.prvb`, `litmus/allocator/release-partial-stake.reject.prvb` |
| `env.birth` | `litmus/allocator/fresh-from-any-module.accept.prvb`, `litmus/allocator/birth-share-from-c.reject.prvb`, `litmus/allocator/birth-claim-from-c.reject.prvb` |
| `heap.bytes` | `litmus/allocator/bytes-into-grant.accept.prvb`, `litmus/allocator/bytes-too-small.reject.prvb`, `litmus/allocator/bytes-too-large.reject.prvb`, `litmus/allocator/zero-release.reject.prvb`, `litmus/allocator/zero-split.reject.prvb` |
| `mem.alloc.trait` | `litmus/allocator/page-allocator.accept.prvb`, `litmus/allocator/free-to-other-allocator.reject.prvb`, `litmus/mem-alloc/raw-to-its-allocator.accept.prvb`, `litmus/mem-alloc/raw-to-other-allocator.reject.prvb` |
| `mem.alloc.sys` | `litmus/allocator/box-new-in.accept.prvb`, `litmus/allocator/free-to-other-allocator.reject.prvb` |
| `mem.containers` | `litmus/allocator/box-new-in.accept.prvb`, `litmus/allocator/box-not-allocator.reject.prvb`, `litmus/allocator/box-drop-without-arena.reject.prvb`, `litmus/mem-containers/box-after-move.reject.prvb`, `litmus/mem-containers/vec-index-after-push.accept.prvb`, `litmus/mem-containers/vec-index-past-end.reject.prvb`, `litmus/mem-containers/vec-not-released.reject.prvb`, `litmus/mem-containers/vec-swap.accept.prvb`, `litmus/mem-containers/linked-list.accept.prvb`, `litmus/mem-containers/linked-list-value.reject.prvb` |
| `heap.grants` | `litmus/allocator/grants-split-join.accept.prvb`, `litmus/allocator/grants-split-past-end.reject.prvb`, `litmus/allocator/grants-one-cell.accept.prvb`, `litmus/allocator/grants-join-not-adjacent.reject.prvb`, `litmus/allocator/move-run.accept.prvb`, `litmus/allocator/move-occupied.reject.prvb`, `litmus/allocator/move-hole.reject.prvb` |
| `fn.contract.ambient` | `litmus/allocator/global-is-ambient.accept.prvb`, `litmus/allocator/heap-not-ambient.reject.prvb`, `litmus/allocator/ambient-with-private-field.reject.prvb` |
| `perm.fungible.held` | `litmus/perm-fungible/held-values-law.accept.prvb`, `litmus/perm-fungible/held-values-from-logic.reject.prvb`, `litmus/perm-fungible/held-values-differ.reject.prvb` |

Accepting this flips one decided example: `litmus/machine/birth-corp-binding.accept.prvb`
(RFC 0082), whose trusted declaration gives a Corp's Share, becomes a
rejection under `env.birth` as revised. The build records that as an
expectation change, and rewrites the example to adopt a `Fresh`.

The examples under RFC 0080 that write the old law keep their question and
are rewritten to the new one by the build: those that call `same` on two
snapshots pass borrows, and those that call it from a logic fn call it from
an ordinary function.
## Rules revised when built

These rules keep their text until the build lands. Then each reads as
shown here.

| Rule | Revision |
|---|---|
| `mach.model` | Every live block is tagged by exactly one Corp or held by exactly one `Fresh`, which says no more bytes and no stricter alignment than the block has. |
| `perm.fungible` | `Fungible` has one member, `fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b))`: any two values held at once have the same snapshot. The two arguments may be one value. Replaces the law over every two snapshots (RFC 0080, D22). |
| `perm.fungible.same.kind` | Retired. `same` is an ordinary function whatever the receiver, so logical code never calls it. |
| `fn.contract.fungible` | "Any two values of the type are equal" reads "any two values of the type held at once are equal". |
| `corp.trait` | At a Corp's asset a Share is created only by `adopt` and given up only by `release`, in place of "a birth" and "a retire". |
| `env.birth` | Its first clause applies to sealed types other than `Share` and `Fresh`. No trusted declaration may give a `Share` at a Corp's asset, and none births memory into a Corp. |
| `heap.grant` | A Grant is made from Heap `Bytes` (`into_grant`) and given back to them (`from_grant`); `try_alloc`, `alloc` and `free` become `Box`'s and the allocators' business. Allocation still needs the root permission `Heap`. |
| `mem.alloc.id` | `SYS` and `LIBC` are constants; an allocator written in Proverb takes its identity from a ledger asset it creates. |
| `mem.alloc.block` | `Block` is the ledger entry of an allocator written in Proverb only; a C allocator's entry is the origin of its `Fresh`. |
| `mem.alloc.sys` | The C binding gives and takes a `Fresh` whose origin is `SYS`; `System` is checked code that adopts and releases through `Heap`. |
| `mem.alloc.trait` | `Allocator: Fungible` has `logic fn id() -> AllocId`, one per type; `alloc` needs `&Heap` and gives a `Raw<a, n>` of Heap `Bytes` with a receipt issued by `Self::id()`. `free` needs that issuer and positive size. |
| `mem.alloc.failure` | Unchanged in meaning; `Box::try_new_in` returns `Err(x)`, and only `Box::new` over `Global` aborts. |
| `mem.containers` | A container stores no allocator, and retains a receipt whose issuer is `A::id()`. Every call that may allocate or free, and its `Drop`, takes the allocator through `needs(&mut A)`., `litmus/mem-containers/linked-list.accept.prvb`, `litmus/mem-containers/linked-list-value.reject.prvb` |
| `mem.containers.sys` | The everyday form is the same type at `Global`, `Box<T, Global>`, written out: the parameter has no default, and there is no separate wrapper. `Global` is ambient. |
| `mem.containers.release` | `Dissolve` is indexed by the allocator's identity as a logical field, as `Block` is. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Box` and `Vec` gain an allocator parameter without a default, so every use names its allocator or is generic over it. `Allocator` becomes `Fungible` and gains a per-type `id`; its methods keep `&mut self`. `Ambient` is a new derived marker. |
| Contracts | Container calls and `Drop` impls need `&mut A`. An ambient entry is made at the call when the caller holds none (`fn.contract.ambient`). |
| Contracts, logic and proofs | `adopt` and `release` rest on the books laws. Release additionally requires a clean block. |
| Ownership and permissions | `Fresh`, `Born`, `Receipt`, `Spent` and `Grants` are new sealed, linear permissions; `Grants` answers RFC 0082's Q4. A Corp's Shares come only from `adopt`. `Bytes` becomes public. |
| Erasure and runtime behavior | `Fresh`, `Receipt`, `Bytes`, `Block` and `Grant` erase. Every box is one pointer at run time, whatever its allocator; the allocator is passed to the calls that use it. |
| Modules, compilation and caching | Any module may call `adopt` and `release`. |
| C interoperability | Any module's trusted declaration may give or take `Fresh`; none may give a Corp's Share. `birth-corp-binding.accept.prvb` (RFC 0082) becomes a rejection, and its Corp adopts instead. |
| Diagnostics | A trusted declaration giving a Corp's Share reports P0290 (RFC 0082). A `needs(&mut A)` entry missing at a drop or call reports P0224 (no local of an entry's type in scope). A rejected `#[derive(Ambient)]` reports P0282, as any derive that a type cannot have. Leaving a `using` block without the permission its scope takes back reports P0316 (RFC 0109). |
| Trust model and Lean model | Trusted: each C declaration's statement that the block it gives is fresh, as today; `adopt` and `release`; `MemBlock`'s `enter` and `exit`. Not trusted: the allocators and the arena. The Lean model of RFC 0082 (`lean/Proverb/Machine`) gains the fresh-block clause of the invariant and the two operations, proved from the `Corp` obligations, and a value's block as a birth at entry and a retire at exit. |

## Alternatives

- **Keep RFC 0082's birth, and let each allocator be a Corp.** Then a box
  over an arena holds the arena's Shares, not the Heap's, and `Box` must be
  generic over the Corp: the step the owner put off.
- **`adopt` only in the Corp's own module.** Each Corp then declares its
  own pair, and the compiler checks the caller's module. The caller chooses
  nothing that the Corp's laws do not already cover, so the check adds no
  safety (the owner's decision, 2026-12-23).
- **Lend a mem block to a closure.** `with_mem_block(|p, fresh| ..)`
  needs a second trusted way to enter and leave a scope, and a `return` or
  `?` inside the closure leaves only the closure. `using` is the language's
  one way to do this (the owner's decision, 2026-12-23).
- **A type of its own for a static's bytes**, `StaticBlock<N, ALIGN>`, with
  its own `acquire` and `release`. It repeats what `static mut` and
  `MemBlock` do, and needs its own trusted operations (the owner's decision,
  2026-12-25).
- **Let any trusted declaration give Heap Shares directly.** Simpler, but
  a binding outside `std::heap` would then state facts about Heap's books,
  which only Heap's module can keep true.
- **Store the allocator in the container, as Rust does.** `drop` then
  needs nothing, but without interior mutability a stored `&mut Arena`
  lets only one container use an arena, so it serves zero-sized
  allocators only.
- **Keep the law over every two snapshots.** Then only an allocator with
  no state is `Fungible`, and an arena could not go through `needs`.
- **State the law over `&mut Self` and `&Self`.** The two arguments could
  not be one value, but a caller that holds two shared borrows could not
  use it.
- **Two forms, as Zig's `ArrayList` and `ArrayListUnmanaged`.** A linear
  allocator-taking form ended by hand, plus a `Global`-only wrapper with
  `Drop`. Two types for one thing; with `drop` able to need the
  allocator, the one form covers both.
- **No ambient rule, `Global` passed like any root.** Every function
  that boxes would need `&mut Global` written in its signature.
- **`&self` allocators, as Rust's.** One arena could serve many
  containers at once, but the first version has no interior mutability,
  so that waits for the RFC that adds it.

## Prior art

- Rust's `Allocator` trait (unstable, `allocator_api`): `&self` methods,
  `Box<T, A>` and `Vec<T, A>` store `A`, `Global` the default.
- Zig passes an allocator to every allocating call (`ArrayListUnmanaged`),
  and stores it only in managed containers; the unmanaged form is the
  one this RFC keeps, with Proverb's `needs` finding the allocator.
- Odin's implicit `context.allocator` is an ambient allocator found at
  the call, as `Global` is here, though Odin's can be swapped at run
  time.
- Iris's `gen_heap` has one heap and allocation as a single step; it has
  no notion of memory changing hands between owners.

## Unresolved questions

Listed with recommendations in `issues/allocators-feed-the-heap.md`:

- **D1.** Birth only through `adopt` (recommended), or keep RFC 0082's
  trusted Share-giving declarations as a second way.
- **D2.** `Allocator` methods keep `&mut self` (recommended, chapter 9;
  the first version has no interior mutability), or move to `&self`
  with a mechanism for interior mutability in a later RFC.
- **D3, decided 2026-12-19.** Containers store no allocator; every
  allocating or freeing call and `Drop` take it through `needs(&mut A)`.
- **D4.** `Ambient` as a derived marker trait (recommended), or a
  `#[lang]` exception for `Global` alone.
- **D7, decided 2026-12-23.** `adopt` and `release` are declared once in
  foundation, and any module may call them.
- **D8, decided 2026-12-23.** A mem block is lent by a `using` block. On
  2026-12-24 the owner chose two numbers for its size and alignment, and the
  name `MemBlock`, since it is not tied to the stack.
- **D6, decided 2026-12-23.** The law of `Fungible` is about two values
  held at once, `fn same(a: &Self, b: &Self)`.
- **D5 (RFC 0082's Q4).** The range permission: `Grants<T, a, n, f>` with
  `Seq` state, split and joined by index (recommended), a ghost sequence
  of single `Grant`s, or `Bytes` ranges only.

Build order after acceptance: the Lean model (fresh blocks, `adopt`,
`release`, their books and clean-return proofs), then `foundation`,
then `std::heap` (`Bytes`, `Grants`, `Heap::adopt`, `System`), then `Box`
and `Vec`.
