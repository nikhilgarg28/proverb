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
   Corp's Shares. A static and a local of the current function give one too.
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
is one `Box<T, A = Global>` and one `Vec<T, A = Global>`. Every call that
may allocate or free, `Drop` included, takes the allocator through
`needs(&mut A)`. An allocator is therefore `Fungible`: an arena is branded
by the ledger asset it creates, so two `Arena<k>` never exist together. For
an arena to satisfy it, the law of `Fungible` changes to speak of two values
held at once (`perm.fungible`), where RFC 0080 (D22) made it speak of every
two snapshots.
`Global` is *ambient*: a call that needs it finds one without the caller
holding it, so `Box<T>` and `Vec<T>` code writes nothing about
allocators.

Accepting this authorizes changing `env.birth` (accepted with RFC 0082,
not yet built), `mem.alloc.trait`, `mem.alloc.sys` and `mem.containers`
(chapter 9), and adding `env.fresh`, `corp.adopt` and `heap.bytes`.

A trial build of `corp.adopt`, `heap.bytes`, `mem.alloc.trait`,
`mem.alloc.ledger`, `mem.alloc.arena` and the two rule changes they need is on
the branches of PRs 463 and 562, and the signatures below are the ones it has.
`StackBlock` is not built. The two examples of a stack block that must be
refused, and the one that is accepted, were checked there with a function that
takes the block's `Fresh` in place of the `using` block.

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
is either tagged by exactly one Corp or held by exactly one `Fresh`, whose
size and alignment are the block's.

`env.fresh`: a trusted declaration in any module may give a `Fresh` in its
results or `gives`; giving one states that the block is fresh, with the
size, alignment and origin its type names. A trusted declaration may take
a `Fresh` by value, as a parameter or in `needs`, and must then name its origin with a declared constant: that is
the C function's statement of which allocator it returns memory to. No trusted
declaration takes a `&mut Fresh`. `Fresh` is the only sealed type a
trusted declaration outside its declaring module may give, and that is
safe because a `Fresh` holds no Corp's Shares, so no Corp's books depend
on it.

```
const MMAP: AllocId = AllocId::named(1);

use "sys/mman.h" {
    trusted "mmap: n fresh bytes, page aligned, or MAP_FAILED"
    fn mmap_anon(size: usize)
        -> Option<(a: Loc, n: Nat, p: Ptr<u8>, f: Fresh<a, n, PAGE, MMAP>, at: @(p.loc() === a && n === size))>
        needs(@(size > 0));
    trusted "munmap: returns a block mmap gave"
    fn munmap<a: Loc, n: Nat, al: Nat>(p: Ptr<u8>, f: Fresh<a, n, al, MMAP>) needs(@(p.loc() === a));
}
```

`munmap` takes the `Fresh` as a parameter, not in `needs`, because the call
finds the size and alignment from the value it is given.

With the origin in the `Fresh`, the guarantees of `mem.alloc.guarantees`
(not freed twice, not freed to the wrong allocator, not freed through an
interior pointer) hold for C allocators without a separate `Block`:
chapter 9's `Block` stays for allocators written in Proverb, which keep
their own ledger (`mem.alloc.ledger`).

### Memory of the program's own (`mem.stack-block`, `static.mut.block`)

C is not the only source of a block. A function's frame and a static are
memory too, and an arena may want either as its first page.

**A local.** `StackBlock` is uninitialized storage in the frame of the
function that declares it. A `using` block lends it:

```
// foundation::mem
pub struct StackBlock<const N: usize, const ALIGN: usize> { .. }

impl<const N: usize, const ALIGN: usize> ScopeMut for StackBlock<N, ALIGN> {
    type Key = Loc;
    type Inside<a: Loc> = Ptr<u8>;
    type Held<a: Loc> = Fresh<a, N, ALIGN, STACK>;

    trusted fn enter(&mut self) -> (a: Loc, p: Ptr<u8>) gives(Self::Held<a>, @(p.loc() === a));
    trusted fn exit<a: Loc>(&mut self) needs(Self::Held<a>);
}
```

Each entry gives a new `a`. `exit` runs on every way out of the block
(RFC 0087) and needs the `Fresh`, so a program that leaves while part of
the block is in use does not compile:

- A container over the block still owns part of its bytes, so no `Fresh`
  can be made.
- A `Fresh` that was leaked is not there for `exit` to take.
- Proverb has no unwinding, and `abort` ends the process, so there is no
  way out that skips `exit`.

The body consumes the `Fresh` in `adopt` and gets an equal one from
`release`. RFC 0087 lets a body lend what its block holds and not consume
it. The rule this needs, that the block holds a permission of the type
`Held<a>` at every exit, whichever value it is, is a separate RFC (the
owner approved its direction on 2026-12-23), and `StackBlock` waits for it.

No C function takes `STACK` as an origin, so the block cannot reach `free`.
A frame larger than a page must touch each of its pages in order
(`mem.stack-block`), so that it reaches the guard page and does not
pass over it.

**A static.** A `static mut` of type `StaticBlock<N, ALIGN>` declares
uninitialized storage that takes no space in the program file:

```
static mut POOL: StaticBlock<{1 << 20}, 4096> = StaticBlock::uninit();

fn first_page() -> Option<(a: Loc, page: Raw<a, {1 << 20}>)> needs(&Globals, &Heap) {
    let (a, p, block) = POOL.acquire()?;      // None while someone holds it
    Some((a, Raw::adopt(p) # {f: block}))
}
```

`acquire` and `release` are those of every `static mut`
(`static.mut.acquire`), with a `Fresh<a, N, ALIGN, POOL>` in place of the
cell permission. A run-time flag records whether the block is out, so it is
handed out once until it is released. The origin is the static itself, so
one static's block is not given back to another. A program that never
releases it keeps it for the whole run.

### Adoption (`corp.adopt`)

```
// foundation::corp
#[derive(Phantom, !Discard)]
pub struct Born<K: ?Discard, a: Loc, n: Nat, al: Nat, from: AllocId> { _seal: () }

#[attr(Erase)]
pub trusted "Every Corp keeps its books when a fresh block is born to it"
fn adopt<S: Charter, K: Corp<Stake = S>>(
    a: Loc, n: Nat, al: Nat, from: AllocId, x: S, f: Fresh<a, n, al, from>)
    -> (born: Born<K, a, n, al, from>, claim: Holding<S, K, x>, start: @(a.addr().off === 0))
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
pub struct Bytes<a: Loc, n: Nat> { ... }     // private claim to the bytes
#[derive(Phantom, !Discard)]
pub struct Receipt<a: Loc, n: Nat> { ... }   // private return authority
impl<a: Loc, n: Nat> Receipt<a, n> {
    pub logic fn issuer(self: Snap<Self>) -> Issuer;       // who takes the bytes back
    pub logic fn align(self: Snap<Self>) -> Nat;           // of the block the bytes are in
    pub logic fn issued(t: Snap<Self>) -> @(Self::issuer(t) !== Issuer::Nobody);
}
impl<a: Loc, n: Nat> Bytes<a, n> {
    pub logic fn align(self: Snap<Self>) -> Nat;           // of the first byte
    pub logic fn align_at(self: Snap<Self>, k: Nat) -> Nat;
    pub logic fn block_align(self: Snap<Self>) -> Nat;     // of the block the bytes are in
}

#[derive(Phantom, !Discard)]
pub struct Spent<a: Loc, n: Nat> { ... }     // what a cell made from Bytes leaves behind
impl<a: Loc, n: Nat> Spent<a, n> {
    pub logic fn block_align(self: Snap<Self>) -> Nat;
    pub logic fn align(self: Snap<Self>) -> Nat;
    pub logic fn size(self: Snap<Self>) -> Nat;   // width of one cell
    pub logic fn count(self: Snap<Self>) -> Nat;
}

impl Heap {
    pub fn adopt<a: Loc, n: Nat, al: Nat, from: AllocId>(p: Ptr<u8>, f: Fresh<a, n, al, from>)
        -> (b: Bytes<a, n>, ticket: Receipt<a, n>)
        needs(&Heap, @(is_pow2(al)), @(p.loc() === a && n > 0))
        gives(@(ticket.issuer() === Issuer::Direct(from) && ticket.align() === al),
              @(b.align() === al && b.block_align() === al));
    pub fn release<a: Loc, n: Nat, al: Nat, from: AllocId>(b: Bytes<a, n>, ticket: Receipt<a, n>)
        -> Fresh<a, n, al, from>
        needs(@(n > 0 && ticket.issuer() === Issuer::Direct(from)),
              @(ticket.align() === b.block_align()), aligned: @(al === ticket.align()));
}

impl<a: Loc, n: Nat> Bytes<a, n> {
    // a cell of T over the whole block: the exchange RFC 0082's try_alloc makes
    pub fn into_grant<T: ?Discard>(self) -> (g: Grant<T, a, FULL>, rest: Spent<a, n>)
        needs(@(layout_size<T>() === n && layout_align<T>() <= self.align()))
        gives(@(rest.size() === layout_size<T>() && rest.count() === 1),
              @(g.slot() === Slot::Uninit),
              @(rest.block_align() === self.block_align() && rest.align() === self.align()));
    pub fn from_grant<T: ?Discard>(g: Grant<T, a, FULL>, rest: Spent<a, n>) -> (b: Bytes<a, n>)
        needs(@(g.slot() === Slot::Uninit), @(rest.size() === layout_size<T>() && rest.count() === 1))
        gives(@(b.block_align() === rest.block_align() && b.align() === rest.align()));
}
```

`Bytes` is what RFC 0082 called the private Share of a block's bytes, made
public. A `Receipt` says who takes the bytes back:

```
// std::alloc
#[derive(Logical, Copy)]
pub enum Issuer {
    Direct(AllocId),         // the source that a `Fresh` names
    Ledger(Asset<Loans>),    // an allocator written in Proverb, by the ledger of its loans
    Nobody,                  // hands out nothing, so no receipt names it
}
```

The receipt that `Heap::adopt` gives keeps the linear `Born` record, with the
block's base, size, alignment and source. The Heap must combine
that receipt with the claim to all of the block's bytes to recover the whole
born stake. A receipt cannot be split or copied, and only `Heap::adopt`
makes one whose issuer is `Direct`. A strict prefix, an interior suffix
and a synthetic empty allocation therefore cannot supply those inputs.
The location includes the allocation identity, even across address reuse.
Only positive intervals split, at a strictly interior offset. Join requires
adjacency in the same backing block. Both keep the block's alignment, and a
split and its reunion restore the alignment of the first byte. The bytes do
not say which source the block came from: the receipt does, and the block's
alignment, which both name, ties the two together. The caller of `release`
names the alignment and the source of the `Fresh` it wants, because it is the
one who hands the block on, and proves both of the receipt.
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
    pub paired: @(ticket.align() === bytes.block_align()),
}

// Heap::adopt and Heap::release, with the pointer kept beside what they give
impl<a: Loc, n: Nat> Raw<a, n> {
    pub fn adopt<al: Nat, from: AllocId>(p: Ptr<u8>) -> (raw: Self)
        needs(&Heap, f: Fresh<a, n, al, from>, @(is_pow2(al)), @(p.loc() === a && n > 0))
        gives(@(raw.ticket.issuer() === Issuer::Direct(from)),
              @(raw.bytes.align() === al && raw.bytes.block_align() === al));
    // the block for the source that its receipt names
    pub fn release<al: Nat, from: AllocId>(self) -> (p: Ptr<u8>, f: Fresh<a, n, al, from>)
        needs(@(n > 0 && self.ticket.issuer() === Issuer::Direct(from)),
              aligned: @(al === self.bytes.block_align()))
        gives(@(p.loc() === a));
}

pub trait Allocator: Fungible {
    logic fn id() -> Issuer;           // one identity per type: no two values coexist
    fn alloc(&mut self, size: usize, align: usize)
        -> Option<(a: Loc, n: Nat, r: Raw<a, n>,
                   h: @(n === size && r.ticket.issuer() === Self::id() && r.bytes.align() >= align))>
        needs(&Heap, @(size > 0 && is_pow2(align)));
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
is `Fungible` because it holds the whole Share at an asset it created, which
its type names, and that Share's stake says what the arena's state is.

A container takes `A: ?Discard + Allocator`. An arena is linear, since
dropping one would lose the page its caller gave it, so a bound that says
only `A: Allocator` refuses it.

### The arena (`mem.alloc.arena`)

```
// std::arena, also exported by std::alloc
#[derive(Logical, Copy)]
pub struct ArenaKey {              // which arena
    loans: Asset<Loans>,           // the ledger of its loans
    state: Asset<ArenaBook>,       // the Share of its own state
    pub page: Loc, pub room: Nat,  // the first page its caller gave: `room` bytes at `page`
    pub source: Issuer,            // who takes that page back
    pub align: Nat,                // the alignment of the block it is in
}

#[derive(!Discard)]
pub struct Arena<k: ArenaKey, B: ?Discard + Allocator = Global> { ... }

impl<k: ArenaKey, B: ?Discard + Allocator> Arena<k, B> {
    pub logic fn live(self: Snap<Self>) -> Nat;               // how many loans are out

    // every page comes from `pages`, the first one with the first allocation
    pub fn new(pages: B) -> (key: ArenaKey, arena: Arena<key, B>)
        gives(@(key.room === 0), @(arena.live() === 0));
    // starts in a page of the caller's
    pub fn start_in<page: Loc, room: Nat>(first: Raw<page, room>, size: usize, align: usize, pages: B)
        -> (key: ArenaKey, arena: Arena<key, B>)
        needs(@(room > 0 && size === room), @(align <= first.bytes.align()))
        gives(@(key.page === page && key.room === room),
              @(key.source === first.ticket.issuer() && key.align === first.bytes.block_align()),
              @(arena.live() === 0));

    pub fn is_unused(&self) -> (unused: bool)                 // reads the count
        gives(@(unused === true ==> self.live() === 0));
    // empties it, for the next request or frame
    pub fn reset(&mut self)
        needs(@(self.live() === 0)) gives(@(final!(self).live() === 0));

    // ends it
    pub fn finish(self) -> (pages: B)
        needs(@(k.room === 0), @(self.live() === 0));
    pub fn finish_in<page: Loc, room: Nat>(self) -> (first: Raw<page, room>, pages: B)
        needs(@(room > 0 && k.page === page && k.room === room), @(self.live() === 0))
        gives(@(first.ticket.issuer() === k.source && first.bytes.block_align() === k.align));
}
impl<k: ArenaKey, B: ?Discard + Allocator> Allocator for Arena<k, B> {
    logic fn id() -> Issuer { Issuer::Ledger(k.loans) }
    ..
}

// An allocator that never has a page.
pub struct NoPages {}
impl Allocator for NoPages { logic fn id() -> Issuer { Issuer::Nobody } .. }
```

**Where pages come from.** An arena takes its pages from an allocator `B`
that its caller gives it, and does not know what it is: the heap, `mmap`,
another arena, or a pool of the program's own. An allocation moves the
arena's position in its page past the bytes it gives. When the page is full,
the arena asks `B` for the next, of twice the size or, if a request needs
more, of that size. If `B` has no room for that, it asks for what the request
needs. If `B` has none either, the allocation fails and the arena is as
before. The arena keeps its full pages in a list whose own memory comes from
`B` too (`Vec`'s `Parts`, below).

**A first page of the caller's.** `start_in` begins in a page the caller has:
a stack block, a static, pages from `mmap`, or a block from another allocator.
The arena never frees that page. `finish_in` gives it back whole, so the
caller can end the `using` block it came from, release the static, or unmap
it. The page's size and alignment are erased in `Raw`, so `start_in` takes
them as numbers. The key says which page it was, and `finish` is refused for
an arena that has one, so the page is never lost.

**A fixed size.** `start_in(page, size, align, NoPages {})` is an arena that
never grows and never touches the heap. `NoPages` answers each request with
none. Nothing is ever issued by `Issuer::Nobody`, so its `free` cannot be
called.

**One lifetime.** A return subtracts one from the count of loans, and no
memory is used again before the arena is reset or ends. `reset` empties the
arena: it keeps the page it lends from now, which is the newest and as a rule
the largest, and starts again at that page's beginning. It frees every other
page it took from `B`. An arena that is reset once per request therefore soon
has one page that holds a whole request, and calls `B` no more. `finish` frees
every page it took from `B`, and gives `B` back.

Both need a proof that nothing is lent. Code that is generic over
`A: Allocator` cannot say what it leaves in an arena, because it does not
know that `A` is one. Its caller learns that nothing is left from
`is_unused`, a test of the count at run time.

**The arena owns `B`.** `Allocator::alloc` has one contract for every
allocator, so an arena cannot ask its caller for `B` there. The trait would
have to name an inner allocator, and all code generic over `A` would need
`&mut A` and `&mut A::Inner`, and one more for each arena inside an arena.
Containers do not store their allocator because many of them share one. An
arena has its own `B`, and an arena over `Global` stores nothing for it. While
an arena takes pages from another arena, nothing else can allocate from that
one. An allocator that borrows its parent can lift that later without a change
to `Arena`.

Two arenas of one key hold equal values of `B`, because `B` is `Fungible`
too. So an arena is `Fungible` whatever `B` is.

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
the whole. What it can know of them is that they are one Share, or two parts
of the whole. That is the trusted rule (`perm.rules.validate-two.borrowed`,
revised; the owner's decision, 2026-12-23):

```
// foundation::perm, in `impl Share<C, asset, x>`
#[attr(Erase)]
pub trusted "Two borrowed shares are one share, or two whose join is valid"
fn one_or_two<y: C>(first: &Share<C, asset, x>, second: &Share<C, asset, y>)
    -> @(x === y || C::valid(C::join(x, y)));

// was trusted; now proved from `one_or_two`
#[attr(Erase)]
pub fn validate_two<y: C>(first: &Share<C, asset, x>, second: &Share<C, asset, y>, distinct: @(x !== y))
    -> @(C::valid(C::join(x, y)));
```

An arena keeps its state in the stake of its Share, and `ArenaBook` has no
valid join of two states. So two borrowed arenas of one key have the same
stake, and the states are equal. With `validate_two` alone, an arena would first need
a proof that its two states are equal or not, and it has none. This
is why the arena updates the Share when it allocates and when it takes
memory back. The rule trusts no more than before: one Share has one stake,
and two Shares are parts of a whole whose stake is valid.

`same` is not a logic fn, whose parameters are logical values only
(`logic.fn.signature`). It is not `#[attr(Erase)]` either: an arena has a
run-time representation, and an erased function takes none (`fn.erase`). It
runs, so an implementation that does not return proves nothing.

A logical or `Phantom` type implements the law as before. What is lost is a
call from a logic fn or an erased function that knows only `T: Fungible`. A
type whose equality is wanted there states it as its own logic fn over two
snapshots, and `same` calls that.

### An allocator's loans (`mem.alloc.ledger`)

An arena keeps its backing receipt, and enters each slice it hands out as
one loan in a ledger. Any allocator written in Proverb can use the same two
types:

```
// std::loans, all erased
pub struct Out { pub at: Nat -> Option<Span> }                // what is out, by serial number
pub struct Ledger<k: Asset<Loans>, out: Out> { ... }          // the allocator's side
pub struct Lent<k: Asset<Loans>, i: Nat, at: Loc, len: Nat, align: Nat> { ... }   // one loan

pub fn open() -> (k: Asset<Loans>, out: Out, book: Ledger<k, out>) gives(@(out === none()));
impl<k: Asset<Loans>, out: Out> Ledger<k, out> {
    // enters loan `i`, which must be free; every other entry stays
    pub fn lend<next: Out, i: Nat, at: Loc, len: Nat, align: Nat>(self, ..)
        -> (book: Ledger<k, next>, entry: Lent<k, i, at, len, align>);
    // takes loan `i` back, and learns that it is what the book says
    pub fn settle<next: Out, i: Nat, at: Loc, len: Nat, align: Nat>(self, entry: Lent<k, i, at, len, align>, ..)
        -> (book: Ledger<k, next>)
        gives(@((out.at)(i) === Option::Some(Span { at, len, align })));
}
// std::heap: a loan as the receipt a borrower gets, and back
impl<a: Loc, n: Nat> Receipt<a, n> {
    pub fn of_loan<k: Asset<Loans>, i: Nat, al: Nat>(entry: Lent<k, i, a, n, al>) -> (ticket: Self)
        needs(@(n > 0), @(is_pow2(al)))
        gives(@(ticket.issuer() === Issuer::Ledger(k) && ticket.align() === al));
    pub fn into_loan<k: Asset<Loans>>(self) -> (i: Nat, al: Nat, entry: Lent<k, i, a, n, al>)
        needs(@(self.issuer() === Issuer::Ledger(k)))
        gives(@(al === self.align()));
}
```

A receipt for a loan names the ledger as its issuer, so it cannot be given to
a C allocator, nor to another arena. Taking the loan back
consumes the receipt and the uncarved slice, and shows that the slice is the
one the ledger lent under that number. The bytes an arena has not lent are one
claim, whatever lies between them, and a slice that comes back joins it. Once
nothing is out, that claim is all of the first page, and the arena can give
the page back with the receipt it kept.
The Lean model of the ledger is `lean/Proverb/Machine/Arena.lean`.

### Members that name their type's indices (`core.check.trait`)

`Arena<k, B>::id()` is `Issuer::Ledger(k.loans)`: it names `k`, an
index of the implementation. `core.check.trait` rejected that, because a
logical member is checked once as a term over types alone. It now says (the
owner's decision, 2026-12-23): a logical member may name an index that the
implementation's type or the trait's type arguments fix. Selecting the
implementation at a type instantiates the member with that type's indices. An
index that only the trait's own indices fix is still not available, because
the selection does not know it:

```
impl<k: Asset<Loans>> Allocator for Pool<k> {
    logic fn id() -> Issuer { Issuer::Ledger(k) }     // accepted: `Pool<k>` fixes `k`
}
impl<n: Nat> Holds<n> for Page {                      // `trait Holds<n: Nat>`
    logic fn size() -> Nat { n }                      // rejected: only the trait's index fixes `n`
}
```

### Identities and the system allocator

`AllocId` stays opaque (`mem.alloc.id`). `SYS` and `MMAP` stand for the
sources that `System` and `Pages` name in `id()`: an opaque type has no
complete constant to write in a spec. An allocator over a C source has the
identity `Issuer::Direct(..)` of that source, and `Global::id()` is
`System::id()` unless the program names another.
No receipt has the issuer `Issuer::Nobody`, which `NoPages` names.
An allocator written in Proverb has the identity `Issuer::Ledger(k)`, where
`k` is a ledger it creates, so two arenas never share one and neither is ever
taken for a C allocator.

The system allocator (`mem.alloc.sys`, revised) is checked code over the
C binding, which gives and takes a `Fresh` whose origin is `SYS`:

```
// std::alloc
pub struct System;
impl Allocator for System {
    logic fn id() -> Issuer { Issuer::Direct(SYS) }
    fn alloc(&mut self, size: usize, align: usize) -> Option<(a: Loc, n: Nat, r: Raw<a, n>, h: ..)>
        needs(&Heap, @(size > 0 && is_pow2(align)))
    {
        let (a, n, p, f, at) = aligned_alloc(align, size)?; // trusted: gives Fresh<a, n, align, SYS>
        Some((a, n, Raw::adopt(p) # {f: f}, _))
    }
    fn free<a: Loc, n: Nat>(&mut self, r: Raw<a, n>)
        needs(@(n > 0 && r.ticket.issuer() === Self::id()))
    {
        let al: Nat = Bytes::block_align(snap!(r.bytes));
        let (p, f) = r.release<{al}, {SYS}>();
        free(p, f)                                         // trusted: takes Fresh<a, n, al, SYS>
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
pub struct Box<T: ?Discard, A: ?Discard + Allocator = Global> {
    ptr: Ptr<T>, a: Loc, at: @(ptr.loc() === a),
    grant: Grant<T, a, FULL>, full: @(matches!(grant.slot(), Slot::Init(_))),
    n: Nat, sized: @(n === layout_size<T>()),
    rest: Spent<a, n>, carved: @(rest.size() === layout_size<T>() && rest.count() === 1),
    ticket: Receipt<a, n>,
    from: @((n > 0 ==> ticket.issuer() === A::id()) && ticket.align() === rest.block_align()),
    _alloc: PhantomData<A>,
}

impl<T: ?Discard, A: ?Discard + Allocator> Box<T, A> {
    pub fn try_new_in(x: T) -> Result<Self, T> needs(&Heap, &mut A);
    pub fn into_inner(self) -> T needs(&mut A);
}
impl<T> Box<T> {
    pub fn new(x: T) -> Self needs(&Heap, &Abort);      // over Global, ambient; aborts on failure
}
impl<T: ?Discard, A: ?Discard + Allocator> Deref for Box<T, A> { ... }  // self.ptr.via(&self.grant)
impl<T: ?Discard, A: ?Discard + Allocator> DerefMut for Box<T, A> { ... }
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
  find it at the call. A `Box<T>` is one pointer at run time.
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

`Vec<T, A: ?Discard + Allocator = Global>` has the same shape, with a range of cells
in place of one `Grant`:

```
// std::vec
pub struct Vec<T: ?Discard, A: ?Discard + Allocator = Global> {
    ptr: Ptr<T>, a: Loc, at: @(ptr.loc() === a),
    cap: usize, len: usize, fits: @(len <= cap),
    cells: Grants<T, a, cap, FULL>,
    filled: @(forall i: Nat. i < cap ==> (i < len <==> matches!(cells.slots()[i], Slot::Init(_)))),
    n: Nat, sized: @(n === cap * layout_size<T>()),
    rest: Spent<a, n>, carved: @(rest.size() === layout_size<T>() && rest.count() === cap),
    ticket: Receipt<a, n>,
    from: @((n > 0 ==> ticket.issuer() === A::id()) && ticket.align() === rest.block_align()),
    _alloc: PhantomData<A>,
}
impl<T: ?Discard, A: ?Discard + Allocator> Vec<T, A> {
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

An arena keeps a list of its full pages, in memory from `B`. Its state and the
proofs about it know `B` only by its identity, so they are written and checked
once for every `B`. `Parts` is a vector in that form, without its allocator's
type:

```
pub struct Parts<T: ?Discard> { .. }              // linear
impl<T: ?Discard> Parts<T> {
    pub logic fn elems(self: Snap<Self>) -> List<Snap<T>>;
    pub logic fn is_from(p: Snap<Self>, id: Issuer) -> Prop;   // its block, if any, is from `id`
    pub fn new(id: Issuer) -> (p: Self);                       // no elements, no block
}
impl<T: ?Discard, A: ?Discard + Allocator> Vec<T, A> {
    pub fn into_parts(self, id: Issuer, named: @(A::id() === id)) -> (p: Parts<T>)
        gives(@(p.elems() === self.elems()), @(Parts::is_from(snap!(p), id)));
    pub fn from_parts(p: Parts<T>, id: Issuer, kept: @(Parts::is_from(snap!(p), id)), named: @(A::id() === id))
        -> (v: Self) gives(@(v.elems() === p.elems()));
}
```

Only as a `Vec` over the same allocator can it grow or give its block back.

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
              @(rest.block_align() === self.block_align() && rest.align() === self.align()));
    pub fn from_grants<T: ?Discard, m: Nat>(g: Grants<T, a, m, FULL>, rest: Spent<a, n>) -> (b: Bytes<a, n>)
        needs(@(every_is(g.slots(), snap!(Slot::Uninit))),
              @(rest.size() === layout_size<T>() && rest.count() === m))
        gives(@(b.block_align() === rest.block_align() && b.align() === rest.align()));
    // the first k bytes, and the rest at a.offset + k
    pub fn split_at(self, k: Nat) -> (b: Loc, m: Nat, l: Bytes<a, k>, r: Bytes<b, m>)
        needs(@(0 < k && k < n))
        gives(@(l.block_align() === self.block_align() && r.block_align() === self.block_align()),
              @(b === a.byte(k) && m === n - k && m + k === n && l.align() === self.align()
                && r.align() === self.align_at(k)));
    pub fn join<b: Loc, m: Nat, k: Nat>(l: Bytes<a, n>, r: Bytes<b, m>) -> (j: Bytes<a, k>)
        needs(@(b === a.byte(n) && l.block_align() === r.block_align()), @(n > 0 && m > 0), @(k === n + m))
        gives(@(j.block_align() === l.block_align() && j.align() === l.align()));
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
pub fn nothing(align: usize) -> (a: Loc, p: Ptr<u8>, b: Bytes<a, 0>, ticket: Receipt<a, 0>)
    needs(@(is_pow2(align)))
    gives(@(ticket.align() === b.block_align()), @(p.loc() === a && b.align() === align));
pub fn forget_nothing<a: Loc, n: Nat>(b: Bytes<a, n>, ticket: Receipt<a, n>) needs(@(n === 0), @(ticket.align() === b.block_align()));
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
| `env.fresh` | `litmus/allocator/fresh-from-any-module.accept.prvb`, `litmus/allocator/fresh-forged.reject.prvb`, `litmus/allocator/fresh-unstated.reject.prvb` |
| `mem.stack-block` | `litmus/allocator/stack-block-arena.accept.prvb`, `litmus/allocator/stack-block-in-use.reject.prvb`, `litmus/allocator/stack-block-early-return.reject.prvb` |
| `static.mut.block` | `litmus/allocator/static-block-arena.accept.prvb`, `litmus/allocator/static-block-other-static.reject.prvb` |
| `mem.alloc.arena` | `litmus/allocator/arena-from-allocator.accept.prvb`, `litmus/allocator/arena-in-arena.accept.prvb`, `litmus/allocator/arena-fixed-size.accept.prvb`, `litmus/allocator/arena-reset.accept.prvb`, `litmus/allocator/stack-block-arena.accept.prvb`, `litmus/allocator/arena-finish-in-use.reject.prvb`, `litmus/allocator/arena-reset-in-use.reject.prvb`, `litmus/allocator/arena-finish-keeps-page.reject.prvb` |
| `corp.adopt` | `litmus/allocator/adopt-any-corp.accept.prvb`, `litmus/allocator/release-partial-stake.reject.prvb` |
| `env.birth` | `litmus/allocator/fresh-from-any-module.accept.prvb`, `litmus/allocator/birth-share-from-c.reject.prvb`, `litmus/allocator/birth-claim-from-c.reject.prvb` |
| `heap.bytes` | `litmus/allocator/bytes-into-grant.accept.prvb`, `litmus/allocator/bytes-too-small.reject.prvb`, `litmus/allocator/bytes-too-large.reject.prvb`, `litmus/allocator/zero-release.reject.prvb`, `litmus/allocator/zero-split.reject.prvb` |
| `mem.alloc.trait` | `litmus/allocator/mmap-allocator.accept.prvb`, `litmus/allocator/free-to-other-allocator.reject.prvb`, `litmus/mem-alloc/raw-to-its-allocator.accept.prvb`, `litmus/mem-alloc/raw-to-other-allocator.reject.prvb` |
| `mem.alloc.sys` | `litmus/allocator/box-new-in.accept.prvb`, `litmus/allocator/free-to-other-allocator.reject.prvb` |
| `mem.containers` | `litmus/allocator/box-new-in.accept.prvb`, `litmus/allocator/box-not-allocator.reject.prvb`, `litmus/allocator/box-drop-without-arena.reject.prvb`, `litmus/mem-containers/box-after-move.reject.prvb`, `litmus/mem-containers/vec-index-after-push.accept.prvb`, `litmus/mem-containers/vec-index-past-end.reject.prvb`, `litmus/mem-containers/vec-not-released.reject.prvb`, `litmus/mem-containers/vec-swap.accept.prvb`, `litmus/mem-containers/linked-list.accept.prvb`, `litmus/mem-containers/linked-list-value.reject.prvb` |
| `heap.grants` | `litmus/allocator/grants-split-join.accept.prvb`, `litmus/allocator/grants-split-past-end.reject.prvb`, `litmus/allocator/grants-one-cell.accept.prvb`, `litmus/allocator/grants-join-not-adjacent.reject.prvb`, `litmus/allocator/move-run.accept.prvb`, `litmus/allocator/move-occupied.reject.prvb`, `litmus/allocator/move-hole.reject.prvb` |
| `fn.contract.ambient` | `litmus/allocator/global-is-ambient.accept.prvb`, `litmus/allocator/heap-not-ambient.reject.prvb`, `litmus/allocator/ambient-with-private-field.reject.prvb` |
| `core.check.trait` | `litmus/allocator/id-names-type-index.accept.prvb`, `litmus/allocator/id-names-type-index.reject.prvb` |
| `perm.rules.validate-two.borrowed` | `litmus/allocator/borrowed-shares-one-or-two.accept.prvb`, `litmus/allocator/borrowed-shares-may-be-one.reject.prvb` |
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
| `mach.model` | Every live block is tagged by exactly one Corp or held by exactly one `Fresh`, whose size and alignment are the block's. |
| `perm.fungible` | `Fungible` has one member, `fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b))`: any two values held at once have the same snapshot. The two arguments may be one value. Replaces the law over every two snapshots (RFC 0080, D22). |
| `fn.contract.fungible` | "Any two values of the type are equal" reads "any two values of the type held at once are equal". |
| `corp.trait` | At a Corp's asset a Share is created only by `adopt` and given up only by `release`, in place of "a birth" and "a retire". |
| `env.birth` | Its first clause applies to sealed types other than `Share` and `Fresh`. No trusted declaration may give a `Share` at a Corp's asset, and none births memory into a Corp. |
| `heap.grant` | A Grant is made from Heap `Bytes` (`into_grant`) and given back to them (`from_grant`); `try_alloc`, `alloc` and `free` become `Box`'s and the allocators' business. Allocation still needs the root permission `Heap`. |
| `perm.rules.validate-two.borrowed` | The sixth trusted step is One-or-two: from `&Share<C>(asset, a)` and `&Share<C>(asset, b)` it gives `@(a === b \|\| valid(join(a, b)))`, with no condition. Validate-two for borrowed shares follows from it, and still needs `a !== b`. |
| `core.check.trait` | A generic implementation's witness may also mention each of its indices that an index of its receiver or arguments fixes. Selecting the implementation at types instantiates the witness with them. An index that only the trait's indices fix is not known where the implementation is selected, and a witness that mentions one is rejected. |
| `mem.alloc.id` | An allocator's identity is an `Issuer`: `Direct(id)` for a C source, whose `AllocId` is a constant such as `SYS`, or `Ledger(k)` for an allocator written in Proverb, where `k` is the asset of the ledger it creates. `Nobody` issues nothing: it is the identity of an allocator that never has memory. |
| `mem.alloc.block` | An allocator written in Proverb gives `Lent<k, i, at, len, align>` in place of `Block`: loan `i` of its ledger. A C allocator's entry is the origin of its `Fresh`. The borrower holds either one in a `Receipt`. |
| `mem.alloc.ledger` | The record maps serial numbers to loans, each a location, a length and the alignment of its block. The allocator holds `Ledger<k, out>`; `lend` adds an entry and `settle` removes it. |
| `mem.alloc.sys` | The C binding gives and takes a `Fresh` whose origin is `SYS`; `System` is checked code that adopts and releases through `Heap`. |
| `mem.alloc.trait` | `Allocator: Fungible` has `logic fn id() -> Issuer`, one per type; `alloc` needs `&Heap` and gives a `Raw<a, n>` of Heap `Bytes` with a receipt issued by `Self::id()`. `free` needs that issuer and positive size. |
| `mem.alloc.failure` | Unchanged in meaning; `Box::try_new_in` returns `Err(x)`, and only `Box::new` over `Global` aborts. |
| `mem.containers` | A container stores no allocator, and retains a receipt whose issuer is `A::id()`. Every call that may allocate or free, and its `Drop`, takes the allocator through `needs(&mut A)`. Its bound is `A: ?Discard + Allocator`. |
| `mem.containers.sys` | The everyday form is the same type at its default allocator, `Box<T>` = `Box<T, Global>`, not a separate wrapper; `Global` is ambient. |
| `mem.containers.release` | `Dissolve` is indexed by the allocator's identity as a logical field, as `Block` is. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Box` and `Vec` gain an allocator parameter with a default, so `Box<T>` keeps its meaning. `Allocator` becomes `Fungible` and gains a per-type `id`; its methods keep `&mut self`. `Ambient` is a new derived marker. |
| Contracts | Container calls and `Drop` impls need `&mut A`. An ambient entry is made at the call when the caller holds none (`fn.contract.ambient`). |
| Contracts, logic and proofs | `adopt` and `release` rest on the books laws. Release additionally requires a clean block. |
| Ownership and permissions | `Fresh`, `Born`, `Receipt`, `Spent` and `Grants` are new sealed, linear permissions; `Grants` answers RFC 0082's Q4. A Corp's Shares come only from `adopt`. `Bytes` becomes public. |
| Erasure and runtime behavior | `Fresh`, `Receipt`, `Bytes`, `Block` and `Grant` erase. Every box is one pointer at run time, whatever its allocator; the allocator is passed to the calls that use it. |
| Modules, compilation and caching | Any module may call `adopt` and `release`. |
| C interoperability | Any module's trusted declaration may give or take `Fresh`; none may give a Corp's Share. `birth-corp-binding.accept.prvb` (RFC 0082) becomes a rejection, and its Corp adopts instead. |
| Diagnostics | A trusted declaration giving a Corp's Share reports P0290 (RFC 0082). A `needs(&mut A)` entry missing at a drop or call reports P0224 (no local of an entry's type in scope). A rejected `#[derive(Ambient)]` reports a new code, P0292 (planned): "a type every module could make cannot have fields, a size, a destructor or a value other than its unit". |
| Trust model and Lean model | Trusted: each C declaration's statement that the block it gives is fresh, as today; `adopt` and `release`; `StackBlock`'s `enter` and `exit`; the block a `StaticBlock` gives. Not trusted: the allocators and the arena. The Lean model of RFC 0082 (`lean/Proverb/Machine`) gains the fresh-block clause of the invariant and the two operations, proved from the `Corp` obligations, and a frame's block as a birth at entry and a retire at exit. |

## Alternatives

- **Keep RFC 0082's birth, and let each allocator be a Corp.** Then a box
  over an arena holds the arena's Shares, not the Heap's, and `Box` must be
  generic over the Corp: the step the owner put off.
- **`adopt` only in the Corp's own module.** Each Corp then declares its
  own pair, and the compiler checks the caller's module. The caller chooses
  nothing that the Corp's laws do not already cover, so the check adds no
  safety (the owner's decision, 2026-12-23).
- **Lend a stack block to a closure.** `with_stack_block(|p, fresh| ..)`
  needs a second trusted way to enter and leave a scope, and a `return` or
  `?` inside the closure leaves only the closure. `using` is the language's
  one way to do this (the owner's decision, 2026-12-23).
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
- **An arena over `Global` only, with a page of the caller's first.** The first
  version of this section. An arena could then not grow from `mmap`ed pages or
  from another arena, and none had a fixed size.
- **An arena that never allocates, and is handed each page.** When a `Vec`
  inside a library call fills the last page, nobody there can hand over
  another, so the call fails.
- **An arena that takes `B` through `needs`.** See "The arena owns `B`".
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
- Arenas: Zig's `ArenaAllocator` grows from any allocator it is given and
  can keep its memory on a reset, and `FixedBufferAllocator` never grows. C++'s
  `monotonic_buffer_resource` starts in a buffer of the caller's and then asks
  an upstream resource, which may be one that always fails. Odin's `Arena` has
  the same three kinds. Rust's `bumpalo` grows from the global heap, and its
  `reset` keeps the newest chunk.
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
- **D8, decided 2026-12-23.** A stack block is lent by a `using` block.
- **D6, decided 2026-12-23.** The law of `Fungible` is about two values
  held at once, `fn same(a: &Self, b: &Self)`.
- **D5 (RFC 0082's Q4).** The range permission: `Grants<T, a, n, f>` with
  `Seq` state, split and joined by index (recommended), a ghost sequence
  of single `Grant`s, or `Bytes` ranges only.

Build order after acceptance: the Lean model (fresh blocks, `adopt`,
`release`, their books and clean-return proofs), then `foundation`,
then `std::heap` (`Bytes`, `Grants`, `Heap::adopt`, `System`), then `Box`
and `Vec`.
