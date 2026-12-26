# RFC 0152: An arena takes its pages from any allocator

- **Status:** draft
- **Issue:** issues/arenas-over-any-allocator.md
- **Supersedes:** none

## Summary

RFC 0090 has an arena that must be given its first page and takes every later
page from the global heap. This RFC makes the arena general. Its caller gives
it the allocator that its pages come from. It can start in a page of the
caller's or without one, it has a fixed size when its allocator never has a
page, and it can be emptied and used again.

Two existing rules change for it, both as the owner decided on 2026-12-23. The
trusted rule about two borrowed Shares now says what is true of any two, and
the old rule is derived from it. A trait's logical member may name an index
that the implementation's type fixes.

Accepting this authorizes the new text of `mem.alloc.arena`, `heap.bytes`,
`perm.fungible.held`, `perm.rules.validate-two.borrowed` and
`core.check.trait`. RFC 0090 is accepted and stays as it is; where the two
differ, this one holds.

`std` and the compiler on main already work this way: the build of RFC 0090 (PR
463) went ahead with the general arena. The examples below were run with the
compiler of PR 723, whose std has the same arena. "Verification" says what each
run showed.

## Motivation

A server wants one arena per connection, emptied after each request. The
arena of RFC 0090 cannot do that:

- It needs a first page, so the caller has to allocate one by hand.
- Later pages come from the global heap. A program that takes its memory from
  `mmap`, from a pool, or from a larger arena cannot use it.
- None has a fixed size. One that starts on the stack may still go to the heap.
- It lends until it ends, so each request needs a new arena.

## Design

### The arena (`mem.alloc.arena`)

```
let (k, arena) = Arena::new(Malloc {});                      // pages from C's allocator
let (j, inner) = Arena::new(arena);                          // pages from another arena
let (k, arena) = Arena::start_in(page, 4096, 16, Malloc {}); // a stack or static page first
let (k, arena) = Arena::start_in(page, 4096, 16, NoPages {}); // that page and no more
```

```
// std::arena, also exported by std::alloc
#[derive(Logical, Copy)]
pub struct ArenaKey {              // which arena
    loans: Asset<Loans>,           // the ledger of its loans
    state: Asset<ArenaBook>,       // the Share of its own state
    pub page: Loc, pub room: Nat,  // the page its caller gave: `room` bytes at `page`
    pub source: Issuer,            // who takes that page back
    pub align: Nat,                // the alignment of the block it is in
}

#[derive(!Discard)]
pub struct Arena<k: ArenaKey, B: ?Discard + Allocator> { ... }

impl<k: ArenaKey, B: ?Discard + Allocator> Arena<k, B> {
    pub logic fn live(self: Snap<Self>) -> Nat;               // how many loans are out

    // every page comes from `pages`, the first one with the first loan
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
        needs(@(k.page === page && k.room === room && room > 0), @(self.live() === 0))
        gives(@(first.ticket.issuer() === k.source && first.bytes.block_align() === k.align));
}
```

**Where pages come from.** An arena does not know what its allocator `B` is. An
allocation moves the arena's position in its page past the bytes it gives. When
the page is full, the arena asks `B` for one of twice the size, of at least 1024
bytes, and more if the request needs it. If `B` has no room for that, it asks
for what the request needs. If `B` has none either, the allocation fails and
nothing more is lent. The list of full pages lies in memory from `B` too.

**A page of the caller's.** `start_in` begins in a page the caller has: a
`MemBlock` on the stack or in a `static mut`, pages from `mmap`, or a block
from another allocator. The arena never frees that page. `finish_in` gives it
back whole. The size and alignment of a `Raw` are erased, so `start_in` takes
them as numbers. The key says which page it was. `finish` is refused for an
arena that has one, so the page is never lost.

**A fixed size.** `NoPages` is an allocator whose every request fails. An arena
over it never grows and never touches the heap.

**Emptying it.** A return subtracts one from the count of loans, and no memory
is used again before the arena is reset or ends. `reset` keeps the page the
arena lends from now, which is the newest and as a rule the largest, and
starts again at that page's beginning. It returns every other page it took to
`B`. An arena that is reset after each request therefore soon has one page that
holds a whole request, and calls `B` no more. A page of the caller's is kept as
well, but an arena that has grown past it does not lend it again.

**Proving that nothing is lent.** `reset` and both ways to end need
`live() === 0`. Code that is generic over `A: Allocator` cannot say what it
leaves in an arena, because it does not know that `A` is one. Its caller learns
that nothing is left from `is_unused`, a test of the count at run time.

**The arena owns `B`.** `Box` and `Vec` do not store their allocator and ask for
it through `needs`. An arena cannot do the same. `Allocator::alloc` has one
contract for every allocator, so the trait would have to name an inner
allocator, and every function generic over `A` would need `&mut A` and
`&mut A::Inner`, and one more for each arena inside an arena. Many containers
share one allocator, but an arena has its own `B`, and an arena over `Malloc`
stores nothing for it. The cost: while an arena takes its pages from another
arena, nothing else can allocate from that one. An allocator that borrows its
parent could lift this later without a change to `Arena`.

An arena is `Fungible` whatever `B` is, because `B` is `Fungible` too, so two
arenas of one key hold equal values of `B`. It is linear, since dropping one
would lose its pages. A container over an arena is therefore generic over
`A: ?Discard + Allocator`.

### Who takes memory back (`heap.bytes`)

RFC 0090 names an allocator by an `AllocId` and marks a receipt `direct` or
not. One type now says both:

```
// std::alloc
#[derive(Logical, Copy)]
pub enum Issuer {
    Direct(AllocId),         // the source that a `Fresh` names
    Ledger(Asset<Loans>),    // an allocator written in Proverb, by the ledger of its loans
    Nobody,                  // hands out nothing, so no receipt names it
}
pub trait Allocator: Fungible { logic fn id() -> Issuer; ... }
```

`Receipt::issuer` is an `Issuer`. Only `Heap::adopt` makes a receipt whose
issuer is `Direct`, so a slice that an arena lent cannot go to C's `free`, nor
to another arena.

The bytes no longer say which source their block came from, because the receipt
does. They say how the block is aligned, `block_align`, which the receipt also
says, and that ties the two together. `Raw<a, n>` holds the proof that they
agree. The caller of `release` names the alignment and the source of the
`Fresh` it wants, and proves both of the receipt.

### An allocator's loans (`mem.alloc.ledger`)

Any allocator written in Proverb can keep its record with the types an arena
uses. All of it is erased:

```
// std::loans
pub struct Out { pub at: Nat -> Option<Span> }                // what is out, by serial number
pub struct Ledger<k: Asset<Loans>, out: Out> { ... }          // the allocator's side
pub struct Lent<k: Asset<Loans>, i: Nat, at: Loc, len: Nat, align: Nat> { ... }   // one loan
```

`Ledger::lend` enters a loan under a free number, and `Ledger::settle` takes one
back and shows that it is what the book says. `Receipt::of_loan` makes the
receipt a borrower gets out of a `Lent`, and `Receipt::into_loan` is the way
back. The Lean model of the ledger is `lean/Proverb/Machine/Arena.lean`.

### Two borrowed Shares (`perm.rules.validate-two.borrowed`)

`Fungible` asks an arena to prove that two borrowed arenas of one key are equal.
The two borrows may be of one arena. The old trusted rule needs a proof that
the two stakes differ, and an arena has no such proof, nor one that they are
equal. The trusted rule becomes what holds in both cases, and the old one is
now an ordinary function that uses it:

```
// foundation::perm, in `impl Share<C, asset, x>`
#[attr(Erase)]
pub trusted "Two borrowed shares are one share, or two whose join is valid"
fn one_or_two<y: C>(first: &Share<C, asset, x>, second: &Share<C, asset, y>)
    -> @(x === y || C::valid(C::join(x, y)));
```

An arena keeps its state in the stake of its Share, and no two such stakes have
a valid join. So the stakes are equal, and with them the states.

The rule rests on the same two facts as before: a Share has one stake, and
different Shares are parts of one whole whose stake is valid. The number of
trusted rules stays the same.

### Members that name their type's indices (`core.check.trait`)

`Arena<k, B>::id()` is `Issuer::Ledger(k.loans)`, so it names `k`, an index of
the implementation. That was refused, because a logical member is checked once
as a term over types alone. A member may now name an index that the
implementation's type, or a type argument of the trait, fixes:

```
impl<k: Asset<Loans>> Allocator for Pool<k> {
    logic fn id() -> Issuer { Issuer::Ledger(k) }     // accepted: `Pool<k>` fixes `k`
}
impl<n: Nat> Holds<n> for Page {                      // `trait Holds<n: Nat>`
    logic fn size() -> Nat { n }                      // rejected: only the trait fixes `n`
}
```

Selecting the implementation at a type puts that type's indices into the
member. Where an implementation is selected, the trait's own indices are not
known, so they stay arguments of the member.

## Rules

| Rule | Examples |
|---|---|
| `mem.alloc.arena` | `litmus/allocator/arena-from-allocator.accept.prvb`, `litmus/allocator/arena-in-arena.accept.prvb`, `litmus/allocator/arena-fixed-size.accept.prvb`, `litmus/allocator/arena-reset.accept.prvb`, `litmus/allocator/mem-block-arena.accept.prvb`, `litmus/allocator/arena-finish-in-use.reject.prvb`, `litmus/allocator/arena-reset-in-use.reject.prvb`, `litmus/allocator/arena-finish-keeps-page.reject.prvb` |
| `heap.bytes` | `litmus/allocator/bytes-into-grant.accept.prvb`, `litmus/allocator/arena-slice-to-malloc.reject.prvb`, `litmus/allocator/zero-release.reject.prvb` |
| `perm.fungible.held` | `litmus/perm-fungible/held-values-law.accept.prvb`, `litmus/perm-fungible/held-values-differ.reject.prvb` |
| `perm.rules.validate-two.borrowed` | `litmus/allocator/borrowed-shares-one-or-two.accept.prvb`, `litmus/allocator/borrowed-shares-may-be-one.reject.prvb` |
| `core.check.trait` | `litmus/allocator/id-names-type-index.accept.prvb`, `litmus/allocator/id-names-type-index.reject.prvb` |

`id-names-type-index.reject` shows that two pools with different indices do not
have one identity. A member that names an index of the trait has no
example, because the compiler does not support a trait with an index of its own
yet (`P0300`). The core refuses one, in Lean and in Rust.

## Reworded rules

| Rule |
|---|
| `perm.rules` |

It names One-or-two where it named Validate-two.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Arena<k, a, n>` becomes `Arena<k, B>`. `Allocator::id` gives an `Issuer`. In the text of RFC 0090, `mem.alloc.id` and `mem.alloc.trait` read `Issuer` where they said `AllocId`, and `mem.alloc.block` and `mem.alloc.ledger` read `Lent` and `Ledger`. |
| Contracts, logic and proofs | `Bytes::origin` and `Receipt::direct` go. `Receipt::issuer`, `Receipt::align` and `Bytes::block_align` take their place. |
| Ownership and permissions | An arena owns its page allocator and gives it back. `Share::validate_two` keeps its signature. |
| Erasure and runtime behavior | Ledger, key and receipts are erased. An allocation compares and adds. A return subtracts one from a count. |
| Modules, compilation and caching | The arena's state and its proofs do not depend on `B`, so they are checked once. `Arena` names its allocator like every std type (RFC 0139). |
| C interoperability | A C allocator is `Issuer::Direct` of the `AllocId` that its `Fresh` names. |
| Diagnostics | None. |
| Trust model and Lean model | `Share::one_or_two` replaces `Share::validate_two` as a trusted function. `lean/Proverb/Ledger.lean` proves it (`one_or_two`). |

## Alternatives

- **Keep the arena of RFC 0090.** It cannot grow from `mmap`ed pages or from
  another arena, and none has a fixed size.
- **An arena that never allocates and is handed each page.** When a `Vec`
  inside a library call fills the last page, nobody there can hand over
  another, so the call fails.
- **An arena that takes `B` through `needs`.** See "The arena owns `B`".
- **One `finish` for both kinds.** It would give an `Option` of the page, and
  every caller would have to handle the case that cannot happen.
- **Let `reset` give every page back.** Each request would then ask `B` for its
  pages again, which is what an arena is there to avoid.
- **A second trusted rule beside Validate-two.** The old rule follows from the
  new one, so it would be trusted for nothing.
- **Give the arena's key to `Allocator` as an argument of `id`.** Every
  allocator, and every container, would carry an index that only arenas use.

## Prior art

- Zig's `ArenaAllocator` grows from any allocator it is given and can keep its
  memory on a reset. Its `FixedBufferAllocator` never grows.
- C++'s `std::pmr::monotonic_buffer_resource` can start in a buffer of the
  caller's and then asks an upstream resource, which may be one that always
  fails.
- Odin's `Arena` has three kinds: growing, one fixed reservation, or a buffer of
  the caller's.
- Rust's `bumpalo` grows from the global heap, and its `reset` keeps the newest
  chunk.

None of them checks that nothing is still in use when the arena is reset or
ends, except Rust, whose borrow of the arena lasts as long as what it lent.

## Verification

With the compiler and std of PR 723 (12-26):

- The four new accepting `arena-` examples run and return the numbers they
  state, up to the exit code's 8 bits.
- Every new rejecting example is refused with the error and at the line it
  marks. `arena-slice-to-malloc` is accepted when the slice goes to the arena.
- The arena's own tests in `compiler/crates/testkit/tests/source-runs/`
  (`arena-pages`, `arena-vec`, `arena-loans`, `arena-on-stack`,
  `arena-on-static`, `arena-in-using`) are part of main's suite.

Not covered: no model relates the arena's code to the Lean ledger, and the
arena's speed has not been compared with another one.

## Unresolved questions

[arenas-over-any-allocator](../../issues/arenas-over-any-allocator.md) lists the
choices that the owner has not made yet. The recommendation is to accept them as
built. They block nothing.

A page of the caller's stays idle after a reset if the arena has grown past it.
Lending from it again would need a list of free pages. A program that shows the
need can bring that.
