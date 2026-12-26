# Allocators feed the Heap; containers take an allocator

- **Kind:** decision
- **Status:** open
- **Blocks:** `Box` and `Vec` over an allocator; RFC 0082 build step 1e (environment and allocator binding)
- **Rules:** `env.fresh`, `corp.adopt`, `env.birth`, `heap.bytes`, `mem.alloc.trait`, `mem.containers`, `fn.contract.ambient`, `heap.grants`

## Question

Accept [RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md): a
trusted declaration gives a `Fresh` block, a Corp adopts it, and `Box` and
`Vec` take an allocator whose memory the Heap keeps.

## Decisions

| | Question | Recommendation |
|---|---|---|
| D1 | Memory reaches a Corp only through `adopt`, or RFC 0082's trusted Share-giving declarations stay as a second way | Only through `adopt`: one path, and `env.birth` no longer states facts about a Corp's books |
| D2 | `Allocator` methods keep `&mut self`, or move to `&self` | Keep `&mut self`: the first version has no interior mutability; `&self` needs the RFC that adds it |
| D3 | Containers store their allocator, or take it through `needs` at each call | **Decided 2026-12-19:** one `Box`/`Vec` storing no allocator; allocating calls and `Drop` take `needs(&mut A)`; allocators are `Fungible` (arenas branded by their ledger asset); `Global` is ambient |
| D5 | RFC 0082's Q4, the range permission `Vec` needs: `Grants<T, a, n, f>` with `Seq` state, a ghost sequence of single `Grant`s, or `Bytes` ranges only | `Grants`: one Share per range, so `Vec`'s proofs are per range; `Bytes::split_at` serves arenas with the same rules |
| D6 | What `Fungible` promises | **Decided 2026-12-23:** two values held at once are equal, `fn same(a: &Self, b: &Self)` |
| D7 | Who may call `adopt` and `release` | **Decided 2026-12-23:** any module; each is declared once in foundation, for every Corp |
| D8 | How a function lends its stack to an allocator | **Decided 2026-12-23:** by a `using` block over `StackBlock` |
| D9 | Where an arena gets its later pages | From `Global` only, because `Allocator::alloc` has one contract and an arena cannot add a need to it |
| D10 | How a caller proves an arena is empty before `finish` | A run-time test, `is_unused`: code generic over `A: Allocator` cannot promise anything about the arena it was given |
| D4 | Ambient entries through a derived marker `Ambient`, or a `#[lang]` exception for `Global` only | `Ambient` marker: a general rule, checked at the derive, no special case |

## Log

### 2026-12-19, project thread "Build the sequential machine model up to Heap"
Nikhil chose (card, 18:51Z) that `Box` and `Vec` be generic over the
allocator, and that generality over the Corp wait
([containers-generic-over-corp](containers-generic-over-corp.md)).
RFC number 0090 from the coordinator.

### 2026-12-19, PR #331
An adversarial review found 16 problems, 6 High: editable `Fresh` size,
`release` trusting the caller's size, `from_grant` shrinking a block,
no origin on `Fresh`, `Block` from C without sealing, and `&self` with no
interior mutability. The draft now keeps size, alignment and origin
private in `Fresh`, `Born` and `Bytes`, makes `into_grant` exact with a
`Spent` remainder, drops `Block` from C bindings, and recommends `&mut
self`.

### 2026-12-19 21:32Z
Nikhil chose that the allocator be passed through `needs` (card), after
doubting a stored allocator: one `Vec`, allocating calls and `Drop` take
`needs(&mut A)`. The RFC is rewritten around it; D4 (how `Global` is
found without being written) is new.

### 2026-12-21

[PR 324](https://github.com/nikhilgarg28/proverb/pull/324) exercises a
vector of boxes carrying another Corp's permissions. The growth proof
uses typed take and store with an arbitrary frame. The earlier draft's
copy would require copyable records and could not implement this transfer.
Use a move with cleared source slots, and bound each unchanged suffix by
its own capacity. The proof models one block per cell. A contiguous
implementation must additionally justify disjoint ranges and zero-sized
cell identities. The allocating path must keep the old range on failure.

### 2026-12-21, review of the release boundary

The second adversarial review found that a prefix of a block could be
passed to release without the rest. A zero-byte split could duplicate
cell identities. A slice also cannot use its backing origin to identify
the arena responsible for that loan.

The current draft separates the return receipt from the interval and
restricts byte splits to strictly interior offsets. The alternative is to
forbid lending pieces of a backing allocation. That would exclude the
arena use case. Review whether the receipt should be a public sealed
type or a private part of a whole allocation with a separate type for a
slice. Neither changes D168 or the requirement to pass the allocator
through needs. Both require issuer and exact extent checks.

[The Lean model](https://github.com/nikhilgarg28/proverb/pull/359)
checks a direct receipt with an external ledger. Releasing requires
absence of records. The existing Heap proves this from the whole born
stake. A general Corp must justify that step or keep its block. An
alternative would explicitly discharge residual holdings at release.
The draft keeps the stronger precondition local to release, preserving
the existing Corp trait.

Automatic destruction still needs a way to combine the element's own
obligations with the allocator entry. Do not provide a blanket way to
discard arbitrary linear contents. Use explicit extraction and empty
deinitialization until the drop rule can express that obligation.

### 2026-12-21, reissue and close

The Lean arena ledger in #359 (d804b4036, 6013917b2) checks positive
in-bounds intervals, excludes overlap, preserves other active tickets,
and blocks backing release while any loan is out. A logical serial
distinguishes consecutive loans of the same slice. Removing the increment
breaks the proof. This choice is local to the model. A source implementation
could rely on linear consumption if it proves stale reuse impossible.
The closing theorem also requires a whole stake, the direct ledger entry
and clean return. A ledger alone cannot justify freeing storage.

The earlier edit left stale text in chapter 90 and the RFC revision
table. Both now separate issuer from origin, require interior byte splits
and restrict Ambient to fieldless constructs. #359 also checks contiguous
typed moves and neighbor preservation for indexed writes. The actual
source bindings and their checked proofs are still outstanding.

### 2026-12-23, PR #331
Nikhil asked for an allocator whose first page is a stack page and whose
later pages come from the heap on demand, with stack and static memory
worked out, and for it to be built as a stress test. The RFC now covers
stack blocks, static blocks and the arena (`mem.stack-block`,
`static.mut.block`, `mem.alloc.arena`).

### 2026-12-25, conversation with the owner
Asked why a static's bytes need a type of their own when `static mut` and
`MemBlock` exist, and approved the answer that they do not. `StaticBlock` and
its rule `static.mut.block` leave the RFC and the build. A static page is
`static mut POOL: MemBlock<N, ALIGN>`, and RFC 0128 will state `static mut`
for every type: `acquire` gives the permission as a value, `release` takes it
by name, and a logical parameter with a proof says which static it belongs to.
