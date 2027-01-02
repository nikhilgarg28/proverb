# The memory of a Mutex (M6), design of 2026-12-30

One block: [word: u32][value: T], and at the word's address a zero-size cell with a
`Link<w, v, T>` that ties the word `w` to the value's place `v`.

A Corp of its own, `Latched`, with the *Heap's* stake (`HeapStake`). Its books are the Heap's
books and: wherever a Link lies beside a word, an atomic u32 lies there (`linked(v.recs)`).
So all laws come from the Heap's: births, owns, allows by calling `<Heap as Corp>::..`;
stores/takes by lifting `stores<Heap, T>` (a store goes to an empty cell, so it never
overwrites the word of a Link; a value never lies at offset 0).

`brings(l, w, d)`: w != 0 and d is empty (locked), or w == 0 and d is
`half Link at l` + `full cell of T at v, with some value` (free).
- The mutex's own claim: full right to the word, the other half of the Link.
- lock: swap(1). Gets d whatever was there (late), leaves nothing. If it saw 0, d is the key.
  The two halves of the Link agree, so the key is for this T and this place.
- unlock: swap/store(0) pays the key. Finding a key there is impossible (two full rights).
- anchored: the key lies at l; the word there is a linear record, so somebody owns it, and no
  key does.
- into_inner: swap(1); if it was locked (can't happen, not provable without ghost counts), wait.
- Exact, like the Heap: the owner's claim names T and Link by `Over`.

Std has a precedent of a Corp with the Heap's books: types/tests/ui/owner-circles.
blockwise.prvb (checks): `Counted`'s proofs from one block to all memory, generic in the rules of
one block (`OneBlock`). Not needed for Mutex this way; useful if a channel needs own counts.
A generic `ByBlock<R: Rules>` Corp isn't possible yet: Stake = Parts<R::Part> needs
`R::Part: OneBlock`, P0225/P0300 "bound on something other than a type parameter".

Lifting: `stores<Heap, T>` speaks of memories with the Heap's tag. For any View `v` take the
memory with v's blocks and records and the Heap's tag everywhere; its view is `v`. So the Heap's
law gives books(v, x+rest) ==> books(written(v, a, r), y+rest), and `foundation::corp::atomic::seen`
goes from `written`/`removed` back to `stores<Latched, T>`.

## Revised (same day): a ghost tie in place of the Link cell
A Link in memory can't say "the key's record is of a T" (a Corp isn't generic in T without
`T: Typed` in every signature, and nothing compares the types of two records). So:
Stake `LockStake { heap: HeapStake, tie: Nat -> Tie }`, per block
`Tie = Nothing | Vacant | First(i) | Second(i) | Both(i) | Bad`,
`Info { word: Loc, place: Loc, size, align, is: Rec -> Prop }` (stakes are large types, so a
predicate on Rec fits; `is` = "a record of a T").
- born: the Heap's born and `Vacant`. Vacant -> First(i) + Second(i) once the word is an atomic u32.
- books(v, x): Heap::books(v, x.heap), and where the total tie names an i: i.word lies in that
  block, v.recs(i.word) == atomic u32.
- mutex: full cell of the word + First(i). key: Second(i) + full cell at i.place holding r, i.is(r).
- brings(l, 0, d): exists i r. d is that key and i.word == l. brings(l, w != 0, d): d empty.
- anchored: Second(i) in the books => word there, linear => owned (Heap::owns_stored), not by a key.
- stores/takes lift from the Heap's; the word survives a store, as `store` hits no linear record.
latched.prvb (first version, checks in std) has the Corp with the Heap's books + an invariant.

Simpler still: `Spot { word: Loc, holds: HeapStake -> Prop }`. The key's heap part is any stake h with
`holds(h)` that owns nothing at offset 0; the Mutex sets holds = |h| exists x: Snap<T>. h == cell_of<T>(place, x).
So the Corp fits any single-word lock over any heap stake (Once, a slot of a channel). tie.prvb: `Once`, `Tie`.

## As built (2026-12-30, branch claude/mutex)
- `Lock<T>` in `std/sync/lock.prvb` (private): the word, the value and the Corp's claims. `Mutex<T>` in
  `mutex.prvb` (spec) and `mutex_impl.prvb` is a handle to it.
- Word: 0 free, 1 taken, 2 taken and others may sleep. Whoever fails with 1 goes on with 2. Unlock is
  `swap(0)`, and `wake_first` if the old value was 2.
- `std::task::wait_until_woken` (PR 1061) does the sleeping, so locking needs `&mut Suspend` and `&Deadlock`.
- `replace` and `add` are for trials and go when `lock()` exists, which needs `During` (PR 827).
- Release build with LLVM, 4-core cloud machine: 50 million uncontended lock/unlock 0.77 to 0.84 s (Rust 0.80,
  C 1.04); 4 threads, 2 million each: 0.26 to 0.31 s (Rust 0.24 to 0.27, C 0.23 to 0.32).
- Open: `get_mut(&mut self)` has no proof route yet.

## The lock block (2026-12-30, branch mutex-next, not built yet)
`enter` takes the lock and must hand its key (a claim whose address and value differ per lock) to `exit`. `Body` can't
carry it: it is `Fungible`, and its type names neither the lock nor the value.
- lock-block/trusted-pair.patch: a trusted pair hides the key behind `Locked<A>`. std refuses it (P0290: only
  `foundation::corp` may give a `Claim`; P0265 when it goes through a type parameter). Not pursued further.
- Proposed: `During`/`DuringMut` get `type Kept<s: ModelOf<Self>>`, any value, moved from `enter` to `exit` by the
  compiler, never visible in the block, not `Fungible`. A lock's is its key at `s`'s address. Needs an RFC.
