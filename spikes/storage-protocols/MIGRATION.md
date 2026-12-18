# Moving to a layered compiler: the cheapest path

Goal: three layers, each depending only on the one below it.

| Layer | Knows | Does not know |
|---|---|---|
| 0. Core (compiler) | values, locals and statics (the stack), places and borrows of places, calls, linear logical values, the logic kernel, `Ptr` as an opaque word, a closed list of intrinsics | heap memory, Charters, Corps, Shares, lifetimes |
| 1. `foundation` crate | the machine model (bytes, blocks, tags), memory intrinsics and their lowering, the environment's effect vocabulary, layout (`size`/`align`/`encode`/`decode`), `trait Corp`, `Share`, the Exchange and Triple rules | Heap, Box, Vec, references, locks |
| 2. std | Heap, Box, Vec, Partial/Slot, `Ref`/`RefMut` and lifetimes, locks, Arc, OS bindings | the compiler's internals |

## Where we are (main, 9c9c8af)

The new pipeline's Core (`core/src/chapter13`, `lean/Proverb/CoreSpec`) is
already close to layer 0:

- It has no form that reads or writes through a `Ptr` (`Pointers.lean`
  says so). Its intrinsics are arithmetic, comparisons, bits, integer
  bytes and `Drop` (`chapter13.rs` `enum Intrinsic`).
- It has no mention of deeds or lifetimes (`grep` finds none in
  `core/src/chapter13`). Deeds are six trusted erased fns in
  `std/perm/perm.prvb` (`Deeds.lean` gives their signatures).
- Memory permissions were never built. `std/mem/mem.prvb` holds only
  `replace`/`swap`, and RFC 0061 (memory deeds) is still a draft.

The memory and lifetime knowledge that does exist is in three places:

1. The old path (`elab/src/lower.rs`, `core/src/deed_steps*`,
   `elab/src/logic/charter*`, `lifetime_bindings` in `elab/src/lib.rs`).
   M1 deletes it.
2. The `Deed`/`Charter` vocabulary in std and in Lean. RFC 0080 (accepted)
   turns it into sealed std structs.
3. Nine trusted fns in `std/lifetime/lifetime.prvb` (`read`,
   `begin_shared`, `end_shared`, `lend`, `freeze`, ...) that no backend
   can run yet: the open runtime gap from the Scope/using build.

So there's very little to migrate. Layer 1 is mostly new code, and the
cheapest plan builds it directly rather than first building RFC 0061 and
then replacing it.

## Steps

Each step lands green and leaves the tree consistent. The sizes are rough.

| # | Step | Throws away | Size |
|---|---|---|---|
| 0 | Finish M1 and delete the old path, as planned. This removes item 1 above. | nothing new | (in flight) |
| 1 | Build RFC 0080 (perms as structs) with the new names: `Deed<C>` becomes `Share<C, x>`, `Charter` stays, and an asset holder becomes `trait Corp`. Its six trusted rules are already the Exchange rule. | nothing (renaming once, not twice) | M |
| 2 | **Machine RFC** (new number). It supersedes RFC 0061 and the Slot-storage trusted fns from the Partial design (`Slot`/`Partial` keep their shape). It covers the machine model, intrinsics, environment effects, the one Triple rule and the layer boundary. The Lean spike's `Machine`/`Corp`/`Layout` move into `lean/Proverb/Machine/`, and `CoreSpec/Exec` gets a byte memory for the new intrinsics, so the oracle runs them. This step also adds the theorem linking Triples to weak-memory Stake flows. | RFC 0061 draft (never built) | M |
| 3 | **Layer 1 crate** `foundation`: logic types (`Mem`, `Block`, `AByte`, `Op`, `Step`, `Faults`), a sealed `Scalar` trait, the intrinsics `load`/`store`/`copy`/`fill`/`forget` plus the strict-provenance pointer ops, `trait Corp`, `Share`, and `triple` as the seventh trusted rule beside the six Exchange rules. Core gains only new `Intrinsic` variants and signature checks (`intrinsic_ok`). Erasure is unchanged, because Shares are Phantom. Each backend (C, Cranelift, LLVM) lowers about ten intrinsics. | nothing | M |
| 4 | **Stack Corp and `addr_of`**: one Core form takes a place's address, and a pinned local's block gets a Share. `Ref`/`RefMut` then become checked std code over `load`/`copy`, and the nine trusted lifetime fns go away, which also closes the runtime gap. | 9 trusted fns | M |
| 5 | **Environment and Heap**: extern decls with effect contracts (birth/retire/writes-data), std `Heap` over `malloc`/`free`, then `Box` and `Vec`. | nothing (not built yet) | M |
| 6 | **Layout and transmute**: compiler-generated `size`/`align`/`offset`/`encode`/`decode` (repr(C) exact, default layout opaque), the marker traits `FromBytes`/`IntoBytes`, and checked `transmute`. | nothing | L |
| 7 | **Threads and atomics**: stage 1 is SC and stage 2 is the weak-memory proofs already in the spike. | nothing | L |

Steps 3 to 5 deliver the whole goal: Core knows no memory, and Heap and
lifetimes are ordinary library code with one trusted layer under them.
Step 6 is the most new compiler work, because it generates logic per type.
It can follow once std has Box and Vec.

## How the boundary is enforced

- **Crate graph.** `foundation` depends on nothing but Core, and std
  depends on `foundation`. Core names `foundation`'s items only through lang
  items (RFC 0018), for example the allocator hook.
- **Trust.** `trusted` is allowed only in `foundation` and in the
  environment bindings (`std::sys`). Anywhere else it's a compile error,
  so std's trusted count drops to its OS bindings. The rule is one check
  in resolve.
- **Sealing.** `Share`'s fields are private to `foundation` (RFC 0080 D4),
  so only `foundation`'s seven rules can create or reshape one.

## Decisions for Nikhil

- **L1. Decided (12-16):** layer 1 is a separate crate named `foundation`,
  the counterpart of Rust's `core`. It holds more than the machine over
  time, and the crate graph enforces the boundary.
- **L2. Decided (12-16):** RFC 0080's build also renames `Deed` to
  `Share` and asset holders to `Corp`, so nothing is renamed twice.
- **L3. Decided (12-16):** the machine RFC supersedes RFC 0061. There is
  no `PointsTo`: heap permissions are std Heap's Shares, with checked
  `init`/`take` (names settled in L5).
- **L4. Decided (12-16):** the theorem linking Corp Triples to
  weak-memory Stake flows is part of step 2's Lean work, before the build.
  It is not mechanical in general: a Triple's guarantee for an atomic load
  depends on the value it reads, and under weak memory that value need not
  be the SC one. The plan is to prove it first for Corps whose atomic
  Triples hold for every value the load can return and whose Stakes move
  only along synchronizes-with edges (locks, message passing, Arc), then
  extend it with per-thread views (iRC11-style) for lock-free Corps.

## First slice: sequential memory, up to Heap (decided 12-18)

Scope (Nikhil, 12-18): land after M1 and RFC 0080 a sequential-only slice
that reaches std's Heap Corp. That covers the resource algebra, `trait
Corp`, the memory intrinsics and their lowering, the allocator binding, and
Heap. `Box` is at most an optional experiment; `Vec` and everything above
Heap are out. No threads or atomics.

- **L5. Names.** `union Slot<T> { Uninit, Init(T) }` (renames today's
  `Empty`/`Full`). Heap has ONE cell Share, `Grant<T, a: Addr, f: Frac>`
  (variable `g`), with the logical state `slot: Snap<Slot<T>>`.
  "Uninitialized" is `matches!(g.slot, Slot::Uninit)`. `PointsTo`/`Uninit`
  permissions go away. The machine's memset op is `write_bytes` (not
  `fill`, which is the Partial trait `Fill`).
- **L6. Fractions stay in Heap.** A Grant splits into fractions for
  unscoped sharing (Arc, threads, frozen data, reclamation pieces).
  Lifetime-scoped borrows are `Ref<k, T>`/`RefMut<k, T>` built on top:
  `as_ref` lends a fraction for `k` and gets it back when `k` ends. Plain
  `&`/`&mut` stay place loans.
- **L7. Allocator.** libc `malloc`/`free`/`realloc` through `std::sys`
  extern declarations with birth/retire contracts, with a way to plug in a
  different system allocator.
- **L8. Values in memory.** Load and store a whole `T`, with layout opaque:
  `size_of`/`align_of` plus compiler-generated `encode`/`decode` with a
  round-trip law. Exact `repr(C)` layout and transmute come later.
- **L9. Pointer access.** A `Ptr` alone is never dereferenced, and there
  is no `*p` form for `Ptr`. The only way is a built-in accessor in
  `foundation`, with no body and sound by one Lean theorem:

  ```rust
  trait Place<T, a: Addr> {            // a Corp's cell Share
      logic fn ready(&self) -> Prop;
      logic fn value(&self) -> T;
  }
  trait PlaceMut<T, a: Addr>: Place<T, a> {
      logic fn set(self, v: T) -> Self;
  }
  impl<T> Ptr<T> {
      fn via<a: Addr, P: Place<T, a>>(self, c: &P) -> (e: &T)
          needs(@(self.addr === a), @(c.ready()))
          gives(@(snap!(e) === c.value()))
      fn via_mut<a: Addr, P: PlaceMut<T, a>>(self, c: &mut P) -> (e: &mut T)
          needs(@(self.addr === a), @(c.ready()))
          gives(@(snap!(e) === c.value()),
                @(final!(c) === c.set(snap!(final!(e)))))
  }
  ```

  Both are accessors (`fn.accessor`): the yielded place borrows `c`. The
  proofs are `needs` holes, filled by search or passed with `#`. A Corp
  implements `Place` for a Share only with proofs of its load and store
  Triples. Heap implements `Place<T, a>` for `Grant<T, a, f>` when the slot
  is `Init` (any fraction), `PlaceMut<T, a>` at fraction 1, and
  `PlaceMut<Slot<T>, a>` at fraction 1 for writing uninitialized memory.
  Other implementers: the Stack Corp (lent locals), a statics Corp, Corps
  for extern-born blocks (read-only ones implement only `Place`), and user
  Corps.

  ```rust
  p.via(&g).norm();
  p.via_mut(&mut g).x = 5;
  impl<T> Deref for Box<T> {
      type Target = T;
      fn deref(&self) -> &T { self.ptr.via(&self.title) }
  }
  ```

Rough size (agent-hours): machine RFC 8-12, Lean 10-15, Core intrinsics
and backends 15-25, `foundation` 10-15, minimal layout 8-12, allocator
bindings 4-6, Heap 15-25, `Ref`/`RefMut` 8-12; about 80-120 in all, with
a critical path of about 45-60 with three agents. Heap's checked Triples
are the main risk (spike gaps F1-F10).
