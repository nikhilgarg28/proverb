# Shared statics (M7), how to build `static.shared`, 2026-12-30

`static NEXT: Atomic<u64> = 0;` where `Atomic<u64>: Global`.

- Core: reuse what `static mut` has. The static's place has the type `StaticPlace<S>`, a lang-item struct
  `{ key: Nat, storage: Slot<S> }`, with S = `Global::Storage`. Its value is "a key of which nothing is known, and a
  union with unwritten content" (`staticMutValue` handles any such struct). So writes behind `&` contradict no fact.
- One new memory operation, `static_place<S>(&StaticPlace<S>) -> Ptr<S>`, next to `static_storage`. Its std signature
  is trusted and gives `p.loc() === place(self.key)`: every use gives the same address.
- Erasure: the storage is a plain `S`; its first bytes are the written `Start` and zero bytes for `state`.
  No mark, unlike `static mut`.
- Elaboration: the name `NEXT` becomes `<Atomic<u64> as Global>::at(static_place(&PLACE))` in a local that is only lent,
  and asks for `&Globals`.
- `Atomic::at` in std is a trusted step: the claims of a handle whose block never goes back. Sound since the handle
  can only be lent with `&` (no `into_inner`, no drop at exit).
- Order: Lean `StaticMutLitmus` + `Kernel` + `Erase`, then core, erase, types (P0330 today: the initializer has the
  type `Start`), elab, std. Then structs/tuples/arrays of `Global`s, `Mutex`, `Lazy`, `Once`.

## Simpler (same day): no change in Core
- The place is today's `StaticMut<Stored<Start, State>>`, and a second trusted fn on `static_storage` without a `Turn`
  gives its address. Core's `intrinsicOk` already allows that. The unused mark costs one byte plus padding; can go later.
- `at` gives a linear handle that nobody ends, so std wraps it: a `Discard` struct that holds the handle and lends it.
  Then `&NEXT` is a loan of a temporary.

## Who ends the handle
A `Discard` wrapper in std can't hold a linear handle (P0311, rightly, also through a union). So elaboration makes the
handle in a temporary and, where the temporary ends, calls a trusted `std` fn that takes it and does nothing.
The type checker only gives the name its type, checks the initializer at `Start`, and asks for `&Globals`.

## Decided for the build: a memory operation `forget`
A static whose Core type is the handle itself would need a value in the logic that no term gives. So the handle is an
ordinary local (its value is a variable, with what `at` gives), and it ends by `forget<T: ?Discard>(x: T)`: a new
`MemOp` that takes a value and does nothing. Only one private trusted std fn has it, and only elaboration calls that fn.

## The trusted step in std
P0290 refuses a bodyless trusted fn outside `foundation::corp` that gives a `Holding`. The handle of a static needs one
(`shared_cell<T>(a)`). Checked and turned down: a Copy token `Lasts<K, a>` that `at` would take (two handles would then own
the same cell, which proves false in code that uses the corp API), and a claim made from `Fresh` (`begin` would write the
number again at each use). Chosen: `births.rs` lets one std fn by language item `static.fixed` give it, as it already does for
`start`, std's one grant of the roots. RFC 0134 `static.shared` states the trust.
