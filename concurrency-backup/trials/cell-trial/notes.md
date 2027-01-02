# Notes for the one-`Cell<T>` form of RFC 0217 (2026-12-31, nothing here is decided)

- A cell needs a name that proofs see; the right to its bytes is tied to the name (CellRights.lean). A lock with
  the right lying at its word works by name (CellLock.lean).
- Idea to try first when building: let the name be a `Loc`, the cell counting as a block of its own in the logic.
  Then the stakes of the Heap, the ties of `Latched` and the steps of `foundation::corp::atomic` fit as they are,
  since they are all stated at a `Loc`. What falls away from today's `Mutex` proof is the block: its size, its
  alignment, the spare bytes, `adopt`/`release`.
- Trap: such a place must not become a plain `Ptr<T>`. A `Ptr` can be kept while the struct moves, and the right by
  name stays valid, so a stale pointer could be used. Steps have to take `&Cell<T>`, or a place with a lifetime.
- For the same reason what `lock()` gives keeps the struct borrowed.
- Compiler: `&` as an address for types that hold a cell; no `readonly`; no `Copy`, derived `==`, byte view;
  counts as changeable in the circle check; `Send` only if `T` is.
- Open: `LocalCell<t, T>` and signal handlers; how a struct writes "the lock of that field" in its type.
- Kinds of right to a cell: `Right` (plain, tells the content), `AtomicRight` (atomic steps, tells nothing),
  `LocalRight<id, t>` (`get`/`set`/`replace` with `&Current<t>`, tells nothing). A type that keeps a right inside
  and is used through `&` can't keep the plain one: `&Right` only reads, and promises that the content stays.
  `Mutex` and `RefCell` leave the plain right at their word or counter. That word needs a rule in its type.
- `Atomic<T>`: `load` needs `Copy`, `store` a `T` that is `Discard`, `swap` neither.
- Working names: `PrimitiveCell<T>` for the compiler's type, `Cell<t, T>` for the one-thread type.
