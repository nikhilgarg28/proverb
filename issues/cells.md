# May a value change behind `&` inside a cell?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0217, accepted 2026-12-31
- **Blocks:** `Atomic<T>` and `Mutex<T>` in their final form, LevelDB's skip list, C structs with atomics
- **Rules:** `cell.primitive`, `cell.id`, `cell.right`, `cell.right.shared`, `cell.right.step`, `cell.right.frozen`,
  `cell.holds`, `cell.bytes`, `std.cell.atomic`, `std.cell.local`, `std.cell.lock`

## Question

Is [RFC 0217](../design/rfcs/0217-cells.md) accepted? It adds one type known to the compiler, `PrimitiveCell<T>`, whose
bytes may change while the value around it is lent with `&`. Proofs see only the cell's id, and using the content takes a
right that names it. `Cell`, `Atomic` and `Mutex` are std types built on it and stored in place.

No choice inside it is open any more, only whether to accept it.

## Log

- 2026-12-31: an RFC was asked for that describes the types, the rights, the ids, what `&` means and all that
  changes with it, close to Rust where possible.
- 2026-12-31: first draft. Three Lean models and a skip list were tried before it. Not reviewed yet.
- 2026-12-31: an independent review found the idea sound and eight places to repair. The second draft gives a protocol a
  deposit type, refuses byte views in every mode, never counts a cell as copyable, and leaves `Arc` as it is.
- 2026-12-31: a second reading asked for three more repairs. Rights and claims are never copyable either, a load gives
  no deposit unless it is `Copy`, and a whole claim can be turned back into the right.
- 2026-12-31: `RefCell` is left out for now (`design/decisions/refcell-is-left-for-later.md`). Its design and trials are
  in [refcell.md](refcell.md). `LocalMutex` of RFC 0150 stays.
- 2026-12-31: a third reading found that a claim lent with `&mut` could be turned into a second right, and that the limits on
  loads and stores held only for std's `Atomic`. Both are repaired. New are `FrozenRight`, for values that are set once, an
  alignment rule, and *pointer-like* types for `Atom`. `RwLock` keeps its block for now.
- 2026-12-31: a fourth reading confirmed those repairs and `FrozenRight`. What a load brings back is now up to the
  protocol, not to the caller, and a `store` needs a type for which being dropped does nothing. A `Mutex` made of two
  cells ran in a trial.
- 2026-12-31: `Cell<T>` lacks `Send` and needs no permission (`design/decisions/cell-stays-on-its-thread.md`).
- 2026-12-31: a `Relaxed` load of a link is a compile error (`design/decisions/links-are-not-loaded-relaxed.md`).
- 2026-12-31: spare values were tried with the one that exists, null. Without the rule, an `Option` around a cell kept its
  tag in the cell's bytes. With it, it doesn't. The review has no objections left, and the RFC is proposed.
- 2026-12-31: RFC 0217 is accepted (`design/decisions/rfc-0217-accepted.md`). What is left is in
  [cells-build.md](cells-build.md).
