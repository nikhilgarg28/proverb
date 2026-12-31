# May a value change behind `&` inside a cell?

- **Kind:** decision
- **Status:** open
- **Blocks:** `Atomic<T>` and `Mutex<T>` in their final form, LevelDB's skip list, C structs with atomics
- **Rules:** `cell.primitive`, `cell.id`, `cell.right`, `cell.right.shared`, `cell.right.step`, `cell.right.frozen`,
  `cell.holds`, `cell.bytes`, `std.cell.atomic`, `std.cell.local`, `std.cell.lock`

## Question

Is [RFC 0217](../design/rfcs/0217-cells.md) accepted? It adds one type known to the compiler, `PrimitiveCell<T>`, whose
bytes may change while the value around it is lent with `&`. Proofs see only the cell's id, and using the content takes a
right that names it. `Cell`, `Atomic` and `Mutex` are std types built on it and stored in place.

Two choices inside it:

1. `Cell<T>` lacks `Send` and needs no permission, or `Cell<t, T>` names its thread and needs `&Current<t>`?
   **Recommendation:** the first. It is used exactly as in Rust.
2. Is a `Relaxed` load of an atomic link an error? **Recommendation:** yes. Following such a link is a data race.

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
