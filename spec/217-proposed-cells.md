# 217. Proposed: cells (RFC 0217)

> **Status: accepted, not built.** [RFC 0217](../design/rfcs/0217-cells.md)
> was accepted on 2026-12-31. The RFC lists the rules of other chapters that
> this one changes. Those still describe what the compiler does today, and
> where they differ, this chapter is what gets built.

r[cell.primitive]
`std::cell::PrimitiveCell<T>` is a type known to the compiler. It has one part, a `T`, and the size and
the alignment of one. `new(v)` gives a cell that holds `v`, and the right to it. `into_inner(self)`
gives the value back and needs no right. The type is linear where `T` is, is dropped by dropping the
`T`, and has `Send` where `T` has. It is never `Copy`.

r[cell.id]
Each cell has an *id*, a logical value of the sealed type `CellId`. The snapshot and the model of a
cell are its id, and nothing in the logic tells its content. An id stays with the cell when it is
moved. A new cell has an id that no cell had before. So the ids of two cells differ if one has each of
them by value or with `&mut` at the same time. Two loans with `&` may be of one cell, and nothing follows
from there being two. Nothing else is known of an id. It has no bytes.

A cell, a `Right`, an `AtomicRight` and a `LocalRight` in memory are never *copyable* (`mach.model`), so
no load and no bulk copy makes a second one for the same id. A `FrozenRight` is. A cell may be
overwritten or lost where its content may be, and the other three always.

r[cell.right]
`Right<i, T>` is a sealed `Phantom` permission for the cell with the id `i`. It isn't `Copy`, may be
dropped, and has `Send` where `T` has. `value` is the snapshot of the cell's content, and there is never
more than one right to an id. For a cell `c` with `c.id() === i`, `c.get(&r)` is the content as a place
lent with `&`, and `c.get_mut(&mut r)` one lent with `&mut`. Either keeps both `c` and `r` borrowed.
When the second borrow ends, `value` is the snapshot of what is then in the cell.

r[cell.right.shared]
A right may be given to a *protocol* `P`, a type that implements `std::cell::Protocol<T>`. It says which
values the cell may have, and what lies with each: `brings(v, d)` holds when the deposit `d`, a value of
the type `P::Deposit`, may lie with the value `v`. A deposit has no bytes: `Deposit` is declared with the
bound `Phantom`. A union can be one, and says that a permission lies there with some values and not with
others. The right is used up, together with a deposit for the
value that is in the cell, and gives one of two claims, neither of which is `Copy`:

- `AtomicRight<i, P>` allows atomic steps on the cell, also when it is only lent with `&`. It has
  `Send` where both `T` and `P::Deposit` have. It exists only for a `T: Atom` whose alignment is its size.
- `LocalRight<i, P>` allows the same steps made of plain accesses, which run no other code between the
  read and the write. One more step swaps the contents of two cells, both under the protocol `Free`,
  and changes nothing if they are one cell. A `LocalRight` has a `OneThread`, so it lacks `Send`.

Neither claim tells the content. While one of them exists there is no `Right` to the same cell, since the
only one is used up. A deposit may hold rights to other cells. Turning a claim back into the right takes the
claim by value, so it uses it up. The cell may be lent in any mode, since nobody else has a claim to it. This
gives the right and the deposit of the value that is there. Under `Free`, whoever has both the cell and the
claim with `&mut` may have the content as a place lent with `&mut`. That gives no right, and the claim stays.

`P::Deposit` holds nothing linear and no Share, and neither it nor a part of it implements `Drop`. So it
owns nothing (`corp.owns`), and both claims may be dropped. Then what lies at the cell is lost with
them. An id is never retired: a use of the cell also needs a loan of the cell itself, and that is what
keeps its bytes in place.

`Free` is the protocol that allows every value and has the deposit `()`.

r[cell.right.step]
A step with an `AtomicRight` or a `LocalRight` moves deposits as values. Those with an `AtomicRight` need the
orders of `mach.atomic.step`.

- A step that reads and writes in one takes out the deposit `d` of the value `v` that it reads, and puts in
  a deposit `d2` with `brings(w, d2)` for the value `w` that it writes. The caller shows how `d` and what it
  sends make `d2` and what it takes, for every `v` and `d` with `brings(v, d)`.
- A `store` puts in its own deposit and drops the one that lay there.
- A step that only loads, such as a `compare_exchange` that fails, leaves the deposit and gives `P::show(d)`
  for some `d` with `brings(v, d)`. `show` is an erased function of the protocol, which gets the deposit
  with `&` and nothing else. Its result has the type `P::Shown`, which is declared `Copy + Phantom`, so it has no bytes. What it
  gives counts as *taken* in the sense of `mach.atomic.step`: after a load that doesn't acquire, it can be
  used only after a fence that does.

What a step may be used for depends on `T`, whatever the protocol is:

- A `load` needs `T: Copy`, since it leaves the value there.
- A `store` needs a `T` for which being dropped does nothing, since it overwrites one that nobody sees:
  `T` is not linear, and neither it nor a part of it implements `Drop`.
- With an `AtomicRight`, if `T` is not an integer type or `bool`, a step that reads needs an order that
  acquires, and a step that writes one that releases.
- `compare_exchange` exists for the integer types, `bool` and `Ptr<U>`. It compares bytes. When they are
  equal, the caller learns for an integer type and `bool` that the value `v` was `expected`. For a
  `Ptr<U>` equal bytes don't say that much. There it gets `expected` itself back, and nothing is claimed
  of `v`.

r[cell.right.frozen]
A `Right<i, T>` may be used up to give a `FrozenRight<i, T>` with the same `value`. It is a sealed
`Phantom` permission, is `Copy`, and has `Send` where `T` has. For a cell `c` with `c.id() === i`,
`c.get_frozen(&f)` is the content as a place lent with `&`. It never becomes a `Right` or a claim again,
so `value` stays true for as long as the cell exists. The value can still be taken out with
`into_inner`.

r[cell.holds]
A type *holds a cell* if it is a `PrimitiveCell`, or if a field, a payload, a component or an element of
it holds one. What a pointer, a `Ref` or a claim leads to does not count. While a value is lent with
`&`, each of its bytes that lies in no cell stays the same. A byte in a cell may change, by an access
that a right to that cell allows. Where a cell's content holds a cell, the same is true again inside
it.

A `&` of a type that holds a cell is the place itself and never a copy of it. An access to a cell's
content happens as often as the program makes it, and nothing about the content is assumed from an
earlier one that no right connects with it.

Whether a type holds a cell is known for each instantiation. The hidden type of a trait value counts as
one that does.

r[cell.bytes]
Of a type that holds a cell,

- no value is the value of a constant, a const parameter or a plain static that is kept in read-only
  data;
- no part in a cell gives spare values (`layout.spare`);
- no value is viewed as bytes or made from bytes, by value, with `&` or with `&mut`, so the type has
  none of the classes that allow it.

For a trait value in a constant, the type that it was made from decides.

A C function that is given a cell, by `&` or by `&mut`, may use its content only as a right in its
declaration allows (`foreign.borrow`). A declaration that takes `&mut` of a type that holds a cell and
lists no right to it is an error, unless the cell is part of an `Atomic`.

r[std.cell.atomic]
`Atomic<T>` holds a `T` in place, aligned to its size also where `T` alone is not. Its claim is an
`AtomicRight` under `Free`, and its methods are the steps of `cell.right.step` with the limits given
there. It is an error to use it on a target without an atomic step of that size.

A type is *pointer-like* if it is a `Ptr<U>`, a `Ref<k, U>` or a `Static<U>`, or a struct with one field of a
pointer-like type whose other fields have no bytes. `T: Atom` holds of the integer types, of `bool`, of the
pointer-like types, and of an `Option` of a pointer-like type. It also holds of the wrapper with which std
aligns one of these to its size, and `cell.right.step` treats that as what it wraps.

r[std.cell.local]
`Cell<T>` holds a `T` in place and lacks `Send`. `get`, for a `Copy` type, `set`, `replace`, `take` and
`swap` need only `&self` and no permission. None of them gives a borrow of the content. `set` needs a
`T` that may be dropped without any permission, and drops the old value after the new one is in place.

r[std.cell.lock]
`Mutex<T>` holds a word, a `T` and a pointer to those that wait in `lock_when` in place, and `new(v)`
cannot fail. The rights to the `T` and to the pointer lie at the word exactly while the word says that the
lock is free. What `lock` gives keeps the `Mutex` borrowed with `&`. `into_inner(self)` needs no right. `get_mut(&mut self)` is trusted: whoever has the `Mutex`
with `&mut` knows that nobody holds the lock, since everyone who does keeps it borrowed. After the step
that frees the lock, unlocking uses only the word's address as a number, to wake a sleeping thread, and
touches no byte of the `Mutex`. The same holds of the entry of one that waits in `lock_when`: it is
written to only with the lock held, and is woken by its address.
