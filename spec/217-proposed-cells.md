# 217. Proposed: cells (RFC 0217)

> **Status: proposed.** [RFC 0217](../design/rfcs/0217-cells.md) is a draft.
> Nothing here binds, and nothing here is implemented.

r[cell.primitive]
`std::cell::PrimitiveCell<T>` is a type known to the compiler. It has one part, a `T`, and the size and
the alignment of one. `new(v)` gives a cell that holds `v`, and the right to it. `into_inner(self)`
gives the value back and needs no right. The type is linear where `T` is, is dropped by dropping the
`T`, and has `Send` where `T` has. It is never `Copy`.

r[cell.id]
Each cell has an *id*, a logical value of the sealed type `CellId`. The snapshot and the model of a
cell are its id, and nothing in the logic tells its content. An id stays with the cell when it is
moved. Two cells never have the same id, whether they exist at one time or not. Nothing else is
known of an id. It has no bytes.

r[cell.right]
`Right<i, T>` is a sealed `Phantom` permission for the cell with the id `i`. It isn't `Copy`, may be
dropped, and has `Send` where `T` has. `value` is the snapshot of the cell's content, and there is
never more than one right to an id. For a cell `c` with `c.id() === i`, `c.get(&r)` is the content
as a place lent with `&`, and `c.get_mut(&mut r)` one lent with `&mut`. Either keeps both `c` and `r` borrowed. When
the second borrow ends, `value` is the snapshot of what is then in the cell.

r[cell.right.shared]
A right may be turned into a claim that a Corp's rule governs (`mach.atomic.step`), with the id in the
place of a location:

- `AtomicRight<i, P>` allows atomic steps on the cell, also when it is only lent with `&`. It has
  `Send` where the type of the cell's content has.
- `LocalRight<i, P>` allows the same steps made of plain accesses, which run no other code between the
  read and the write. It has a `OneThread`, so it lacks `Send`.

Neither tells the content. While one of them exists, there is no `Right` to the cell, except one that
the rule `P` gives out. Whoever has the cell by value or with `&mut`, together with the whole claim,
may turn it back into the right.

r[cell.holds]
A type *holds a cell* if it is a `PrimitiveCell`, or if a field, a payload, a component or an element of
it holds one. What a pointer, a `Ref` or a claim leads to does not count. While a value is lent with
`&`, each of its bytes that lies in no cell stays the same. A byte in a cell may change, by an access
that a right to that cell allows. Where a cell's content holds a cell, the same is true again inside
it.

A `&` of a type that holds a cell is the place itself and never a copy of it. An access to a cell's
content happens as often as the program makes it, and nothing about the content is assumed from an
earlier one that no right connects with it.

r[cell.bytes]
Of a type that holds a cell,

- no value is the value of a constant, a const parameter or a plain static that is kept in read-only
  data;
- no part in a cell gives spare values (`layout.spare`);
- no value is viewed as bytes, or bytes as a value of it, while it is lent with `&`.

r[std.cell.atomic]
`Atomic<T>` holds a `T` in place, aligned to its size. `T: Atom` holds of the integer types and `bool`, of
`Ptr<U>`, `Ref<k, U>` and `Static<U>`, of an `Option` of one of these three, and of a struct with
one field of such a type whose other fields have no bytes. It is an error to use it on a target without an atomic step of
that size. `load` needs `T: Copy`, and `store` a `T` that is `Discard`. If `T` is not an integer type
or `bool`, what is loaded needs an order that acquires, and what is stored one that releases.
`compare_exchange` exists for the integer types, `bool` and `Ptr<U>`.

r[std.cell.local]
`Cell<T>` holds a `T` in place and lacks `Send`. `get`, for a `Copy` type, `set`, `replace`, `take` and
`swap` need only `&self` and no permission. None of them gives a borrow of the content. `set` drops the
old value after the new one is in place.

`RefCell<T>` holds a `T` and a count in place and lacks `Send`. `borrow` and `borrow_mut` are scopes that
give a `Ref<k, T>` and a `RefMut<k, T>`. They need `&Abort`, and abort if the value is borrowed in a
way that excludes it. `try_borrow` and `try_borrow_mut` give an `Option`.

r[std.cell.lock]
`Mutex<T>` holds a word and a `T` in place, and `new(v)` cannot fail. The right to the `T` lies at the word
exactly while the word says that the lock is free. What `lock` gives keeps the `Mutex` borrowed with
`&`. After the step that frees the lock, unlocking uses only the word's address as a number, to
wake a sleeping thread, and touches no byte of the `Mutex`.
