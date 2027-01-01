# May a union, a type parameter and an associated type be declared `Phantom`?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0230, accepted 2026-12-31
- **Blocks:** `Mutex<T>` stored in place, and every type whose protocol keeps a permission at a cell
- **Rules:** `types.class.phantom`, `fn.erase`, `ops.union`, `values.drop.union`, `cell.right.shared`, `cell.right.step`

## Question

Is [RFC 0230](../design/rfcs/0230-phantom-unions-and-parameters.md) accepted? `Mutex<T>` keeps the right to its value at
the lock's word while the lock is free. The type for "the right is here, or it is away" must take no bytes, and std must
be able to say in a trait that it takes none.

**Recommendation:** accept it. It adds no syntax and no trust, and `Mutex` runs with it on all three backends.

## Log

- 2026-12-31: the need was found while `Mutex` in place was built on RFC 0217, whose text says "enum" where only a union
  has no tag.
- 2026-12-31: a fresh review found nothing wrong with the unions. It found two ways past the bound, by a trait's
  argument and by a `where` clause, and some sentences that said too little. The text and the unmerged build have them.
- 2026-12-31: accepted (`design/decisions/rfc-0230-accepted.md`).
