# Memory is reached through a claim (RFC 0107, accepted, being built)

2026-12-23

- Before, a permission lent memory by implementing `Place` or `PlaceMut`
  (RFC 0082), stated with a join of stakes and a frame that the compiler
  computed from the type. Now it holds a `Claim`, a Corp's stake paired
  with a state, and `borrow` and `borrow_mut` lend through it
  (`corp.claim`, `ptr.borrow`, `ptr.offset`). `place.trait` and `ptr.via`
  are removed.
- A heap cell is read with `g.get(p)` and written with `g.get_mut(p)`, in
  place of `p.via(&g)` and `p.via_mut(&mut g)` (`heap.grant`).
