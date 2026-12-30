# Does a claim lead only to what lies behind it now?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0204, accepted 2026-12-30
- **Blocks:** `Mutex`, channels, and the build of RFC 0193
- **Rules:** `types.owner`, `types.owner.circle`

## Question

Is [RFC 0204](../design/rfcs/0204-a-claim-has-a-way-to-what-lies-there.md) accepted? The proof that RFC 0193 asks of a
claim counts every value that could ever lie at an atomic place. No lock can give it, so a struct that reaches itself
through a `Mutex` would always be refused. The RFC counts only what lies there in the same memory.

**Recommendation:** accept it. `Mutex` has the proofs in a copy of std, and the earlier types keep theirs.

## Log

- 2026-12-30: found while writing `Mutex`.
- 2026-12-30: one adversarial review. It found that a lock with a second handle could lose a value. `Sole` got two more
  demands, and the proofs for the lock, `Box` and `Vec` pass with them.
