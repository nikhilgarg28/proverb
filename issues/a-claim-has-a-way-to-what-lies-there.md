# Does a claim lead only to what lies behind it now?

- **Kind:** decision
- **Status:** open
- **Blocks:** `Mutex`, channels, and the build of RFC 0193
- **Rules:** `types.owner`

## Question

Is [RFC 0204](../design/rfcs/0204-a-claim-has-a-way-to-what-lies-there.md) accepted? The proof that RFC 0193 asks of a
claim counts every value that could ever lie at an atomic place. No lock can give it, so a struct that reaches itself
through a `Mutex` would always be refused. The RFC counts only what lies there in the same memory.

**Recommendation:** accept it. `Mutex` has the proofs in a copy of std, and the earlier types keep theirs.

## Log

- 2026-12-30: found while writing `Mutex`.
