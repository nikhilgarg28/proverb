# How does a program name a value that is only proven to exist?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0205, accepted 2026-12-30
- **Blocks:** `Mutex` and channels
- **Rules:** `logic.choice`

## Question

Is [RFC 0205](../design/rfcs/0205-name-what-exists.md) accepted? Whoever takes a lock knows only that some value is
there. To use the right to it, the program has to name that value. The RFC adds one trusted function for it, `witness`.

**Recommendation:** accept it. The logic admits the principle already, and the function doesn't run.

## Log

- 2026-12-30: the owner chose one trusted function over keeping the value in the lock's books, which needs no new trust
  but longer proofs for each kind of lock ("Yes, one trusted function").
