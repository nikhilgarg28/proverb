# What must a claim to memory say of its types?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0193, accepted 2026-12-29
- **Blocks:** `Rc`, `LocalMutex`, `ThreadLocal`, and the check for ownership circles
- **Rules:** `corp.send`, `types.class.send`, `types.owner`, `types.owner.circle`, `types.owner.hidden`, `mach.atomic.step`, `corp.apart`

## Question

Is [RFC 0193](../design/rfcs/0193-what-a-claim-says-of-its-types.md) accepted? Today a `Holding` or a `Claim` can take
a value that belongs to one thread to another, by naming it only in a proof. The RFC says what has to be proved before
a claim may be sent: once for each kind of memory, and for the Heap also which types the claim owns.

**Recommendation:** accept it. The proofs exist for the Heap and for the memory behind `Arc`. The alternative is a
trusted mark that only std may set, which leaves libraries without pointer types of their own for threads.

## Log

- 2026-12-29: found while building the check of `types.owner`.
- 2026-12-29: the proofs for the Heap, `Box`, `Arc` and `Weak` pass in a copy of std.
- 2026-12-29: one adversarial review. Its findings are in the RFC.
- 2026-12-29: accepted by the owner.
