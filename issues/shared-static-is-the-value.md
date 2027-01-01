# Is a shared static the value itself, started from what is written after `=`?

- **Kind:** decision
- **Status:** open
- **Blocks:** statics of `Atomic<T>`, `Mutex<T>`, `Once<T>` and `Lazy<T>`
- **Rules:** `static.shared`, `static.shared.start`, `static.shared.globals`, `static.shared.class`

## Question

Is [RFC 0241](../design/rfcs/0241-a-shared-static-is-the-value.md) accepted? RFC 0217 stores atomics and locks in place and
says that a static is the value. The rule of RFC 0134 still describes a handle and its storage.

**Recommendation:** accept it. What a user writes stays the same, a struct with locks needs no implementation of its own, and
less is trusted.

Accepting also covers the expected message of two examples that test the parts that go away:
`static-storage-of-ones-own-form` and `second-handle-to-a-storage`. Both stay refused.

## Log

- 2027-01-01: written after `Atomic` and `Mutex` in place were built.
