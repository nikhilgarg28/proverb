# Is a shared static the value itself, started from what is written after `=`?

- **Kind:** decision
- **Status:** open
- **Blocks:** statics of `Atomic<T>`, `Mutex<T>`, `Once<T>` and `Lazy<T>`
- **Rules:** `static.shared`, `static.shared.globals`, `static.shared.class`, `static.mut.init`

## Question

Is [RFC 0241](../design/rfcs/0241-a-shared-static-is-the-value.md) accepted? RFC 0217 stores atomics and locks in place and
says that a static is the value. The rule of RFC 0134 still describes a handle and its storage.

**Recommendation:** accept it. What a user writes stays the same, a struct with locks needs no implementation of its own, and
less is trusted.

Accepting also covers changes to three accepted examples: the message of `static-storage-of-ones-own-form`, the
spelling in `borrow-of-an-atomic-static` and an import in `second-handle-to-a-storage`.

## Log

- 2027-01-01: written after `Atomic` and `Mutex` in place were built.
- 2027-01-01: a fresh review found that the first draft, with a marked field and zeros for the rest, could make values of
  other authors' private types, and that its `trusted` claim was too weak. `Global::start` replaces both.
- 2027-01-01: a second read found that a `start` could need itself or double a value. Both are ruled out.
- 2027-01-01: the owner prefers `Atomic::new(0)`, as in Rust, and takes `= 0` for now, since the other needs functions in
  constants, which are designed separately. So the draft drops `Global` with its `start`, and only four std types have a
  starting value.
