# Is a shared static the value itself, written as `Atomic::new(0)`?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0241 is accepted](../design/decisions/rfc-0241-accepted.md)
- **Blocks:** statics of `Atomic<T>`, `Mutex<T>`, `Once<T>` and `Lazy<T>`
- **Rules:** `static.shared`, `static.shared.globals`, `static.shared.class`, `static.lazy`

## Question

Is [RFC 0241](../design/rfcs/0241-a-shared-static-is-the-value.md) accepted? RFC 0217 stores atomics and locks in place and
says that a static is the value. The rule of RFC 0134 still describes a handle and its storage.

**Recommendation:** accept it. `static NEXT: Atomic<u64> = Atomic::new(0);` reads as in Rust, a struct with locks or a type of one's own can be
a static, and less is trusted. It needs `const fn` ([RFC 0243](https://github.com/nikhilgarg28/proverb/tree/claude/const-calls)) before it
can be built in full.

Accepting also covers changes to 20 accepted examples, which the RFC lists. 16 of them only write `Atomic::new(0)` and the like in place of `0`.

## Log

- 2027-01-01: written after `Atomic` and `Mutex` in place were built.
- 2027-01-01: a fresh review found that the first draft, with a marked field and zeros for the rest, could make values of
  other authors' private types, and that its `trusted` claim was too weak. `Global::start` replaces both.
- 2027-01-01: a second read found that a `start` could need itself or double a value. Both are ruled out.
- 2027-01-01: the owner prefers `Atomic::new(0)`, as in Rust, and takes `= 0` for now, since the other needs functions in
  constants, which are designed separately. So the draft drops `Global` with its `start`, and only four std types have a
  starting value.
- 2027-01-01: the owner decided that `const fn` is built first and that all special forms go. So nothing is left of the
  starting values: the draft takes `Atomic::new(0)` and leaves to RFC 0243 what an initializer may call.
- 2027-01-01: the owner asked whether some types are special here or a general rule holds. The general rule (every static is
  its value, and a cell inside its type makes it a shared one) was explained, and the owner accepted the RFC.
