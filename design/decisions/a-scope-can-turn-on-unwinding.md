# Aborting stays the default, and a scope can turn on unwinding; still to be designed

- **Aliases:** —
- **Date (UTC):** 2026-12-31 18:03Z
- **Rules or area:** panics and unwinding; interop with Rust
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "agree on unwinding, and that also is sufficient for us to be able to call into Rust. We just have to take in an unwind context and call Rust there". This agreed to a proposal in the same thread: aborting is the default, a scope can turn unwinding on, an inner block can turn it off again, and where it is on the compiler refuses a call that may panic while an invariant is broken or a value has to be given back.
- **Serves:** guards for invariants in the language itself
- **Recorded in:** no RFC yet
- **Audit:** Would change [an abort ends the process, and nothing unwinds](an-abort-ends-the-process.md), which stands until an RFC is accepted
