# Conversions that RFC 0111 leaves to other features

- **Kind:** task
- **Status:** open
- **Closed by:** —
- **Blocks:** the goal that no legitimate use needs an escape from the proofs (`no-legitimate-conversion-needs-unsafe`)
- **Rules:** `transmute.view`, `transmute.zeroed`

## Task

The audit of 84 Rust crates for RFC 0111 found three uses that no feature covers yet, on main,
accepted or proposed:

1. **Atomic access to a plain value**, such as `AtomicU32::from_mut` and the atomic views of a
   slice of integers. RFC 0134 allows the step in the machine model (its rules for atomics). Std
   needs a handle that is made from a `RefMut` and gives the plain value back at the end.
2. **A struct that holds an owner and a borrow of what it owns**, as `ouroboros`, `yoke` and
   `rkyv`'s owned archives do. A permission to a part of the owner's memory may serve. Try it on
   one real program before a design.
3. **Memory that the allocator gives zeroed.** `Zeroable` (`transmute.zeroed`) says which types
   may start so. The allocator needs a function that promises zeros.

## Log

### 2026-12-26

Filed from the edit of RFC 0111 that covers the audit.
