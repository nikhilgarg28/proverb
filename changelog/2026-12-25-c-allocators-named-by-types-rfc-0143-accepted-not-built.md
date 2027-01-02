# C allocators named by types (RFC 0143, accepted, not built)

2026-12-25

- `AllocId::of<T>()` replaces `AllocId::named(k)`, so two packages can't name
  one allocator by accident.
- `Vec::push` and `Box::new` return a `Result`, over every allocator, and
  `or_abort()` ends the program instead. `try_push` and `try_new_in` go away.
