# `Static<T>` in the core, and the order of `x += e` (RFC 0161, accepted)

2026-12-30

- Every assignment runs its right side first, `x += e` too (`ops.assign.order`).
- The core forms a handle with `&static p` and reads it with `static_get` (`core.check.static-addr`), and a static
  may hold the address of another. No static may lead back to itself.
