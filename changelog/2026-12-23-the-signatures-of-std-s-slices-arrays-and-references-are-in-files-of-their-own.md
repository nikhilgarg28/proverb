# The signatures of std's slices, arrays and references are in files of their own

2026-12-23

- `std::slice`, `std::array` and `std::lifetime` are now module specs
  (RFC 0051). `api.prvb` has the types, signatures and contracts, and
  `body.prvb` the implementation. The names and contracts are the same.
- A trusted declaration of `std` can now stand in a spec without a body, as
  `mod.spec.items` says. All of `std::lifetime`'s are in its `api.prvb`. The
  compiler asked the implementation to write them.
- A logic member of an `impl` for `[T; N]` can be declared in a spec and
  written in the implementation. The compiler refused it with P0300.
