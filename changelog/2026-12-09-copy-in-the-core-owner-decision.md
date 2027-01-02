# Copy in the core (owner decision)

2026-12-09

- Define *Copy* in chapter 13: primitives, pointers, function pointers,
  tuples and arrays of Copy types, a type parameter bounded `Copy`, and a
  struct or enum declared `Copy` whose fields are Copy at its arguments.
  Before, the core treated only primitives and pointers as Copy, so a
  `T: Copy` value could be neither moved nor returned.
- A type parameter bounded `Copy` is plain. A Copy type has no cleanup:
  declaring a type `Copy` together with `!Discard` or `Drop`, or a
  parameter `Copy` together with `?Discard`, is an error.
  `types.class.copy` states the same for source types.
