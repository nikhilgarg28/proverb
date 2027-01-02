# `drop` with a contract (RFC 0049, accepted, not built)

2026-12-26

- `Drop` states what `drop` borrows and gives, as `Needs`, `NeedsMut` and `Gives`. So `Vec` and `Box` get a `drop` that
  takes their allocator, and a `drop` may wait (`values.drop.contract`, `mem.containers.drop`).
- `Iterator`, the closure traits and `Allocator` state what they borrow in the same two types (`gen.trait.perm.modes`).
- `Merged<A, B>` serves two parts that need the same permission with one of it (`perm.merged`).
- A `&mut` tuple of permissions is found part by part (`perm.tuple.parts`, which replaces `perm.tuple.mut`).
