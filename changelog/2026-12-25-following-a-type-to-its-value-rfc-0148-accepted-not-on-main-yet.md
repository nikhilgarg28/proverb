# Following a type to its value (RFC 0148, accepted, not on main yet)

2026-12-25

- `x.*` is the value that a `Box`, `Ref`, `RefMut`, `Vec` or `Static` leads to, and any type can
  implement `Deref` to do the same (`ops.deref`, `ops.deref.trait`). The prefix `*x` goes.
- `&x` lends `x` itself. A dot and an index follow one type by themselves, as in Zig
  (`ops.deref.explicit`, `ops.deref.dot`, `ops.deref.index`).
