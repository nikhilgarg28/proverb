# Iteration

2026-11-29

- `for` runs over any `Iterator`, or over a `Consume` type by its
  `into_iter`. `for x in &p` and `for x in &mut p` lend `p` for the loop.
  Before, `for` was defined for integer ranges only. (`ops.for.iter`,
  `ops.for.consume`, `ops.for.lend`, `gen.std.iter`)
- `.` looks through `Deref`. Before, there was no automatic dereference.
  (`ops.deref.dot`)
- A method's receiver may have a type that dereferences to `Self`.
  (`fn.method.receiver`)
- The permission a method needs is an associated type of its interface, and
  a `move` closure's is read off its body. Before, it was a type parameter,
  `Iterator<P = ()>`. (`gen.interface.perm`, `fn.closure.move.needs`)
- Permission types form tuples. (`perm.tuple`, `perm.lookup.normalize`)
- An interface method may have a default body. (`gen.interface.default`)
