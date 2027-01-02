# The standard library

2026-11-30

- The standard library is the package `std`, and the prelude is a table of
  its names. Before, `mod.prelude` said a fixed set of names needed no
  import and did not say which. The memory primitives, the equality lemmas
  and the lifetime library are not in it. (`mod.prelude`, `mod.std`)
- The primitive types, `Ptr`, `size_of`, `align_of`, the classes and the
  logic's own types are declared by rule in modules of `std`, and only `std::prim` gives a primitive type
  methods of its own. Before, nothing declared them, and an `impl` block
  with no interface could be written for any type in any module.
  (`mod.std.builtin`)
- A function of `std` may have its body still to be written, as `{ .. }`;
  a program that reaches one cannot be built. (`mod.std.pending`)
