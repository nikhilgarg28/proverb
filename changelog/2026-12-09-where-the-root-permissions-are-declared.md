# Where the root permissions are declared

2026-12-09

- `mod.std.builtin` now names the module of `perm.root`'s root
  permissions: `Abort`, `Heap` and `Globals` are declared by rule in
  `std::perm`, beside `Deed`, and `mod.prelude` lists them, as RFC 0003's
  accepted examples use them with no import. `perm.root` said they are
  declared by the specification but named no module.
