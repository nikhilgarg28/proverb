# `std::class` is `std::marker`

2026-12-09

- The module that declares `Copy`, `Discard`, `Drop` and `Logical` is
  renamed `std::marker` (owner's decision, 2026-12-09), the name Rust uses
  for its marker traits. `mod.std.builtin` and the prelude table of
  `mod.prelude` say so; nothing else changes.
