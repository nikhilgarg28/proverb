# References to parts (`life.project`, `life.project.exclusive`, `life.split`)

2026-12-23

- `project_ref`, `project_mut` and `split_mut` turn a storable reference into
  one to a part, chosen by a value that implements `Part`, `PartMut` or
  `Split`. Slice elements, ranges and splits are ordinary checked code over
  them, and a program can write its own selectors.
- The three are the only functions that build a `Ref` or `RefMut` or change
  one in place. A trusted function may now have a body, checked like any
  other (`mod.std.trusted.checked`). The compiler no longer recognises
  projections by the shape of std's source.
- A shared part may be a static; an exclusive part always comes from the
  whole. Writing to a `static` is reported as P0228.
