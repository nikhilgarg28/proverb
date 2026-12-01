# The standard library

The package `std` (`mod.std`), in Proverb. Its design is
[design/standard-library.md](../design/standard-library.md); which of its
names need no import is the table of `mod.prelude`.

## What is here

| Module | Holds |
|---|---|
| `option`, `result` | `Option` and `Result`, with the methods the specification uses |
| `class` | `Drop`. `Copy`, `Discard` and `Logical` are declared by `mod.std.builtin` |
| `cmp`, `clone` | The comparison interfaces and `Ordering`, and `Clone` (`gen.std`) |
| `logical` | `Model`, and the logic functions on `Nat` that the integer methods are stated with. `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `model`, `snap` and `final` are declared by `mod.std.builtin` |
| `ops` | `assert` |
| `prim` | The methods of the integer types, one file per type |

The rest of the plan, `mem`, `alloc`, `vec`, `boxed`, `text`, `iter`,
`lifetime`, `hash` and `fmt`, waits on the questions in
[issues/std-library-gaps.md](../issues/std-library-gaps.md).

## How it is written

- **Declarations first.** Each function is declared with the contract the
  specification gives it. Its body is `{ .. }` until the logic and a
  backend can check and build it (`mod.std.pending`). Where the
  specification states no contract yet, the declaration has none, and the
  gap is listed in the issue above: a missing contract promises less, and
  is never trusted.
- **Generated files.** `prim/u8.prvb` to `prim/usize.prvb` are made from
  `prim/int.template` by `cargo xtask std`. Edit the template, never a
  generated file; `cargo xtask check` fails when they differ.
- **Checked.** `cargo test -p proverb-types` parses, resolves and type
  checks the package, and fails on any error.
