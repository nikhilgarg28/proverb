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
| `mem`, `alloc`, `vec`, `boxed`, `text`, `iter`, `lifetime`, `hash`, `fmt`, `perm` | Nothing yet: a file that says what the module will declare |

`Ptr`, `size_of` and `align_of` in `mem` are declared by
`mod.std.builtin`. What the other modules will declare waits on the
questions in [issues/std-library-gaps.md](../issues/std-library-gaps.md);
until it is written, the compiler finds those names in their modules with
no declaration (`PLANNED` in `compiler/crates/resolve/src/names.rs`,
[issues/compiler-reads-std.md](../issues/compiler-reads-std.md)), so that
programs import them from where they will be.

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
- **Built in.** The compiler embeds this directory when it is built, and
  reads it beside every program. `proverb check --std std` checks a copy
  on disk instead, alone.
- **Checked.** `cargo test -p proverb-types` parses, resolves and type
  checks the package, and fails on any error; `cargo test -p
  proverb-resolve` fails if a name of the prelude is missing.
