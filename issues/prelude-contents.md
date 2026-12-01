# The contents of the prelude

- **Kind:** decision
- **Status:** closed
- **Closed by:** `mod.prelude` and design/standard-library.md, accepted
- **Rules:** `mod.prelude`

## Question

`mod.prelude` says a fixed set of standard names is usable in every file
without an import, and nothing says which. Which names are they?

## What is known

Name resolution needs an answer to resolve any program that uses
`Option` or `Copy`. Until there is one it uses a provisional list in
`compiler/crates/resolve/src/names.rs`: the names the litmus programs use
with no declaration and that the specification declares or uses as
standard. Roughly:

- types: `Option`, `Result`, `Vec`, `VecIn`, `Ptr`, `Nat`, `Int`, `Prop`,
  `Seq`, `Set`, `Ref`, `RefMut`, `Lent`, `Lifetime`, `AllocId`, `String`,
  `Box`, `Token`, `Raw`;
- interfaces: `Discard`, `Copy`, `Drop`, `Logical`, `Allocator`, `Scope`,
  `Iterator`, `Iterate`, `IterateMut`, `Consume`, `Model`, `Lend`,
  `LendMut`, `Lending`, `Deref`, `Resource`;
- permission and proposition families: `PointsTo`, `Uninit`,
  `UninitRange`, `Range`, `Block`, `Alive`, `Dead`, `False`;
- functions: `assert`, `unreachable`, `final`, `snap`, `model`,
  `size_of`, `align_of`, `swap`, `replace`, `free`, `init`, `take`,
  `cell_ref`, `cell_mut`, `as_bytes`, `as_cells`, `aligned_alloc`, `leak`,
  `sym`, `trans`, `congr`, `subst`;
- `SYS`, and the variants `Some`, `None`, `Ok`, `Err`.

Some of these are surely not prelude names (the memory primitives, the
equality lemmas); they are there because litmus programs use them bare.
Each litmus program that uses one would then need an import.

## Options

- **A.** A small prelude (the option and result types and their variants,
  the class interfaces, `assert`), and imports everywhere else; the litmus
  programs gain imports.
- **B.** Decide with the standard library's layout, and keep the
  provisional list until then.

## Log

### 2026-11-30, name resolution

Raised with the resolver, which needs some answer.

### 2026-11-30, owner, in conversation on #11

The standard library is to be written in Proverb: declarations, with
their contracts as the specification gives them, and bodies elided until
the logic stage and a backend can check and compile them. The compiler is
to read it as a package. Which of its names need no import is still the
question here.

### 2026-11-30, owner, in conversation on #14

Accepted the record and its table: the everyday types, classes and
interfaces, `assert`, `unreachable`, `size_of`, `align_of`, and the logic's
vocabulary including `Snap`, `Held` and `Model`. The memory primitives,
the equality lemmas and the lifetime library are imported. The
provisional list in the resolver stays until the compiler reads the
prelude from `std`.
