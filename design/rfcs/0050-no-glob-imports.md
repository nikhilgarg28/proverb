# RFC 0050: No glob imports

- **Status:** draft
- **Issue:** issues/glob-imports.md
- **Supersedes:** none

## Summary

`use path::*` is removed from Proverb. Every name an import or a re-export
binds is written in that import. This holds for a module's contents, for an
enum's variants, for a `*` entry inside a brace list and for `pub use`.
There is no exception: the prelude is a fixed table of names and stays as
it is, and tests name or qualify what they use.

The reason is compile time. Globs are the only construct that makes the
set of names a module binds depend on the contents of other modules. They
force the import index to be a fixpoint over the whole package, and they
make every unqualified name depend on its absence from every globbed
module, which defeats recording precise dependencies for incremental
builds.

This RFC changes `mod.use.glob`, which RFC 0006 (accepted) introduced: the
rule keeps its identifier and now rejects what it used to define. It
removes the sentences of `mod.names.collision`, `mod.names.lookup` and
`mod.vis.local` that deferred to it, and makes explicit in
`mod.use.forms` that enum variants are imported by name. It changes the
outcome of five decided package examples of RFC 0006; they are listed
under [Examples that change](#examples-that-change).

The owner chose this on 2026-12-05 while discussing draft RFC 0014 (pull
request #95), which stated it as item G1 in prose but changed no rule and
added no example. That RFC was never merged and its proof-search half has
since been replaced by other records. This RFC is G1 on its own, written
against the rules as they stand.

Nothing here is implemented. The compiler still accepts globs. The package
examples are paper examples and have not been run.

## Motivation

```
// src/lib.prvb
use crate::shapes::*;
use crate::color::*;

fn paint() -> Paint { mix(Red, unit()) }
```

To resolve `mix`, `Red` and `unit` the compiler must know everything
`shapes` and `color` export. Those modules may themselves contain
`pub use other::*`, so their exports depend on further modules, possibly in
a cycle. The current rule answers this with shadowing by named bindings in
either order, merging of candidates with the same identity, ambiguity
reported only at a use, and a fixpoint for cycles. The costs:

1. **A fixpoint over the package.** `ImportIndex::build` in
   `compiler/crates/resolve/src/imports.rs` resolves every import of the
   package in rounds until nothing changes, on one thread. Without globs,
   a named import is resolved by following its path: one walk per import,
   independent of every other module's imports except the re-exports on
   that path.
2. **Measured cost.** The spike on pull request #95
   (`spikes/name-lookup-costs/`, commit `6f50c76c`; 50 library modules of
   40 functions, 2,000 calling functions, 10,000 calls, release build, two
   virtual CPUs, median of 5) measured resolution at 8.8 ms with qualified
   paths, 26 ms with named imports, 112 ms with a glob of each library and
   510 ms with a facade of glob re-exports. These figures are from that
   compiler; they have not been re-measured on the current one.
3. **Absence dependencies.** With a glob in scope, the meaning of an
   unqualified name depends on that name *not* being declared in the
   current module and on which globbed modules declare it. Adding a public
   function to any globbed module can change or break the meaning of code
   that never mentions that module by name. An incremental build must
   therefore re-resolve every module that globs a changed module. With
   named imports, a module's bindings are a function of its own text, and
   an edit to another module affects it only through a name it wrote.
4. **Per-declaration work.** `design/performance.md` makes the item the
   unit of parallel work. Without globs, the names in scope for an item
   are known after parsing its own module, so resolution of a module needs
   no other module's import table to be complete.
5. **A silent change of meaning.** With `use Color::*`, deleting the
   variant `Red` turns the match arm `Red => ..` into a binding that
   matches everything (`mod.names.pattern`). With `use Color::Red` the
   import fails instead.
6. **Readers.** Proverb is written to be read by agents from signatures
   and imports. With named imports, the declaration of any unqualified
   name is found from the file alone.

## Design

### What is written instead

```
use app::shapes::{Circle, Square};       // name the items
use app::color::Color::{Red, Green};     // name the variants
use app::math as m;                      // or import the module: m::add(a, b)
pub use crate::lexer::{Token, lex};      // a re-export names its items
pub use crate::lexer;                    // or re-exports the module
```

A facade module lists what it re-exports. It changes when an item is
added, as a signature does. A package that wants its own prelude writes a
module of named re-exports, and its clients import from it by name.

A test module does not inherit its parent's names (`mod.names.lookup`) and
cannot glob them. It names them or qualifies them:

```
#[cfg(test)]
mod tests {
    use super::Counter;

    #[test]
    fn new_is_zero() { assert(super::zero().value() == Counter::new().value()); }
}
```

### The rule

`mod.use.glob` becomes:

> There is no glob import. A `*` in a use tree is an error wherever it is
> written: as the whole tree after a path, as an entry of a brace list,
> with or without a visibility modifier, and after a module, an enum or
> any other path. Every name an import or a re-export binds is written in
> that import, as its last path segment, as `self` in a brace list, or as
> its alias. A module's contents are used by naming them, or by importing
> the module and qualifying. An enum's variants are imported by name or
> written through the enum. The prelude of mod.prelude is a fixed table of
> names, not a glob.

The identifier is kept, so that every citation of it in examples and in
RFC 0006 still leads to the current rule on globs.

The error does not depend on what the path names or on whether any name
would be used. `use self::*;` is this error, where before it had its own.

### No exceptions

- **The prelude** needs none. `mod.prelude` is a fixed table of names,
  the last step of `mod.names.lookup`. Looking a name up in it is one
  table lookup, it is the same table for every module, and it has no
  shadowing rule beyond "any binding of the module hides it". It causes
  none of the costs above, so it is unchanged. It is also not something
  user code can extend.
- **Tests** get none. The owner considered `use super::*` on 2026-12-06
  and chose naming or qualifying.
- **Enum variants** get none, because of cost 5.
- **Generated code.** A macro or a derive that emits imports emits named
  ones. This RFC adds no rule for that: generated source obeys the same
  rules as written source.

### Variants by name

Only `mod.use.glob` said that an enum's variants can be imported, and it
is about to stop saying it. `mod.use.forms` gains: "An enum is a path
prefix for its variants: `use a::Color::{Red, Green};` imports two
variants by name." The compiler already resolves such imports
(`Def::Variant` in `imports.rs`), and the prelude already binds `Some`,
`None`, `Ok` and `Err` this way. This is decision G3 of the issue.

### The grammar

Chapter 30 (RFC 0028, accepted, not yet on `main`) has:

```
use-tree    = `::`? (part `::`)* ( part (`as` (name | `_`))?
                                 | `*` | `{` list(use-tree) `}` )
```

The `*` alternative is deleted. That chapter is patched where it lives,
on the branch that carries it, in the pull request that records this
RFC's acceptance there. The parser goes on recognising `*` at that
position only so that it can report this rule's error and continue with
the rest of the tree; it produces no syntax-tree node for it.

### The error

Diagnostics are specified by `design/diagnostics.md`, not here. What the
build must deliver, under that record's "one cause, one error" and "what
to do":

```
error: glob imports are not supported
 --> src/lib.prvb:1:21
  |
1 | use crate::shapes::*;
  |                    ^ every imported name is written out
  |
  = help: this module uses `Circle` and `unit` from `crate::shapes`:
          use crate::shapes::{Circle, unit};
  = help: or import the module, `use crate::shapes;`, and write `shapes::Circle`
```

- One error, at the `*`.
- When the path resolves to a module or an enum, the compiler looks up
  the names this module uses and does not otherwise find, among that
  target's accessible bindings, and offers the named import as an edit a
  tool can apply. Those names produce no "not found" errors of their own.
  This lookup happens only after the error, in one module's table; it is
  not the glob machinery and involves no fixpoint.
- When the path does not resolve, the error for the path is reported and
  the glob error is not: one cause.
- A new code and its page under `diagnostics/` come with the build.

This is decision G4.

### What the compiler can then drop

Not part of the language, but the point of the change:

- the rounds in `ImportIndex::build`: each named import is resolved by
  following its path, with cycle detection for named re-export cycles
  (`mod.vis.local` already makes an empty cycle an error);
- glob candidate sets, same-identity merging, use-site ambiguity and the
  ambiguity carried in package metadata for downstream crates;
- the glob cases of the Lean organization model
  (`lean/Reference/Organization/`) and the differential tests that
  compare glob cycles with `rustc`.

The issue `import-index-without-rounds` on pull request #95 states the
target: resolution with named imports within 1.5 times resolution with
qualified paths on the spike's package.

### Examples that change

Decided examples of RFC 0006 that this RFC changes, at the owner's request
of 2026-12-05 and 2026-12-10:

| Example | Before | Now |
|---|---|---|
| `glob-imports.accept.json` | Accepted: shadowing, same identity, enum globs, cycles | Deleted; every form in it is rejected. Its named equivalent is `named-for-glob.accept.json` |
| `glob-reexports.accept.json` | Accepted: public globs keep restricted visibility | Deleted; replaced by `glob-reexports.reject.json` |
| `glob-imports.reject.json` | Rejected: a used name with two glob candidates is ambiguous | Still rejected, now for the glob itself, with one unambiguous name |
| `glob-private.reject.json` | Rejected: a glob does not import a private item | Deleted; the question no longer arises |
| `glob-self.reject.json` | Rejected: "cannot glob-import a module into itself" | Still rejected, with the general error |

`examples/code-organization/src/lib.prvb` used `use super::*;` in its test
module and now names `Counter`. No file under `std/`, `litmus/` or
`examples/` on `main` or on the build branches uses a glob otherwise.

## Rules

| Rule | Examples |
|---|---|
| `mod.use.glob` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/glob-imports.reject.json`, `litmus-packages/code-organization/glob-reexports.reject.json`, `litmus-packages/code-organization/glob-variants.reject.json`, `litmus-packages/code-organization/glob-nested.reject.json`, `litmus-packages/code-organization/glob-unused.reject.json`, `litmus-packages/code-organization/glob-self.reject.json` |
| `mod.use.forms` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/glob-nested.reject.json` |
| `mod.names.lookup` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/parent-path.reject.json` |
| `mod.names.collision` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json` |
| `mod.vis.local` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/named-reexport-cycle.reject.json` |

`mod.names.collision`, `mod.names.lookup` and `mod.vis.local` each lose
only the sentence that deferred to the old `mod.use.glob`. With globs gone,
a cycle of named re-exports is the only import cycle, and
`named-reexport-cycle.reject.json` records that it stays an error.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Trait methods still need the trait in scope by a named or anonymous import (`mod.method.outside`); there is no way left to bring every trait of a module into scope at once. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | A module's bindings are determined by its own declarations and the leaves of its own use trees. The import index needs no fixpoint. An unqualified name depends on the current module, the primitive types and the prelude table, and on no other module's contents. Package metadata no longer records glob candidates or ambiguity. The module spec RFC under review can treat imports in a `spec mod` and an `impl mod` as plain lists of names. |
| C interoperability | None. `use "header.h" { .. }` already lists its names (`mod.use.c`). |
| Diagnostics | One new error, described above. The old errors for glob ambiguity and self globs go. |
| Trust model and Lean model | No trust change. The Lean organization model loses its glob cases. |

Draft RFC 0014 also proposed that an unused import is an error (U1). That
is not part of this RFC. The two fit: without globs, "unused" is decided
per named leaf.

## Alternatives

- **Keep globs (the current rule).** The costs in Motivation. Rust keeps
  them and pays with a fixpoint in name resolution.
- **Globs of enum variants only.** An enum's variant list is closed and
  local, so this needs no fixpoint. It keeps cost 5 and the absence
  dependency on the enum's declaration, and it is a special case.
- **`use super::*` in test modules only.** Convenient, and a single
  non-recursive glob needs no fixpoint. It is a special case tied to a
  configuration, and it keeps the absence dependency for the parent. The
  owner declined it.
- **Non-re-exported globs only (`use` but not `pub use`).** Removes the
  fixpoint, since no glob then feeds another. Keeps costs 3, 5 and 6.
- **A user-declared prelude module.** Go and Zig have none. It is a glob
  under another name.
- **Remove the standard prelude as well.** Uniform, but it buys no
  compile time: the prelude is one fixed table. Every file would import
  `Option` and `Result`.

## Prior art

- **Go** has `import . "pkg"`, discouraged and rejected by common linters;
  ordinary imports bind only the package name, and unused imports are
  errors.
- **Zig** has no glob import; `usingnamespace` was removed in 0.15 for
  reasons close to these (names whose origin cannot be found from the
  file, and incremental compilation).
- **Rust** has glob imports and re-exports. Its resolver iterates to a
  fixpoint over imports and macros; `clippy::wildcard_imports` exists
  because of costs 3 and 6. RFC 0006 took Rust's rule as its default.
- **Python** has `from m import *`, discouraged by PEP 8 for cost 6.

## Unresolved questions

The decisions are in `issues/glob-imports.md`: G1 (chosen by the owner on
2026-12-05), and G2 to G4, which are recommendations awaiting the owner.
Each blocks only the build below.

Implementation sequence, once accepted:

1. Design: record acceptance, the changelog entry, and the deletion of `*`
   from `use-tree` in chapter 30 on the branch that carries it.
2. Lean organization model: remove glob cases; named re-export cycles
   stay.
3. Parser: no `*` node; the error and recovery. Resolver: resolve named
   imports by following paths, per module, with no rounds; the error's
   suggested import. Remove glob tests, and port any compiler test that
   uses a glob for convenience.
4. Verify: the rejected examples above fail with this error and for no
   other reason; the accepted one passes; the differential test of the
   organization model agrees; `cargo xtask bench` shows resolution of
   named imports within 1.5 times qualified paths on the spike's package.

Not yet done for this draft: the adversarial review in a fresh session.
