# RFC 0050: Language changes for compile time

- **Status:** draft
- **Issue:** issues/compile-time-language.md
- **Supersedes:** none

## Summary

Four changes that make the compiler do less work, each at the cost of a
little more source text. They are the items of draft RFC 0014 (pull
request #95, never merged) that are still live, rewritten against the
language as it stands. The owner chose each of them on 2026-12-05 and
2026-12-06.

- **G1. No glob imports.** `use path::*` is removed, for a module's
  contents, an enum's variants, an entry of a brace list and `pub use`.
  Every name an import binds is written in it. No exception: the prelude
  is a fixed table of names and stays, and tests name or qualify what they
  use.
- **C1′. Nothing inside a signature is gated by configuration.** `cfg`
  decides whether a declaration exists, never what its parameters, fields,
  variants, bounds, contract or trait members are.
- **U1. An unused import is an error.** A re-export counts as used.
- **U2. Unused parameters, `needs` entries and local names are warned
  about**, unless the name begins with `_`.

G1 changes `mod.use.glob`, which RFC 0006 (accepted) introduced: the rule
keeps its identifier and now rejects what it used to define. It removes
the sentences of `mod.names.collision`, `mod.names.lookup` and
`mod.vis.local` that deferred to it, and states in `mod.use.forms` that
enum variants are imported by name. C1′ changes `cfg.placement`, also from
RFC 0006. U1 adds `mod.use.unused`. U2 adds no rule: it is a requirement
on the compiler's warnings. Six decided package examples of RFC 0006
change outcome or program, and eleven more carry an import that U1 would
reject; all are listed under
[Examples that change](#5-examples-that-change).

RFC 0014's other half, proof search (H1 to H9), is not here. The owner's
later decisions and RFCs 0036 and 0047 replaced it; see
[What is not carried over](#6-what-is-not-carried-over-from-rfc-0014).

Nothing here is implemented. The compiler still accepts globs and gated
fields and does not report unused imports. The package examples are paper
examples and have not been run.

## Motivation

`AGENTS.md` ranks fast compilation above source brevity, and
`design/performance.md` makes the item the unit of parallel and
incremental work. Each change below removes something that makes one
item's meaning depend on more of the program than it names.

### Globs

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

### Configuration inside signatures

```
pub struct Stats {
    count: u32,
    #[cfg(debug_assertions)]
    calls: u32,
}

pub fn record(s: &mut Stats, #[cfg(debug_assertions)] trace: bool) { .. }
```

`Stats` and `record` have two signatures, one per configuration. So does
every function that takes a `Stats`, every layout that contains one, every
proof about its model, and so on outward. The edit loop alternates between
a build and a test build, and between dev and release; with gated
signatures those builds share little even when the compiler keys each item
by what it actually read (`issues/configuration-in-every-key.md`). On the
spike's package, which has no `cfg` at all, switching from dev to release
recomputed every typed body and core check (255 ms against 127 ms warm),
because the configuration is part of every key today. Fixing the keys is
implementation work; this rule is what makes the fix pay, by confining
what configuration can change to whether a declaration exists.

### Unused imports and names

An import that nothing uses is still an edge: the module's lookups depend
on another module, and an edit there invalidates work here. A `needs`
entry that the body never uses costs every caller an obligation to prove
or a permission to supply, and puts one more fact in front of every proof
search in the body. Neither does anything for the program.

## Design

### 1. No glob imports (G1)

#### What is written instead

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

#### The rule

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

#### No exceptions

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

#### Variants by name

Only `mod.use.glob` said that an enum's variants can be imported, and it
is about to stop saying it. `mod.use.forms` gains: "An enum is a path
prefix for its variants: `use a::Color::{Red, Green};` imports two
variants by name." The compiler already resolves such imports
(`Def::Variant` in `imports.rs`), and the prelude already binds `Some`,
`None`, `Ok` and `Err` this way. This is decision G3 of the issue.

#### The grammar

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

#### The error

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

#### What the compiler can then drop

Not part of the language, but the point of the change:

- the rounds in `ImportIndex::build`: each named import is resolved by
  following its path, with cycle detection for named re-export cycles
  (`mod.vis.local` already makes an empty cycle an error);
- glob candidate sets, same-identity merging, use-site ambiguity and the
  ambiguity carried in package metadata for downstream crates;
- the glob cases of the Lean organization model
  (`lean/Reference/Organization/`) and the differential tests that
  compare glob cycles with `rustc`.

`issues/import-index-without-rounds.md` states the target: resolution with named imports within 1.5 times resolution with
qualified paths on the spike's package.

### 2. Nothing inside a signature is gated (C1′)

```
#[cfg(unix)]
pub fn page() -> u64 { 4096u64 }       // accept: two whole items

#[cfg(not(unix))]
pub fn page() -> u32 { 4096u32 }

impl Meter {
    #[cfg(debug_assertions)]
    pub fn count(&self) -> u32 { .. }  // accept: an inherent method is an item
}

pub fn f(x: u32) -> u32 {
    #[cfg(debug_assertions)]
    log(x);                            // accept: a statement
    x
}

pub fn g(x: u32, #[cfg(debug_assertions)] trace: bool) -> u32 { x }  // reject
pub struct Stats { count: u32, #[cfg(debug_assertions)] calls: u32 }  // reject
pub enum Event { Start, #[cfg(debug_assertions)] Trace }              // reject
```

`cfg.placement` becomes:

> Cfg gates a complete syntactic form at a supported attribute position:
> modules and items, impl members, statements, and expression positions
> including list elements and match arms. Removing a list element removes
> its separator. The selected source must form a valid program in that
> position. There is no arbitrary token substitution. Nothing inside a
> declaration's signature is gated, whether cfg is written there or
> supplied through cfg.helpers: not a parameter, generic parameter, bound,
> needs or gives entry, field, variant or trait member. A field of a
> struct literal and a field of a pattern are not gated either, since the
> fields they name are present in every configuration. A declaration that
> is present has the signature written; configuration decides only whether
> it is present. A gated module gates its descendants.

What is written instead: a per-configuration field becomes two gated
structs, or a field whose type is a gated alias; a per-configuration
parameter becomes two gated functions; a per-configuration variant becomes
two gated enums, or a variant that is always there.

Changes from RFC 0014's text, for the language as it is now:

- **Supplied gates.** `#[when(p, cfg(q))]` (RFC 0028; `cfg_attr` on
  `main`) supplies a `cfg`, so the rule covers a gate "supplied through
  cfg.helpers". `#[when(test, derive(Debug))]` on a type is still
  accepted: it decides whether an impl exists, which is an item.
- **Literal and pattern fields.** The current rule lets `cfg` gate a field
  of a struct literal and of a pattern, to match a gated field of the
  declaration. With no gated fields these positions can only produce a
  literal that is wrong in one configuration, so they go. Match arms stay:
  an arm is an expression position, and which arms are reachable can
  depend on a gated constant.
- **Trait members.** A trait's members are its signature, so none is
  gated. A member of an inherent impl is an item and may be. A member of a
  trait impl may be gated only to the extent the impl still matches its
  trait in every configuration, which the existing impl check decides;
  this RFC adds nothing there.
- **Variants.** With no gated variants, a `match` is exhaustive in every
  configuration or in none.
- **Module specs.** The `spec mod` design under review restates
  signatures. Under this rule a restated signature is one text, not one
  per configuration.

The grammar keeps `attr*` at parameters, generic parameters, fields and
variants (chapter 30), because an attribute other than `cfg` may be valid
there under a later RFC. Today no attribute of the closed set is, so the
error is always this one.

The stronger rule C2, one public surface in every configuration, stays
deferred as the owner chose on 2026-12-06.

### 3. An unused import is an error (U1)

`mod.use.unused`:

> Every name an import binds is used in the import's scope, or the import
> is an error. A use is a path or a name that resolves through the
> binding, in a body, a signature, a contract, a proof or another import.
> An import of a trait, named or anonymous, is also used when a method
> call resolves through that trait under mod.method.outside. An import
> with a visibility modifier is a re-export and counts as used. Each entry
> of a brace list is judged on its own. Configuration is applied first
> (cfg.selection): a binding used only in code that configuration removes
> is unused, so its import carries the same gate as that code.

```
use crate::math::add;       // reject if nothing in this module uses `add`
pub use crate::math::sub;   // accept: a re-export

#[cfg(test)]
use crate::math::mul;       // accept: gated with its only use
#[test]
fn doubles() { assert(mul(2u32, 2u32) == 4u32); }
```

With G1 every import is a list of leaves, so "unused" is a property of one
leaf and the fix is deleting it. The error names the leaf and offers the
deletion as an edit a tool can apply; for a use that only test code makes,
it offers the gate instead.

Changes from RFC 0014's text: a use inside another import's path counts
(`use a::b; use b::c;`), a named trait import counts when a method
resolves through it, and each brace-list entry is judged on its own. All
three were implied.

The cost to the compiler is one bit per import leaf, set during
resolution, which resolves every name anyway. The check is per module and
needs no other module.

Not covered: an unused `mod` declaration, an unused dependency in a
manifest, and an unused private item. Each is a different question.

### 4. Unused parameters, `needs` entries and local names warn (U2)

A warning, unless the name begins with `_`, for:

- a parameter the body does not use;
- a local name the body does not use: a `let`, a pattern binding, a
  closure parameter, and a name given to a fact (`if h: c`, `h: pat =>`,
  `h: let ..`, a loop's names under RFC 0040, an operand name under
  RFC 0042);
- an entry of `needs` the body does not use. A proposition entry is used
  when a proof written in the body names it or a proof the elaborator
  finds refers to it. A permission entry is used when the body uses the
  permission, passes it on or returns it in `gives`.

A declaration with no body (a trait member without a default, a trusted
import) has nothing to be unused in and gets no warning. An unnamed
`needs` entry is silenced by naming it: `_h: @(..)`.

Changes from RFC 0014's text: named facts are local names like any other,
since every implicit fact can now be named; and the elaborator is where
holes are filled (the owner's decision of 2026-12-09), so it knows which
entries each found proof used without a second analysis.

A linear local that is never used is already an error, because it is not
consumed. This warning is about names whose values may be dropped.

These are warnings so that code under construction still builds. They
decide nothing about what is accepted, so they are not rules of the
specification and have no examples under `litmus/`. They are a requirement
on the compiler: each gets a code, a page under `diagnostics/` and a test
of its rendered text, as `design/diagnostics.md` requires of every
diagnostic.

### 5. Examples that change

Decided examples of RFC 0006 that this RFC changes, at the owner's request
of 2026-12-05 and 2026-12-10:

| Example | Before | Now |
|---|---|---|
| `glob-imports.accept.json` | Accepted: shadowing, same identity, enum globs, cycles | Deleted; every form in it is rejected. Its named equivalent is `named-for-glob.accept.json` |
| `glob-reexports.accept.json` | Accepted: public globs keep restricted visibility | Deleted; replaced by `glob-reexports.reject.json` |
| `glob-imports.reject.json` | Rejected: a used name with two glob candidates is ambiguous | Still rejected, now for the glob itself, with one unambiguous name |
| `glob-private.reject.json` | Rejected: a glob does not import a private item | Deleted; the question no longer arises |
| `glob-self.reject.json` | Rejected: "cannot glob-import a module into itself" | Still rejected, with the general error |

For C1′:

| Example | Before | Now |
|---|---|---|
| `cfg-structural.accept.json` | Accepted: an inactive field, literal field and statement disappear | Still accepted, with an inactive item and statement. The gated field and literal field are `gated-field.reject.json` and `gated-literal-field.reject.json` |

For U1, these accepted examples of earlier RFCs carry an import that
nothing in the example uses. They were found by a text search, not by a
compiler, so the list may be incomplete. Their outcomes do not change in
this pull request. When the owner accepts U1, the unused import is deleted
from each in the pull request that records acceptance:

- `litmus-packages/code-organization/`: `process-isolation`,
  `target-failure-scheduling`, `test-entry-needs`, `test-inclusion`,
  `test-signature`, `workflow` (each imports `expect_eq`) and `use-tree`
  (`Z`), all `.accept.json`;
- `litmus-packages/try-blocks/`: `inner-using-cleanup.accept.json`
  (`LendMut`), `success-fact.accept.json` (`Try`, `TryView`);
- `litmus/gen-instance/`: `same-key-meets-bound.accept.prvb`,
  `two-keys-one-instance.accept.prvb` (`Alive`).

`std/prim/` on `main` imports `shl` and `shr` in six files that do not use
them; std on the build branch is checked when U1 is built.

`examples/code-organization/src/lib.prvb` used `use super::*;` in its test
module and now names `Counter`. No file under `std/`, `litmus/` or
`examples/` on `main` or on the build branches uses a glob otherwise.

### 6. What is not carried over from RFC 0014

- **Proof search (H1 to H9).** H1 (the elaborator fills every hole, the
  core only checks) is the owner's decision of 2026-12-09 and is being
  built. H5 chose simplex with branch-and-bound; the owner chose an
  omega-style procedure on 2026-12-10 (RFC 0047), which also covers H3,
  H4, H6 and H7. H2 (a hole never applies a trait law) agrees with the
  owner's later decision that search never uses library lemmas. H8, a
  proof store, was never decided beyond "after measurement" and belongs
  with the build store of RFC 0013.
- **C2, M2 and a budget for compile-time evaluation.** Deferred or set
  aside by the owner on 2026-12-06; nothing has changed.
- **Implementation findings.** Two are carried to `main` with this RFC
  because it depends on them: `issues/import-index-without-rounds.md` and
  `issues/configuration-in-every-key.md`, with the spike
  `spikes/name-lookup-costs/` that their figures come from. The others on
  pull request #95 (`trait-calls-core-check-cost`, `method-lookup-index`,
  `module-group-scheduling`, `pattern-names-always-bind`) describe the
  compiler path that is being replaced and stay on that branch.

## Rules

| Rule | Examples |
|---|---|
| `mod.use.glob` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/glob-imports.reject.json`, `litmus-packages/code-organization/glob-reexports.reject.json`, `litmus-packages/code-organization/glob-variants.reject.json`, `litmus-packages/code-organization/glob-nested.reject.json`, `litmus-packages/code-organization/glob-unused.reject.json`, `litmus-packages/code-organization/glob-self.reject.json` |
| `mod.use.forms` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/glob-nested.reject.json` |
| `mod.names.lookup` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/parent-path.reject.json` |
| `mod.names.collision` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json` |
| `mod.vis.local` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/named-reexport-cycle.reject.json` |
| `cfg.placement` | `litmus-packages/configuration-signatures/whole-items.accept.json`, `litmus-packages/configuration-signatures/gated-types.accept.json`, `litmus-packages/configuration-signatures/gated-parameter.reject.json`, `litmus-packages/configuration-signatures/gated-field.reject.json`, `litmus-packages/configuration-signatures/gated-variant.reject.json`, `litmus-packages/configuration-signatures/gated-trait-member.reject.json`, `litmus-packages/configuration-signatures/gated-literal-field.reject.json`, `litmus-packages/code-organization/cfg-structural.accept.json` |
| `mod.use.unused` | `litmus-packages/unused-imports/used.accept.json`, `litmus-packages/unused-imports/re-export.accept.json`, `litmus-packages/unused-imports/gated-with-its-use.accept.json`, `litmus-packages/unused-imports/unused.reject.json`, `litmus-packages/unused-imports/unused-entry.reject.json`, `litmus-packages/unused-imports/used-only-in-tests.reject.json`, `litmus-packages/unused-imports/unused-trait.reject.json` |

`mod.names.collision`, `mod.names.lookup` and `mod.vis.local` each lose
only the sentence that deferred to the old `mod.use.glob`. With globs gone,
a cycle of named re-exports is the only import cycle, and
`named-reexport-cycle.reject.json` records that it stays an error.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A type, a trait and a function each have one signature in every configuration in which they exist (C1′). Trait methods still need the trait in scope by a named or anonymous import (`mod.method.outside`); there is no way left to bring every trait of a module into scope at once. |
| Contracts, logic and proofs | A contract is the same in every configuration. U2 reports a `needs` entry no proof or use in the body refers to. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | A module's bindings are determined by its own declarations and the leaves of its own use trees. The import index needs no fixpoint. An unqualified name depends on the current module, the primitive types and the prelude table, and on no other module's contents. Package metadata no longer records glob candidates or ambiguity. The module spec RFC under review can treat imports in a `spec mod` and an `impl mod` as plain lists of names. With C1′, two configurations that both contain a declaration agree on its signature, so its dependents can be shared between them once items are keyed by what they read. With U1, the recorded import edges are exactly the ones the code uses. |
| C interoperability | None. `use "header.h" { .. }` already lists its names (`mod.use.c`). |
| Diagnostics | Three new errors (a glob, a gate inside a signature, an unused import) and three warnings (U2). The old errors for glob ambiguity and self globs go. |
| Trust model and Lean model | No trust change. The Lean organization model loses its glob cases. |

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

- **C1′: keep gated fields and parameters.** Signatures differ per
  configuration and so does everything that depends on them. Rust allows
  this, and a `cargo test` after a `cargo build` rechecks the crate.
- **C1′: gate only what is private.** A private gated field still changes
  the type's layout and model, which dependents read.
- **U1 as a warning.** Rust's choice. The edge stays in the build until
  someone acts on the warning. Go and Zig make it an error.
- **U2 as errors.** Zig's choice for locals. Code under construction then
  does not build; the owner chose warnings.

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
- **Go** rejects unused imports and unused local variables. Its build
  constraints apply to whole files, so no declaration has a signature
  that depends on them: C1′ is a weaker form of the same property.
- **Zig** rejects unused locals and parameters unless discarded with
  `_ = x`.
- **Rust** warns on unused imports, parameters and locals, with the `_`
  prefix convention U2 takes; `#[cfg]` may gate fields, variants and
  parameters.
- **Python** has `from m import *`, discouraged by PEP 8 for cost 6.

## Unresolved questions

The decisions are in `issues/compile-time-language.md`. G1, C1′, U1 and
U2 were chosen by the owner in December 2026 as RFC 0014 stated them. What
this RFC adds or changes in them is listed there as recommendations
awaiting the owner: G2 to G4, C1′'s literal and pattern fields, and U2's
named facts. Each blocks only the build below.

Implementation sequence, once accepted. Each step is its own build pull
request and is measured with `cargo xtask bench --record` before and
after.

1. Design: record acceptance and the changelog entry; delete `*` from
   `use-tree` in chapter 30 on the branch that carries it; delete the
   unused imports from the examples listed in section 5.
2. G1. Lean organization model: remove glob cases; named re-export cycles
   stay. Parser: no `*` node, the error and recovery. Resolver: named
   imports resolved by following paths, per module, with no rounds; the
   error's suggested import. Glob tests removed.
3. U1. Resolver: a used bit per import leaf; the error with its edit.
4. C1′. Parser or selection: the error at a gate inside a signature.
   Then `issues/configuration-in-every-key.md`, which is where the
   compile time is gained.
5. U2. The three warnings, after the elaborator records which `needs`
   entries each proof used.

Verification: each rejected example fails with its error and for no other
reason, each accepted one passes, the differential test of the
organization model agrees, resolution of named imports is within 1.5
times qualified paths on the spike's package, and a test build after a
build recomputes only test items and items that look up test-only names.

Not yet done for this draft: the adversarial review in a fresh session.
