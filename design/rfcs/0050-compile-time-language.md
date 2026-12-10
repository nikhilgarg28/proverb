# RFC 0050: Language changes for compile time

- **Status:** accepted
- **Issue:** issues/compile-time-language.md
- **Supersedes:** none

## Summary

Four changes that make the compiler do less work, each at the cost of a
little more source text. They are the items of draft RFC 0014 (pull
request #95, never merged) that are still live, rewritten against the
language as it stands. The owner chose G1, C1′ and U2 on 2026-12-05 and
2026-12-06, and reviewed this RFC's versions of all four on 2026-12-10.

- **G1. No glob imports.** `use path::*` is removed, for a module's
  contents, an enum's variants, an entry of a brace list and `pub use`.
  Every name an import binds is written in it. No exception: the prelude
  is a fixed table of names and stays, and tests name or qualify what they
  use.
- **C1′. Nothing inside a signature is gated by configuration.** `cfg`
  decides whether a declaration exists, never what its parameters, fields,
  variants, type elements or trait members are.
- **U1. An unused import is warned about.** A re-export counts as used.
- **U2. Unused parameters, `needs` entries and local names are warned
  about**, unless the name begins with `_`.

G1 changes `mod.use.glob`, which RFC 0006 (accepted) introduced: the rule
keeps its identifier and now rejects what it used to define. It removes
the sentences of `mod.names.collision`, `mod.names.lookup` and
`mod.vis.local` that deferred to it, and states in `mod.use.forms` that
enum variants are imported by name and type members are not. C1′ changes `cfg.placement`, also from
RFC 0006. U1 and U2 add no rule: they are requirements on the compiler's
warnings. Six decided package examples of RFC 0006 change outcome or
program; they are listed under
[Examples that change](#5-examples-that-change).

RFC 0014's other half, proof search (H1 to H9), is not here. The owner's
later decisions and RFCs 0036 and 0047 replaced it; see
[What is not carried over](#6-what-is-not-carried-over-from-rfc-0014).

The owner accepted this RFC on 2026-12-10. Nothing here is implemented. The compiler still accepts globs and gated
fields and reports no unused name. The package examples are paper
examples and have not been run.

This RFC is written against `main`. It mentions constructs that are
accepted but live on branches not yet merged: `#[when(p, ..)]`, which RFC
0028 substitutes for `cfg_attr`; the grammar of chapter 30, also RFC 0028;
names for facts (`if h: c`, `h: pat =>`, loop names, operand names) from
RFCs 0029, 0039, 0040 and 0042; and the linear procedure of RFC 0047. The
spec patches here use `main`'s spelling. Where the RFC says `when`, read
`cfg_attr` until RFC 0028 merges; U2's list of named facts applies as each
of those forms reaches `main`. Nothing here needs them merged first.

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
   (`spikes/name-lookup-costs/`, measured at compiler commit `ba86377`; 50 library modules of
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
   named imports, the set of names a module binds is a function of its own
   text, and an edit to another module affects it only through a name it
   wrote. (A named import still takes every binding of that name across
   the type and value namespaces, `mod.use.namespaces`, so adding a value
   `Point` beside a type `Point` is still seen by an importer of `Point`.)
4. **Per-declaration work.** `design/performance.md` makes the item the
   unit of parallel work. Without globs, the names in scope for an item
   are known after parsing its own module, so resolution of a module needs
   no other module's import table to be complete.
5. **A silent change of meaning.** With `use Color::*`, deleting the
   variant `Red` turns the match arm `Red => ..` into a binding that
   matches everything (`mod.names.pattern`). With `use Color::Red` the
   import fails instead. Named imports have the opposite hazard, which
   [Variants in patterns](#variants-in-patterns) addresses.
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
> with or without a visibility modifier, and whatever the path names.
> Every name an import or a re-export binds is written in that import, as
> its last path segment, as `self` in a brace list, or as its alias.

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
- **Generated code.** If macros (RFC 0016, under review) come to emit
  imports, they emit named ones: generated source obeys the rules of
  written source.

#### Variants by name

Only `mod.use.glob` said that an enum's variants can be imported, and it
is about to stop saying it. `mod.use.forms` gains: "An enum is a path
prefix for its variants: `use a::Color::{Red, Green};` imports two
variants by name." The compiler already resolves such imports
(`Def::Variant` in `imports.rs`), and the prelude already binds `Some`,
`None`, `Ok` and `Err` this way. The old rule also said that trait
associated items and other type members are not glob targets; the
same sentence moves to `mod.use.forms` for named imports, which is what
the compiler does (`use a::Thing::new;` does not resolve). This is
decision G3 of the issue.

#### Variants in patterns

Under `mod.names.pattern` a bare name in a pattern matches a variant only
if the variant is in scope, and otherwise binds a new name. With a glob,
every variant was in scope. With named imports, a variant left out of the
import list, or added to the enum later, makes `Blue => ..` a binding
that matches everything, silently.

This RFC does not change `mod.names.pattern`. The owner set that question
aside on 2026-12-05 (`issues/pattern-names-always-bind.md`, carried to
`main` with this RFC). It asks for a warning instead, of the same kind as
U2: a bare pattern name that binds, and that is also the name of a variant
of the scrutinee's enum, is warned about, with the two repairs (import the
variant or write `Color::Blue`; or rename the binding). The type checker
has both facts when it checks the pattern. This is decision G5.

#### The grammar

Chapter 30 (RFC 0028, accepted, not yet on `main`) has:

```
use-tree    = `::`? (part `::`)* ( part (`as` (name | `_`))?
                                 | `*` | `{` list(use-tree) `}` )
```

The production is unchanged. The parser goes on parsing `*` into the
syntax tree, and resolution reports this rule's error, because the error's
help needs to know what the path names. The grammar chapter gains a note
at `use-tree` that the `*` alternative is always rejected by
`mod.use.glob`, added in the pull request that records acceptance on the
branch that carries the chapter. The examples are therefore not parser
rejections and carry no `"stage": "syntax"`.

#### The error

Diagnostics are specified by `design/diagnostics.md`, not here. What the
build must deliver, under that record's "one cause, one error" and "what
to do":

```
error: glob imports are not supported
  --> src/lib.prvb:1:20
  |
1 | use crate::shapes::*;
  |                    ^ every imported name is written out
  |
  = help: this module uses `Circle` and `unit` from `crate::shapes`:
          use crate::shapes::{Circle, unit};
  = help: or import the module, `use crate::shapes;`, and write `shapes::Circle`
```

- One error, at the `*`, for every glob, whatever its path names.
- When the path resolves to a module or an enum, the compiler looks up
  the names this module uses and does not otherwise find, among that
  target's accessible bindings, and offers the named import as an edit a
  tool can apply. Those names produce no "not found" errors of their own.
  This lookup happens only after the error, in one module's table; it is
  not the glob machinery and involves no fixpoint.
- When the path does not resolve, that is a second mistake and is
  reported as its own error; the glob error then has only the general
  help.
- A new code and its page under `diagnostics/` come with the build.

This is decision G4.

#### What the compiler can then drop

Not part of the language, but the point of the change:

- the rounds in `ImportIndex::build`: each named import is resolved by
  following its path. A cycle of named re-exports with nothing behind it
  has no target, which `mod.vis.local` and `mod.use.namespaces` already
  make an error;
- glob candidate sets, same-identity merging, use-site ambiguity and the
  ambiguity carried in package metadata for downstream crates;
- the glob cases of the Lean organization model
  (`lean/Reference/Organization/`) and the differential tests that
  compare glob cycles with `rustc`.

`issues/import-index-without-rounds.md` states the target on the spike's
package. The build restates it on a benchmark under `perf/`, since
nothing outside `spikes/` may depend on a spike: resolution with named imports within 1.5 times resolution with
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
> modules and items, including the declarations of a C import; impl
> members; statements; and expression positions, including list elements,
> the corresponding struct field, pattern field and match-arm positions,
> and a closure's parameters. Removing a list element removes its
> separator. The selected source must form a valid program in that
> position. There is no arbitrary token substitution and no cfg on an
> individual needs/gives clause. Inside a declaration, nothing but an impl
> member and the contents of a body is gated, whether cfg is written
> there or supplied through cfg.helpers: not a parameter or generic
> parameter of a declaration, a field, a variant, a trait member, an
> element of a type or an entry of a use tree. A declaration that is
> selected is therefore the one written; configuration decides only
> whether it is selected. A gated module gates its descendants.

What is written instead: a per-configuration field becomes two gated
structs, built by a literal with a gated field or by two gated
functions; a per-configuration
parameter becomes two gated functions; a per-configuration variant becomes
two gated enums, or a variant that is always there.

Changes from RFC 0014's text, for the language as it is now:

- **Supplied gates.** `#[when(p, cfg(q))]` (`cfg_attr` on `main`)
  supplies a `cfg`, so the rule covers a gate "supplied through
  cfg.helpers".
- **Type elements.** The parser accepts an attribute on an element of a
  tuple type, so `type T = (u32, #[cfg(x)] u8);` would be a gated field
  under another spelling. The rule names it.
- **Use-tree entries.** One entry of a brace list is not gated; the whole
  import is. This was already so and is now stated.
- **Trait members.** A trait's members are its signature, so none is
  gated. Any impl member may be: an inherent one is an item, and a trait
  impl must still match its trait in each configuration, which the
  existing impl check decides.
- **Contract clauses.** RFC 0014 listed a bound and a `needs` or `gives`
  entry among the things not gated. The grammar has no attribute position
  there, so they are syntax errors already; the rule keeps the existing
  sentence about a whole clause and its decided example
  (`cfg-placement.reject.json`).

Kept from the current rule, where an earlier draft of this RFC removed
them: `cfg` on a field of a struct literal and of a pattern. They are
expression positions inside a body, they change no signature, and they
are how a struct declared twice under opposite gates is built in one
function (`gated-literal-field.accept.json`).

What C1′ does and does not give. A declaration that is selected has the
text written, so two configurations that both select it agree on its
parameters, fields, variants and members. They can still differ in what
that text refers to: a gated alias it names, or whether an impl exists
for it, including a class such as `Copy` supplied by
`#[when(p, derive(Copy))]`. Those are differences in whether another
declaration exists, which an item's recorded lookups see
(`issues/configuration-in-every-key.md`). Sharing checked work between
configurations needs both: this rule, so that a declaration's own text
does not vary, and keys by what each item read, so that a varying
neighbour invalidates only the items that looked at it.

Two consequences. With no gated variants, a `match` over an enum is
exhaustive in every configuration that selects the enum, or in none. And
the `spec mod` design under review restates signatures: under this rule a
restated signature is one text, not one per configuration.

The grammar keeps `attr*` at parameters, generic parameters, fields,
variants and type elements (chapter 30), because an attribute other than
`cfg` may be valid there under a later RFC. Today no attribute of the
closed set is, so the error is always this one. Its text says what was
gated: "configuration cannot change a signature", with the position and
the repair (gate the whole declaration).

The stronger rule C2, one public surface in every configuration, stays
deferred as the owner chose on 2026-12-06.

### 3. An unused import warns (U1)

A warning for each entry of an import that nothing in the import's scope
uses:

```
use crate::math::add;       // warning if nothing in this module uses `add`
pub use crate::math::sub;   // no warning: a re-export
use crate::math::{mul, neg}; // each entry is judged on its own
```

- A use is a path or a name that resolves through the binding, in a body,
  a signature, a contract, a proof or another import (`use a::b; use
  b::c;`).
- An import of a trait, named or anonymous, is also used when a method
  call resolves through that trait (`mod.method.outside`).
- An import with a visibility modifier is a re-export and counts as used.
- Configuration is applied first (`cfg.selection`), so an import that only
  test code uses is reported in a build without tests. The compiler does
  not resolve unselected code and so cannot tell this case from an import
  nothing uses; the repair there is the programmer's, a `#[cfg(test)]` on
  the import.

With G1 every import is a list of entries, so "unused" is a property of
one entry. The warning names the entry and offers its deletion as an edit
a tool can apply.

RFC 0014 made this an error, as Go and Zig do. On 2026-12-10 the owner
chose a warning. The compile time at stake is small: an unused import
costs one resolved path and one edge in the module's recorded lookups. An
error would stop a build whenever code is commented out, and would force a
gate on every import that only tests use. As a warning it is the same kind
of diagnostic as U2 and is specified the same way
([Warnings](#warnings)).

The cost to the compiler is one bit per import leaf, set during
resolution, which resolves every name anyway. The check is per module and
needs no other module.

Not covered: an unused `mod` declaration, an unused dependency in a
manifest, and an unused private item. Each is a different question.

### 4. Unused parameters, `needs` entries and local names warn (U2)

A warning, unless the name begins with `_`, for:

- a parameter that neither the declaration's signature and contract nor
  its body uses;
- a local name the body does not use: a `let`, a pattern binding, a
  closure parameter, and a name given to a fact (`if h: c`, `h: pat =>`,
  `h: let ..`, a loop's names under RFC 0040, an operand name under
  RFC 0042);
- an entry of `needs` that neither `gives` nor the body uses. A
  proposition entry is used when a proof written in the body names it or
  the proof the elaborator records for a hole refers to it. A permission
  entry is used when the body uses the permission, passes it on or
  returns it.

No warning for a declaration with no body (a trait member without a
default, a trusted import), nor for a parameter or a `needs` entry of a
trait impl member, since the trait fixes them. An unnamed `needs` entry is
silenced by naming it: `_h: @(..)`.

Whether a proposition entry is used can depend on which proof the search
finds, so this one warning can appear or disappear when the search
changes. That is acceptable for a warning and would not be for an error.

Changes from RFC 0014's text: named facts are local names like any other,
since every implicit fact can now be named; a use in the signature or the
contract counts; trait impl members are exempt; and the elaborator is
where holes are filled (the owner's decision of 2026-12-09), so it knows
which entries each recorded proof used without a second analysis.

A linear local that is never used is already an error, because it is not
consumed. This warning is about names whose values may be dropped.

#### Warnings

U1, U2 and the pattern warning of G5 are the first warnings about source
code; `design/diagnostics.md` speaks only of errors, and the compiler
warns today only about manifests. They decide nothing about what is
accepted, so they are not rules of the specification and have no examples
under `litmus/`. What this RFC requires of them:

- Each has a code, a page under `diagnostics/` and a test of its rendered
  text, as every diagnostic does.
- A warning does not change the exit status. A build option makes
  warnings fail the build, for continuous integration.
- A warning belongs to the item it is about and is stored with that
  item's result, so a build that reuses the result reports it again. A
  warning never disappears because nothing was recompiled.
- The only way to silence one is to fix it, or `_` where U2 allows it.
  There is no attribute that allows a warning.

These four points are decision W1.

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
| `cfg-structural.accept.json` | Accepted: an inactive field, literal field and statement disappear | Still accepted, with an inactive item and statement. The gated field is `gated-field.reject.json`; a gated literal field is `gated-literal-field.accept.json` |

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
- **Implementation findings.** Three issues are carried to `main` with
  this RFC because it refers to them:
  `issues/import-index-without-rounds.md`,
  `issues/configuration-in-every-key.md` and
  `issues/pattern-names-always-bind.md`. The spike
  `spikes/name-lookup-costs/` comes with them as the record of how the
  figures were measured; nothing depends on it. The others on pull request
  #95 (`trait-calls-core-check-cost`, `method-lookup-index`,
  `module-group-scheduling`) describe the compiler path that is being
  replaced and stay on that branch.
- `issues/code-organization-build.md` still lists "glob cycles" in its
  first phase. That is a dated plan for RFC 0006's build and is not
  rewritten; this RFC's sequence replaces that part.

## Rules

| Rule | Examples |
|---|---|
| `mod.use.glob` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/glob-imports.reject.json`, `litmus-packages/code-organization/glob-reexports.reject.json`, `litmus-packages/code-organization/glob-variants.reject.json`, `litmus-packages/code-organization/glob-nested.reject.json`, `litmus-packages/code-organization/glob-unused.reject.json`, `litmus-packages/code-organization/glob-self.reject.json` |
| `mod.use.forms` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/import-type-member.reject.json`, `litmus-packages/code-organization/glob-nested.reject.json` |
| `mod.names.lookup` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/parent-path.accept.json`, `litmus-packages/code-organization/parent-path.reject.json` |
| `mod.names.collision` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json` |
| `mod.vis.local` | `litmus-packages/code-organization/named-for-glob.accept.json`, `litmus-packages/code-organization/named-reexport-cycle.reject.json` |
| `cfg.placement` | `litmus-packages/configuration-signatures/whole-items.accept.json`, `litmus-packages/configuration-signatures/gated-types.accept.json`, `litmus-packages/configuration-signatures/gated-literal-field.accept.json`, `litmus-packages/configuration-signatures/gated-parameter.reject.json`, `litmus-packages/configuration-signatures/gated-generic-parameter.reject.json`, `litmus-packages/configuration-signatures/gated-field.reject.json`, `litmus-packages/configuration-signatures/gated-variant.reject.json`, `litmus-packages/configuration-signatures/gated-trait-member.reject.json`, `litmus-packages/configuration-signatures/gated-type-element.reject.json`, `litmus-packages/configuration-signatures/supplied-gate.reject.json`, `litmus-packages/code-organization/cfg-structural.accept.json`, `litmus-packages/code-organization/cfg-placement.accept.json`, `litmus-packages/code-organization/cfg-unopened.accept.json`, `litmus-packages/code-organization/cfg-placement.reject.json` |

`mod.names.collision`, `mod.names.lookup` and `mod.vis.local` each lose
only the sentence that deferred to the old `mod.use.glob`. With globs gone,
a cycle of named re-exports is the only import cycle, and
`named-reexport-cycle.reject.json` records that it stays an error: neither
import has a target, which is today's "cannot resolve" error.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A type, a trait and a function each have one written signature in every configuration that selects them (C1′); what the signature refers to can still differ. Trait methods still need the trait in scope by a named or anonymous import (`mod.method.outside`); there is no way left to bring every trait of a module into scope at once. |
| Contracts, logic and proofs | A contract is the same in every configuration. U2 reports a `needs` entry no proof or use in the body refers to. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | A module's bindings are determined by its own declarations and the leaves of its own use trees. The import index needs no fixpoint. Which names are in scope depends on the current module, the primitive types and the prelude table, and on no other module's contents. Package metadata no longer records glob candidates or ambiguity. The module spec RFC under review can treat imports in a `spec mod` and an `impl mod` as plain lists of names. With C1′, two configurations that both select a declaration agree on its text, so its dependents can be shared between them once items are keyed by what they read. U1 points at import edges the code does not use. |
| C interoperability | None. `use "header.h" { .. }` already lists its names (`mod.use.c`). |
| Diagnostics | Two new errors (a glob, a gate inside a signature) and five warnings (U1, three for U2, the pattern name of G5), the first warnings about source code. The old errors for glob ambiguity and self globs go. |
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
- **U1 as an error.** RFC 0014's choice, and Go's and Zig's. Every
  recorded import edge is then one the code uses. It stops a build when
  code is commented out and needs a gate on every test-only import. The
  owner chose a warning on 2026-12-10.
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

The decisions are in `issues/compile-time-language.md`. The owner chose
G1, C1′ and U2 in December 2026 as RFC 0014 stated them, U1 as a warning
on 2026-12-10, and approved this RFC's changes to C1′ the same day. The
review of 2026-12-10 reversed C1′a (literal and pattern fields stay
gateable) and added C1′b, G5 (the pattern warning) and W1 (what a source
warning is); the owner accepted the RFC with those changes, and with G2
to G4 and U2a as drafted, on 2026-12-10. No question is left open. W1's
four points stay in this RFC.

Implementation sequence, once accepted. Each step is its own build pull
request and is measured with `cargo xtask bench --record` before and
after.

1. Design: record acceptance and the changelog entry; add the note at
   `use-tree` in chapter 30 on the branch that carries it.
2. G1. Lean organization model: remove glob cases; named re-export cycles
   stay. Resolver: named imports resolved by following paths, per module,
   with no rounds; the glob error and its suggested import. Glob tests
   removed.
3. U1. Resolver: a used bit per import leaf; the warning with its edit.
4. C1′. Parser or selection: the error at a gate inside a signature.
   Then `issues/configuration-in-every-key.md`, which is where the
   compile time is gained.
5. U2 and G5. The warnings, after the elaborator records which `needs`
   entries each proof used.

Verification: each rejected example fails with its error and for no other
reason, each accepted one passes, the differential test of the
organization model agrees, resolution of named imports is within 1.5
times qualified paths on a benchmark under `perf/`, and a test build after a
build recomputes only test items and items that look up test-only names.

A fresh session reviewed this RFC adversarially on 2026-12-10 and
reported nineteen findings, one blocking (an accepted example that broke
`mod.vis.local`). All were fixed or answered in the text; the issue's log
lists what changed. The review ran today's compiler on the examples as a
sanity check; that is not a run under the proposed rules.
