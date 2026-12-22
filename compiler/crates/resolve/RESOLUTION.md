# What name resolution does

The resolver implements chapter 16 and the accepted N1-N16 record in
[resolution-choices](../../../issues/resolution-choices.md). The driver supplies the selected
crate roots, dependency edges and module declarations. A file's position
on disk does not declare a module. Stage tests use `PackageSource::read_files`
with a fixture name and an explicit ordered list of inputs. A UI fixture
defaults to `main.prvb`. List any other selection in `sources.txt`, one
relative file per line. Prefix a nested member with the logical module
path and a space, as in `geo::point geo/coordinates.prvb`. Raw parser benchmarks may select a single file.

The output says, for every name used, what it refers to:

| | |
|---|---|
| a declaration of a module | a function, struct, enum, union, trait, type, constant, static, proposition or permission |
| a variant | of an enum or union, or a constructor of a proposition, named through its type |
| a module | in an import or as the first part of a path |
| a local | a name bound by a `let` or another pattern, or by a closure or a quantifier; a parameter; a generic parameter, an earlier field in a later field's type, a permission or proof named in a contract or by a call, a named result, an associated name of the trait or `impl` around it, a declaration inside a block, `self` |
| a name of `std` declared by rule | the primitive types, and the other names `mod.std.builtin` declares in `std::mem`, `std::marker` and `std::logical` |
| a name of `std` still to be written | provisional; see [The standard library](#the-standard-library) |
| a member | any later part of a path whose meaning depends on types: a field, a method, an associated item. Type checking finds it |

`proverb resolve --names <dir>` prints this for every name.

Resolution also records block-local function declaration nodes while visiting
their scopes. Type signature collection reuses this index, so it does not
walk every function body again to discover local declarations.

`cargo xtask lean-compare resolve` compares this with a second
implementation, written in Lean from chapter 16 and the choices below
(`lean/Reference/Resolve.lean`, `design/lean-references.md`), on the
litmus programs, the test cases of the stages and the examples of the
diagnostic pages: what every name refers to, and the errors of the codes
the reference covers. CI runs it.

## How a name is found

Lookup uses the required type or value namespace. Named-field structs,
modules and module aliases belong to the type namespace; functions,
constants, statics, ordinary and logical values belong to the value
namespace. Brace construction uses the type namespace. Generic argument
positions follow the target declaration's parameter kinds, including
logical indices and aliases. A wrong-kind nearest binding is not retried.

The first name of a path is looked for, in order:

1. the locals in scope, the innermost first;
2. what the file imports;
3. the declarations of the file's module that the file can see;
4. the primitive types;
5. the names of the prelude (`mod.prelude`), as the standard library
   declares them.

A later name of a path is a member of what the name before it refers to:
a declaration of a module, a variant of an enum, or a member for type
checking.

## What is checked

| Rule | Code |
|---|---|
| a name refers to something | P0100 |
| one module, one list of parameters or one pattern does not declare a name twice | P0101 |
| a declaration is used only where its visibility reaches (`mod.vis`) | P0102 |
| an import names a package and modules that exist (`mod.use`) | P0103 |
| an import does not introduce a name that is taken (`mod.use.clash`) | P0104 |
| a signature mentions only what is visible wherever it is (`mod.vis.signature`) | P0105 |
| a field is no more visible than its struct (`mod.vis.fields`) | P0106 |
| packages do not use each other (`mod.cycles`) | P0107 |
| a module is not used as a value or a type | P0108 |
| trait implementations preserve module coherence; ordinary implementations stay in the defining package, following aliases; primitive inherent implementations stay in `std::prim` | P0109 |
| no package but the standard library is named `std` (`mod.std`) | P0110 |
| a body to come, `{ .. }`, is written only in `std` (`mod.std.pending`) | P0111 |
| trait members inherit visibility, with no extra implementation members | P0112 |
| competing proposition/type qualification is explicitly unsupported pending an owner decision | P0114 |

Not checked here, because they need types: which method a call means
(`mod.method.own`, `mod.method.outside`, `mod.method.clash`), whether a
field named in an expression is visible (`mod.vis.fields` for uses), and
that there is at most one implementation of a trait for a type.

A declaration with a syntax error in it is resolved, but nothing is
reported inside it: a name there may be the parser's guess.

## Messages

A name that is not found is reported once in its file, at its first use,
with up to two more uses marked. The message points at a declaration of
that name that has gone out of scope, if there is one; otherwise it offers
to import a module that declares the name, if one does; otherwise it
suggests a name in scope one or two slips away (an edit, or two
neighbouring letters swapped), for names of four letters or more.
`Self` outside a trait or an implementation, and `self` outside a
method, are reported at each use.

## The standard library

Every package is resolved against the standard library (`mod.std`). The
compiler carries the source it was built with: `proverb-std` embeds every
file under `std/`, and `with_std` adds it to the packages given, unless
one of them is it (`proverb --std <dir>` gives another). It is parsed once
in a process and copied after that. A package of the program named `std`
is an error, and an import or path that begins with `std` names the
standard library whatever else is so named.

A name of `std` is one of three kinds:

| | |
|---|---|
| declared in its source | `Option` in `std::option`, `Drop` in `std::marker`: a declaration like any other |
| declared by rule (`mod.std.builtin`) | `BUILTIN` in `src/names.rs`: the primitive types in `std::prim`, `Ptr`, `size_of` and `align_of` in `std::mem`, and so on. No source can declare them |
| still to be written | `PLANNED` in `src/names.rs`: a name the design of the library places in a module whose source does not declare it yet, such as `PointsTo` in `std::mem`. Type checking knows nothing of it. An entry goes when the source declares the name |

The last two are found as members of their modules, so
`use std::mem::{PointsTo};` and `std::mem::size_of` work as for a
declaration. The prelude is `PRELUDE` in `src/names.rs`, the table of
`mod.prelude`; each of its names is found in its module once, when the
packages are read. `cargo xtask check` fails if the table differs from the
specification's, and a test fails if a name of the prelude is not found, or
if the source declares a name the compiler also knows with no declaration.
[issues/compiler-reads-std.md](../../../issues/compiler-reads-std.md)
tracks the names still to be written.

## Accepted binding behavior

- Declarations collide within a namespace only when some file sees both.
  Imports use the same visibility boundary and reject repeated identical
  bindings, including a visible declaration of the importing module.
- Direct imports select modules or declarations. Braces select only their
  entries, each with an optional alias. All visible namespaces of the
  target are imported. An alias after a whole list is rejected.
- Bare patterns match constants and payload-free variants. Statics and
  payload constructors without payload patterns are rejected; other names
  bind freshly. Each parameter list and pattern has unique names; generic
  parameter spellings are unique across the entire list.
- Named block declarations have whole-block scope; `let` begins after its
  initializer. Generic parameters see the whole list. Ordinary parameters,
  fields and named results see earlier entries. `needs` names reach later
  entries and the body; `gives` names reach only later `gives` entries.
- Exposed signatures check declaration dependencies and earlier fields.
  Ordinary methods default to file visibility. Trait members inherit
  trait visibility and implementations cannot add helper members.
- Aliases preserve source declaration identity for visibility, coherence
  and ordinary implementation ownership. File-private helpers receive
  distinct internal core names when a module contains duplicate spellings.

## Comparison and remaining boundaries

The independent Lean resolver compares bindings and P0100-P0112 (the codes
that exist), P0114 and P0115. Trust diagnostics also compare the exact byte
offsets of the site and its enclosing trust marker, when it has one. P0105, P0106, P0107 and P0109 are included rather than
filtered out. Multi-namespace import tokens compare both bindings. The
independent type reference also checks P0204 for fields and methods.
Top-level C header declarations are collected in the surrounding module.
Their contract expressions have no enclosing trusted source body.
These are executable comparisons, not a proof of source-to-core preservation.

[proposition-namespace-qualification](../../../issues/proposition-namespace-qualification.md)
records the remaining ambiguity for `P::Arm` when a proposition family and
a type share `P`. Unambiguous propositions retain their expression and
constructor uses. Missing manifest encoding and broader frontend/elaborator
unsupported constructs are recorded in
[name-binding-implementation](../../../issues/name-binding-implementation.md).
