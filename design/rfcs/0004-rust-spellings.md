# RFC 0004: Rust's spellings

- **Status:** accepted
- **Issue:** issues/rust-spellings-choices.md
- **Supersedes:** none

## Summary

Three constructs of Proverb are Rust's constructs under other words. This
RFC gives them Rust's words.

1. `interface` becomes `trait`.
2. `import` becomes `use`, the C import included. `import` and `export`
   are reserved for a later use with code that is not Proverb.
3. A class is written `#[derive(Copy)]` on the type, and no longer after a
   colon. The compiler derives `Copy`, `Logical` and `!Discard` itself.

Nothing changes in what any program means. Every change is one of
spelling, and each has a mechanical translation.

It changes accepted rules: `gen.interface`, `mod.import`, `mod.import.c`
and `types.class.syntax`, the keyword in every rule and example that uses
one, and 27 rule ids. Rule ids are described as permanent; this RFC
renames them while the language is before its first alpha, and says so.
Accepting it authorizes the rewrite of the specification, the standard
library, the examples and the litmus programs, and the build work in the
parser, in name resolution and type checking, and in the Lean references
for those two stages.

Nothing here has been run beyond the parser. The thirteen examples parse
with `proverb parse`. Four of them are rejections of the old spellings,
written in those spellings because the parser does not yet accept `trait`
or `use`.

## Motivation

A reader who knows Rust meets this in Proverb.

```
import std::cmp::{Ord};

interface Shape {
    fn area(&self) -> u32;
}

struct Point: Copy { x: i32, y: i32 }
```

Each line is a construct Rust has, and each is spelled differently. The
difference tells the reader nothing: an interface here is a trait with
laws added, an import is a `use` without re-exports, and `: Copy` is a
derive. The rest of the surface is Rust's: `fn`, `struct`, `enum`,
`impl .. for`, `match`, `&mut`, `pub`. The parser already knows the
reader will reach for the other words, and answers `trait` with "`trait`
is Rust's word; Proverb's is `interface`".

A different word is worth its cost where the construct differs enough
that the familiar word would mislead. None of these three does.

## Design

### `trait`

`trait Name: Super { .. }` declares what `interface` declares today
(`gen.trait`). Members, laws, default methods, associated types, bounds
and `impl Trait for Type` are unchanged. The prose of the specification
says "trait" wherever it says "interface", including the design rule that
the language is aware of traits and never of library types.

### `use`

`use` takes every form `import` has (`mod.use`).

| Today | Proposed |
|---|---|
| `import a::b::c;` | `use a::b::c;` |
| `import a::b::c as n;` | `use a::b::c as n;` |
| `import a::b::{X, Y as Z};` | `use a::b::{X, Y as Z};` |
| `import "header.h" { .. }` | `use "header.h" { .. }` |

What a `use` does is what an import does now, which is less than Rust's
`use` in two ways that the word does not change. There are no re-exports,
so `pub use` is an error (`mod.vis.local`), and a `use` applies to the
file it is written in (`mod.import.file`). Both get a diagnostic of their
own, since a Rust reader will try them.

The C import is written with `use` for now (`mod.use.c`). The owner
intends `import` and `export` to come back later as the way to deal with
code that is not Proverb, and the C import would move with them. So that
the later change breaks no program, both words are reserved now
(`mod.use.reserved`). `import` is reserved today; `export` is not.

### Classes in `#[derive(..)]`

A class moves from after the type's parameters to an attribute before the
type (`types.class.derive`).

| Today | Proposed |
|---|---|
| `struct Ref<k: Lifetime, T>: Copy { .. }` | `#[derive(Copy)] struct Ref<k: Lifetime, T> { .. }` |
| `struct GraphId: Logical { .. }` | `#[derive(Logical)] struct GraphId { .. }` |
| `struct Lent<k: Lifetime, B>: !Discard { .. }` | `#[derive(!Discard)] struct Lent<k: Lifetime, B> { .. }` |

A class may share a list with derived traits:
`#[derive(Copy, PartialEq)]`. The parser accepts all of these today.

What each class requires is unchanged: every field of a `Copy` type is
`Copy` and none is a permission, every field of a `Logical` type is
logical, and `!Discard` makes a type linear. `!Discard` is still written
only in a type's declaration and is still not a bound; `T: ?Discard` on a
type parameter is untouched.

The three classes are derived by the compiler
(`types.class.derive.compiler`). None has a member, so there is nothing
for a library `derive impl` to supply, and the compiler must know each of
them in any case: `Copy` decides whether a use moves, `Logical` whether a
value exists at run time, and `!Discard` whether a value may be dropped.
An ordinary derived trait still follows from the type's shape through a
library `derive impl` (`gen.derive.impl`). No implementation of a class is
written by hand, so `impl Copy for Point { }` is an error, where Rust
allows it.

`#[derive(Copy)]` does not ask for `Clone` beside it, as Rust's does.

### Rule ids

Twenty-seven rule ids carry `interface` or `import`, or name the colon
form. They are renamed, and the proposed chapter lists each beside its
new id. The eleven `trust.import` rules keep theirs: they are about
importing C declarations, and that word is meant to return.

Ids are cited by every example, issue and RFC, so the rename is done in
one step with the rewrite, by a script that the build pull request keeps
with its record. `design/rfcs/legacy-rules.txt` takes the new ids.
`AGENTS.md` says identifiers are permanent; that sentence changes to say
that an RFC may rename ids until the first alpha, listing each old id
beside its new one.

### Where a class is read

Moving a class is not only a change to the parser. A class is read today
from the bounds after a declaration's parameters, in four places:

| Stage | Rust | Lean reference |
|---|---|---|
| Name resolution: is `g: X` a logical parameter of type `X` or a bound? | `resolve::generic_type` | `Reference.Resolve` |
| Type checking: is the type `Copy`, `Logical`, linear? | `types::declared_class` | `Reference.Types.hasClass` |

The parser keeps `#[..]` as attribute tokens and gives them no meaning. A
build that changed only the parser would accept the new spelling and read
no class from it: every such type would become move-only, droppable and
a runtime type. Moves, the namespace of a generic parameter, erasure and
the obligations of linear values would all change, with no error.

So the parser gives a declaration's `#[derive(..)]` list the node the
four readers already read a class from, the declaration's bounds, with
each name a bound and `!` kept before `Discard`. The readers are
unchanged, in Rust and in Lean, and nothing after them sees a difference.
A class written after a type's parameters is the error of
`types.class.derive`, and is not read.

A declaration has one derive list. The readers look at the first, so a
second would be read by none of them; the parser rejects it.

*Amended at landing, 2026-12-02.* As accepted, this section had each
implementation gain one function that reads the classes from the
attribute, and the readers call it. Giving the attribute the node they
read has the same effect without touching the readers, and was built
instead. The rule that a declaration has one derive list was added to
`types.class.derive` at the same time.

*Also at landing:* RFC 0002, merged in the meantime, added the rule
`ops.try.interface`. It is renamed `ops.try.trait` with the others,
which makes twenty-seven.

### Order of work

1. A build pull request adds fixtures that expect a syntax error
   ([syntax-reject-fixtures](../../issues/syntax-reject-fixtures.md)).
   Without it the rejections of the old spellings cannot remain examples
   once the parser rejects them.
2. A design pull request rewrites the specification, the standard
   library, the examples, the litmus programs and the fixtures, and
   renames the ids. It changes about 135 files: 66 trait declarations, 96
   imports and 47 classes after a colon, by a count of lines that begin
   so. The script skips every fixture marked as a syntax rejection, so the
   intended uses of `interface`, `import` and a class after a colon
   survive. It adds, beside each of those, the accepted example that
   differs only in the spelling.
3. A build pull request changes the parser and its diagnostics for the old
   words, the function above in Rust and in Lean with its four readers,
   and the recorded results.

Steps 2 and 3 land together. The guard keeps design and build changes in
separate pull requests, and between a rewrite and a parser change the
litmus programs would not parse; the owner allows the two as one landing,
as an exception made when they land. Step 1 is separate and is needed in
the final state.

What step 3 must show, since "no program changes meaning" is a claim
about it:

- Rust and Lean agree on resolution and on typing for every litmus
  program, as the comparison in continuous integration already requires.
- For every litmus program, what elaboration and the core checker make of
  it is what they made of it before the rewrite. The recorded results
  under `compiler/crates/elab/tests` are that comparison.
- Three behaviours are tested by programs that fail if a class is not
  read, each with its neighbour on the other side: a value of a type that
  derives `Copy` is used twice; a value of a type that derives `!Discard`
  is rejected when dropped; a type that derives `Logical` is read as the
  type of a logical parameter. They are the six examples of
  `types.class.derive.compiler` below.

Parsing is checked by property tests and has no Lean reference
(`design/lean-references.md`), so the keywords change in the parser and
its tests only.

## Rules

The rules were proposed in a chapter of their own, and with the rewrite
they are in the chapters they belong to: `spec/02-types.md`,
`spec/07-generics.md` and `spec/16-modules.md`.

| Rule | Examples |
|---|---|
| `gen.trait` | `litmus-packages/rust-spellings/trait-keyword.accept.json`, `litmus-packages/rust-spellings/interface-keyword.reject.json` |
| `mod.use` | `litmus-packages/rust-spellings/use-keyword.accept.json`, `litmus-packages/rust-spellings/import-keyword.reject.json` |
| `mod.use.c` | `litmus-packages/rust-spellings/use-c-keyword.accept.json`, `litmus-packages/rust-spellings/import-c-keyword.reject.json` |
| `mod.use.reserved` | `litmus-packages/rust-spellings/export-as-name.reject.json` |
| `types.class.derive` | `litmus-packages/rust-spellings/derive-classes.accept.json`, `litmus-packages/rust-spellings/class-in-derive.accept.json`, `litmus-packages/rust-spellings/class-after-colon.reject.json` |
| `types.class.derive.compiler` | `litmus-packages/rust-spellings/derive-classes.accept.json`, `litmus-packages/rust-spellings/class-implemented.reject.json`, `litmus-packages/rust-spellings/derived-copy-used-twice.accept.json`, `litmus-packages/rust-spellings/no-class-used-twice.reject.json`, `litmus-packages/rust-spellings/derived-linear-consumed.accept.json`, `litmus-packages/rust-spellings/derived-linear-unused.reject.json`, `litmus-packages/rust-spellings/derived-logical-parameter.accept.json`, `litmus-packages/rust-spellings/runtime-type-as-parameter.reject.json` |

The four rejections of an old spelling are rejected by the parser. Each is
marked as a syntax rejection, which the repository check enforces: the
source must fail to parse with the error given. The rewrite leaves them
as they are, and each has an accepted neighbour that differs only in the
spelling. `mod.use.reserved` has no accepted side because it only
forbids.

Every decided example that declares a trait, imports, or declares a class
changes its spelling on acceptance and keeps its verdict. Those are
expectation changes in the guard's sense, and there are too many to list
here; the rewrite's pull request lists them by its diff.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `interface` is `trait`. Classes are declared in `#[derive(..)]` |
| Contracts, logic and proofs | None |
| Ownership and permissions | None. `!Discard` and `?Discard` mean what they meant |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | `import` is `use`. No change to what is imported or to visibility |
| C interoperability | The C import is `use "header.h" { .. }` for now |
| Diagnostics | The errors for Rust's words turn round: `interface`, `import` and a class after a colon each get an error that names the new form. New errors for `pub use` and for `impl Copy` |
| Trust model and Lean model | No trust changes. The Lean references for name resolution and type checking read a class from the derive list, as the Rust stages do. There is no Lean reference for parsing |
| Open pull requests | Each open design pull request uses the old words and ids. Whichever lands second is rewritten by the same script |

## Alternatives

- **Keep the words.** Nothing to do. Every Rust reader learns three
  translations that carry no meaning.
- **Rename and keep the rule ids.** Ids stay stable, and `gen.interface`
  then names a construct that the language no longer calls an interface.
  The owner chose to rename while the cost is low.
- **`use` for modules and `import` for C now.** The C import would not
  change twice. It anticipates the later design of `import` and `export`
  before that design exists.
- **Classes as ordinary derived traits.** `Copy` could go through the
  shape with a library `derive impl`. The compiler would still have to
  know it by name, and `Logical` and `!Discard` cannot be expressed that
  way at all.
- **A spelling of its own for linear types**, as `#[linear]`. It reads
  better than deriving an absence. It adds a second place where a class is
  written and a second name for `!Discard`.

## Prior art

Rust is the source of all three spellings. Its `#[derive(Copy)]` is a
macro that writes `impl Copy`; here the compiler derives the class and no
implementation exists. Rust has no linear types; its nearest form for the
absence of a marker is the negative implementation `impl !Send for T`,
which is unstable.

## Unresolved questions

None is left. The owner accepted the RFC on 2026-12-02 with each choice of
[rust-spellings-choices](../../issues/rust-spellings-choices.md) as
recommended, and with the landing as below.

| # | Choice | Decided |
|---|---|---|
| S1 | How `!Discard` is written | `#[derive(!Discard)]` |
| S2 | Which classes the compiler derives | `Copy`, `Logical` and `!Discard` |
| S3 | Whether `import` and `export` are reserved now | Yes |
| S4 | What becomes of the word `interface` | Reserved, with an error that names `trait` |
| S5 | Whether the `trust.import` ids change | No |
| S6 | The rule about renaming ids from now on | Allowed by RFC until the first alpha |
| S7 | When it lands | Later, the rewrite and the implementation together, with an exception to the guard at that landing |
| S8 | How a fixture says it expects a syntax error | A field of the fixture, checked by the repository tool |

Acceptance criteria: the specification, library, examples and litmus
programs contain no `interface` declaration, no `import` and no class
after a colon, except in a fixture that expects the syntax error for it;
each such fixture has an accepted neighbour that differs only in the
spelling; every decided example keeps its verdict; what elaboration and
the core checker record for each litmus program is unchanged; the
repository check passes with the renamed ids.

Limits of what has been verified:

- At landing every example was run through the compiler. The four
  rejections of an old spelling and `export` as a name are rejected by the
  parser with the errors given, `class-implemented` by the type checker
  (P0223), and the three behaviours of `types.class.derive.compiler` by
  the core, each with its neighbour on the other side
  (`compiler/crates/testkit/tests/derived_classes.rs`). Several accepted
  examples stop in elaboration at constructs it does not translate yet,
  which is unrelated.
- At landing the Lean references were rebuilt and compared: name
  resolution on 417 programs and type checking on 418, with no
  disagreement.
- The counts of affected lines come from a search for lines that begin
  with the old forms. They undercount forms inside prose and overcount
  nothing known.
- The readers of a class were found by inspection of the four functions
  named. A fifth would read the same node, and the recorded results of
  every litmus program are unchanged.
- One review was made, on the owner's account, of the first draft; its
  four findings were answered. The text as accepted was not reviewed
  again.
