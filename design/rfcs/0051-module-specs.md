# RFC 0051: Module specs

- **Status:** draft
- **Issue:** issues/module-specs.md
- **Supersedes:** none

## Summary

A module may be written in two blocks: `spec mod m`, which holds its
declarations, and `impl mod m`, which holds the bodies and hidden fields
the spec leaves open. The pair means exactly the regular module obtained
by merging the two. A person can review and freeze the spec while an agent
writes and rewrites the implementation, and the compiler checks that the
implementation restates each open signature without change.

This replaces the unaccepted proposal on
[PR #60](https://github.com/nikhilgarg28/proverb/pull/60)
("RFC 0007: inline module interfaces and checked implementations"), which
was never merged and whose number now belongs to generic declarations. The
owner and a review thread went through that proposal rule by rule on
2026-12-10. This RFC keeps its core and drops four of its parts: hidden
type members, hidden constants, trait associated constants and the
crate-wide instance rule. It changes no accepted rule's meaning for
modules written with plain `mod`.

Accepting it authorizes the nine rules of
[chapter 51](../../spec/51-proposed-module-specs.md) and the revisions
listed at the end of that chapter. It does not authorize module
parameters, several implementations of one spec in one build, or pairing
across parents.

Nothing has been run. The examples are paper examples, marked as awaiting
syntax. No parser, checker, Lean model or measurement exists for this
feature.

It depends on rules that are accepted or built but not all on `main`:
`unfold!` as a term (RFC 0046), restated signatures
(`gen.trait.contract.restate`, RFC 0041), the surface grammar (RFC 0028),
and the removal of glob imports (RFC 0050, proposed).

## Motivation

A reviewer wants a short, stable text that says what a module promises.
Today that text is spread through the module, between the bodies:

```proverb
pub mod arith {
    pub fn next(x: u32) -> (r: u32)
        needs(@(x < 100))
        gives(@(r === x + 1))
    { x + 1 }
    fn helper() -> u32 { 1 }
}
```

An edit to this module may change a body, a private helper or the
contract, and a reviewer has to read the diff to learn which. With a spec
the question has a mechanical answer: if the spec did not change, then no
name, type, signature, contract or constant that a client can see has
changed. What can still change is what any struct with private fields
lets change: the facts that depend on hidden fields, such as `size_of`.

```proverb
pub spec mod arith {
    pub fn next(x: u32) -> (r: u32)
        needs(@(x < 100))
        gives(@(r === x + 1));
}

impl mod arith {
    fn next(x: u32) -> (r: u32)
        needs(@(x < 100))
        gives(@(r === x + 1))
    { x + 1 }
    fn helper() -> u32 { 1 }
}
```

The other uses follow from the same split: clients can be written and
checked before a body exists; `cfg` can select one of several
implementations of one spec; and a struct's representation can change
without a spec edit.

The compiler already reads every signature before any body and checks
bodies against signatures alone (`mod.signature`, `mod.check`). A spec is
that signature, written by hand. So this feature is not what makes
checking parallel or what lets dependents skip rework; plain modules have
both. Its compile-time effect is a cost: each open signature is parsed,
resolved and compared twice. Nothing has been measured.

## Design

### The principle

A spec and its implementation mean exactly the regular module you get by
merging them. Items the spec declares take their visibility from the spec,
and their bodies or fields from whichever block writes them. Everything
else in the implementation is private to the module.

Every rule about clients, privacy, imports, models, layout, logical
unfolding and coherence is therefore the regular module's rule. The rules
this RFC adds only reject a pair. None changes what the merged module
means. Each rule below was checked against this principle. The rules that
reject a pair whose merged module would be legal are: nothing in a spec
outside bodies may depend on the implementation (`mod.spec.closed`), the
limit on `unfold!`, declared trait implementations, no visibility in the
implementation, no plain `mod` in a spec, and no item written twice. Each
exists so that the spec's text fixes what clients may rely on.

### Pairing (`mod.spec`, `mod.spec.syntax`)

`spec mod m` and `impl mod m` are paired by simple name in the same parent
module. Callers write `m::f` and cannot tell how `m` was written. After
`cfg` selects the active declarations there is one spec and at most one
implementation. An `impl mod` with no spec beside it is an error.

Both forms are ordinary declarations. Each is inline or loads a file by
the existing `mod.no-declaration` and `mod.path` rules, with no new naming
convention. Since one file cannot be loaded as both blocks, at least one
is inline or carries `#[path]`. Specs and implementations can be kept in
two directory trees:

```proverb
// src/lib.prvb
#[path = "spec/ring/mod.prvb"] pub spec mod ring;
#[path = "impl/ring/mod.prvb"] impl mod ring;
```

Below the top-level pair the two trees mirror each other with no
attributes, because a path-loaded file's children load from its own
directory. This holds for the `mod.prvb` layout shown. With a flat
`#[path = "ring_impl.prvb"]`, a nested `impl mod cursor;` loads
`cursor.prvb` beside it, where the nested spec would also look.

`spec` is a word only before `mod`. The grammar treats `mod` the same way.
`interface` is not used: it is reserved as Proverb's former word for
`trait`, with an error that says so (RFC 0004).

### What a spec holds (`mod.spec.items`)

A spec holds declarations. Each is complete or open.

| Item | Complete | Open |
|---|---|---|
| Function of any kind, free or in a declared `impl` | Has its body | Ends in `;` |
| Struct | No `..` in its fields | Field list ends in `..` |
| Anything else | Always | Never |

Constants and statics are written with their initializers, because a
constant's value is known to every user (`const.use`). Enums and unions
are written whole, because a client's `match` needs every variant. A trait
is written whole with its default bodies: a default is a template that
every implementor inherits or overrides, so which methods have one is part
of the trait's signature.

A declared `impl` lists its head, the value of each associated type, and
the members it supplies. A member it does not list uses the trait's
default.

`trusted "reason"` and `extern` are written in the spec, on the function
they apply to, so a frozen spec shows which contracts rest on an
assumption. An implementation cannot add either mark when it restates.

A child module declared in a spec is a nested `spec mod`, completed by a
nested `impl mod` inside the parent's implementation.

### A spec does not depend on its implementation (`mod.spec.closed`)

Outside function bodies, nothing written in a spec may name a declaration
or an import written in the implementation. Without this rule the merged
module accepts programs that change what clients see with no spec edit:

```proverb
pub spec mod m { pub const WIDTH: usize = HIDDEN; }
impl mod m     { const HIDDEN: usize = 8; }        // error: `HIDDEN` is declared in the implementation
```

The same holds for a signature that names a type the implementation
imports, a re-export of an implementation item, and a field whose type the
implementation declares. This is what lets a client be checked against a
spec alone, and it is the rule PR #60 called `iface.names`.

Function bodies are the exception in the other direction: a body written
in a spec may call a helper the implementation declares, since callers see
only its contract.

An import in a spec is in scope in the implementation too. An import
never completes an open item: a spec either declares
`push` (and the module must supply it) or re-exports another module's
`push` with `pub use`. Writing both is the ordinary name collision.

### Bodies in a spec are final (`mod.spec.final`)

A function with its body in the spec is complete. The implementation may
not write it again. This holds for runtime and logic functions alike, so a
module of small functions can be a spec alone.

A body in a spec is not a default. A module has one implementation, so an
overridable body would be dead code whenever it was overridden.

For a logic function the choice matters to a reviewer. With the body in
the spec, the meaning is fixed, and an implementation cannot weaken
`full(r)` to `True`. With `;`, the implementation owns the meaning and
clients have only the signature and the lemmas the spec declares.

Opacity is unchanged. A logic body in a spec is opaque at calls like any
other (`logic.fn.opaque`); writing it there fixes it and does not publish
it. Publishing is done as RFC 0046 says, by `unfold!` in a signature or a
lemma.

**The limit on `unfold!`.** Neither a signature nor a logic body written
in a spec may open a function whose body is in the implementation. RFC
0046 expands an `unfold!` in a signature once, and callers see the
expansion. If a body from the implementation could reach that expansion,
the contract callers see would change with no spec edit. The limit covers
logic bodies as well as signatures because an `unfold!` inside a body is
part of that body: a signature that opens `b`, where `b`'s body in the
spec opens `a`, shows `a`'s body too.

```proverb
pub spec mod m {
    pub logic fn small(n: Nat) -> Prop;                    // body in the implementation
    pub fn next(x: u32) -> (r: u32)
        needs(@(unfold!(small(x))));                       // error: `small` is not written in the spec
}
```

### Restating (`mod.spec.restate`)

The implementation writes each open function again in full: kind,
generics with bounds and defaults, parameters, results, and `needs` and
`gives` with their entry names. The two copies must be equal after
renaming parameters, results and generic parameters, seeing through
transparent aliases and expanding written `unfold!`. Renaming is what
trait implementations allow (`gen.trait.contract`), and expansion is
`gen.trait.contract.restate`; alias transparency is stated here. Nothing
is proved; `x < 100` and `x <= 99` differ.

For a declared `impl`, the implementation writes an `impl` block with the
same head and restates its open members. It does not repeat associated
types, and for a trait it may not supply a member the spec left to the
trait's default, since that would change behavior with no spec edit.

Callers always see the spec's copy. This is the one difference from a
trait, where a caller at a concrete type sees the implementation's
restated signature. A module has one audience.

Nothing written directly in an implementation carries a visibility
modifier: not an item, not a field, not a member of an `impl`. A plain child module inside the
implementation is an ordinary module and keeps the ordinary rules, so
`mod helpers { pub(super) fn f() {} }` is written as usual.

The duplication is deliberate. The implementation reads by itself, and
trait implementations already restate in full.

### Hidden fields (`mod.spec.fields`)

```proverb
pub spec mod ring {
    pub struct Ring { .. }                       // every field hidden
    pub struct Stats { pub pushes: u64, .. }     // one listed, the rest hidden
}
impl mod ring {
    struct Ring { buf: [u32; 64], n: usize }
    struct Stats { pushes: u64, dropped: u64 }
}
```

Outside the module, such a struct is a struct with private fields, and
nothing more is hidden. A client can name it, hold it, read listed fields
and match with `..`. It cannot write a struct literal. Its model is the
structural model with the private fields not visible
(`types.logical.model.visibility`), so a client can hold and compare whole
models.

Some facts about a struct depend on all of its fields, and so on the
hidden ones: `size_of` and `align_of`, whether `Wrap<Ticket>` is `Discard`
for a `?Discard` parameter, whether a client type that holds the struct
inline is finite, and what the struct holds. These behave as they do for
private fields today. A hidden-field edit can therefore change them with
no spec edit, and a use of one needs the implementation to exist.

The listed fields come first in the implementation's struct, in the
spec's order. The generic parameters and bounds match. Derives and classes
are written in the spec only.

`pub struct Ring;` was PR #60's spelling. In the RFC 0028 grammar that is
a unit struct. `..` already means "parts written elsewhere" in a field
list (`syntax.body-to-come`, std only today); this gives it a second use.

### Extras are private (`mod.spec.private`)

An implementation may add helpers, types, constants, imports, private
inherent methods on spec types, and plain child modules such as tests. All
are private to the module, which follows from writing no visibility there.

**Declared trait implementations.** A trait implementation written in the
implementation block, or in a plain child module of it, must be declared
in the spec, unless its trait or a type in its head is private to the
module. A trait implementation has no visibility of its own: once it
exists, every client that can name the trait and the types can use it.
Undeclared, it would add public surface from the implementation side. The
rule covers `impl Tag for u32` for the spec's public trait `Tag` as well
as impls for the spec's types.

The rule stops at the module. Another module of the crate, or another
crate, may implement a trait for a spec type under the ordinary coherence
and orphan rules, as for any type. Such an implementation cannot see the
hidden fields.

### Completeness (`mod.spec.complete`)

| Spec | Implementation | Result |
|---|---|---|
| Nothing open | Omitted, or holds only private items | Complete |
| Something open | Completes all of it | Complete |
| Something open | Misses an item, even an unused one | Error at the spec item |
| Something open | Omitted | The module is incomplete: clients check, and checking reports it |

A missing item is an error when the package is checked, not only when it
is built. An incomplete module is the "clients before bodies" case.
Checking the package succeeds and lists it. The package cannot be built,
tested, run or used as a dependency until it is complete, so an open lemma
with no proof never supports anything that ships. It also cannot be opened
(`logic.unfold.checked`).

A client of an incomplete module that uses a fact depending on hidden
fields, such as `size_of` of an open struct, is an error naming the
missing implementation. The example format has no way to say "checks but
does not build", so that half of the rule has an accept case for checking
only.

### What PR #60 had and this RFC leaves out

| Dropped | What it was | Write instead |
|---|---|---|
| Hidden type members | `pub type Element;` completed by `type Element = u32;`. Equal to `u32` inside the module, unknown outside | An open struct wrapping the type. A one-field struct has its field's layout |
| Hidden constants | `pub const WIDTH: usize;` usable in types but unknown in proofs | An open logic function, a runtime function whose `gives` ties its result to it, and lemmas for what clients may rely on |
| Trait associated constants | A new kind of trait member, added to support hidden constants | A trait member function |
| Crate-wide instance rule | Every impl for a spec type anywhere in the crate declared in its spec | The module-local rule above |

The first two make type or constant equality depend on which module the
reader is in. No other part of the language does. They would need two
views of each signature in the type checker, the same notion in Core and
in the Lean model of every stage, a rule for whether a hidden type holds a
permission, and a second evaluation of constants that keeps hidden values
out of proofs. The one thing lost is using a hidden value as an array
length or a `const` argument; such a value fixes a client's layout and
belongs in the spec.

Each of the four can be added by a later RFC without changing the meaning
of a program valid under this one.

PR #60 also had `iface.layout`, which kept the size of a hidden type
symbolic in proofs. This RFC does not: an open struct's layout is known as
any struct's is. PR #60's rule that a spec does not depend on its
implementation (`iface.names`) and its rule against reversing a default
are kept, as `mod.spec.closed` and in `mod.spec.restate`.

## Rules

All rules are new and staged in
[chapter 51](../../spec/51-proposed-module-specs.md). Every example is a
paper example awaiting syntax; none has been run.

| Rule | Examples |
|---|---|
| `mod.spec` | `litmus-packages/module-specs/configured-implementations.accept.json`, `litmus-packages/module-specs/nested-spec.accept.json`, `litmus-packages/module-specs/pair.accept.json`, `litmus-packages/module-specs/trait-impl-elsewhere.accept.json`, `litmus-packages/module-specs/different-parent.reject.json`, `litmus-packages/module-specs/impl-without-spec.reject.json`, `litmus-packages/module-specs/mod-beside-spec.reject.json`, `litmus-packages/module-specs/two-implementations.reject.json`, `litmus-packages/module-specs/two-specs.reject.json` |
| `mod.spec.syntax` | `litmus-packages/module-specs/separate-files.accept.json`, `litmus-packages/module-specs/spec-is-a-name.accept.json`, `litmus-packages/module-specs/same-file.reject.json`, `litmus-packages/module-specs/visibility-on-impl-mod.reject.json` |
| `mod.spec.items` | `litmus-packages/module-specs/inherent-impl.accept.json`, `litmus-packages/module-specs/items.accept.json`, `litmus-packages/module-specs/nested-spec.accept.json`, `litmus-packages/module-specs/impl-mod-in-spec.reject.json`, `litmus-packages/module-specs/plain-mod-in-spec.reject.json` |
| `mod.spec.closed` | `litmus-packages/module-specs/body-in-spec.accept.json`, `litmus-packages/module-specs/spec-import-shared.accept.json`, `litmus-packages/module-specs/spec-field-of-implementation-type.reject.json`, `litmus-packages/module-specs/spec-names-implementation-constant.reject.json`, `litmus-packages/module-specs/spec-uses-implementation-import.reject.json` |
| `mod.spec.final` | `litmus-packages/module-specs/body-in-spec.accept.json`, `litmus-packages/module-specs/unfold-spec-body.accept.json`, `litmus-packages/module-specs/body-written-again.reject.json`, `litmus-packages/module-specs/constant-written-again.reject.json`, `litmus-packages/module-specs/unfold-implementation-body.reject.json`, `litmus-packages/module-specs/unfold-through-spec-body.reject.json` |
| `mod.spec.restate` | `litmus-packages/module-specs/child-module-visibility.accept.json`, `litmus-packages/module-specs/inherent-impl.accept.json`, `litmus-packages/module-specs/pair.accept.json`, `litmus-packages/module-specs/renamed-binders.accept.json`, `litmus-packages/module-specs/contract-differs.reject.json`, `litmus-packages/module-specs/contract-missing.reject.json`, `litmus-packages/module-specs/field-visibility-in-implementation.reject.json`, `litmus-packages/module-specs/trusted-in-implementation.reject.json`, `litmus-packages/module-specs/unlisted-default-supplied.reject.json`, `litmus-packages/module-specs/visibility-in-implementation.reject.json` |
| `mod.spec.fields` | `litmus-packages/module-specs/hidden-fields.accept.json`, `litmus-packages/module-specs/model-compared.accept.json`, `litmus-packages/module-specs/size-of-whole-struct.accept.json`, `litmus-packages/module-specs/hidden-field-named.reject.json`, `litmus-packages/module-specs/layout-before-implementation.reject.json`, `litmus-packages/module-specs/listed-field-missing.reject.json`, `litmus-packages/module-specs/listed-field-type-differs.reject.json`, `litmus-packages/module-specs/open-struct-missing.reject.json`, `litmus-packages/module-specs/struct-literal-outside.reject.json` |
| `mod.spec.private` | `litmus-packages/module-specs/body-in-spec.accept.json`, `litmus-packages/module-specs/child-module-visibility.accept.json`, `litmus-packages/module-specs/inherent-impl.accept.json`, `litmus-packages/module-specs/private-extras.accept.json`, `litmus-packages/module-specs/trait-impl-elsewhere.accept.json`, `litmus-packages/module-specs/extra-used-outside.reject.json`, `litmus-packages/module-specs/private-method-outside.reject.json`, `litmus-packages/module-specs/public-trait-for-other-type.reject.json`, `litmus-packages/module-specs/undeclared-trait-impl.reject.json` |
| `mod.spec.complete` | `litmus-packages/module-specs/client-before-implementation.accept.json`, `litmus-packages/module-specs/spec-alone.accept.json`, `litmus-packages/module-specs/layout-before-implementation.reject.json`, `litmus-packages/module-specs/open-struct-missing.reject.json`, `litmus-packages/module-specs/unused-item-missing.reject.json` |

The revisions to existing rules are listed at the end of chapter 51 and
are not applied by this PR. Four of them name rules of RFC 0028, which is
not on `main`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond the merged module. Coherence and the orphan rule are unchanged. A declared `impl` gives each associated type its value |
| Contracts, logic and proofs | Callers see the spec's signatures. Opacity and `unfold!` access are RFC 0008's and RFC 0046's, with the one limit on `unfold!` in spec signatures. An open lemma is never assumed |
| Ownership and permissions | None. Classes and `Drop` of an open struct are declared in the spec and checked against the whole struct |
| Erasure and runtime behavior | None. No dispatch, wrapper or indirection. The merged module is what is compiled |
| Modules, compilation and caching | The spec, with the fields of its open structs, is the module's declaration signature. `mod.spec.closed` means it can be resolved without the implementation. No caching gain over a plain module is claimed. Each open signature is parsed, resolved and compared twice |
| C interoperability | None. An open function is not a trusted or imported declaration |
| Diagnostics | A mismatch points at both copies and the first part that differs. A missing item points at the spec. Messages use the words "spec" and "implementation" |
| Trust model and Lean model | No trust entry. The model needs pairing, restating and completeness as a check before the merged module is formed; the merged module is checked by the existing model |
| Finite types and impl termination (RFC 0045, RFC 0044) | Run on the merged module, where every struct is whole. Finiteness of a client type can depend on hidden fields (`mod.spec.fields`) |
| Glob imports (RFC 0050) | Assumed removed. If they stay, a `pub use path::*` in a spec would make its surface depend on another module |

## Alternatives

- **Keep PR #60 as written.** Thirty-two rules. It predates RFC 0008's
  opacity, RFC 0046, restated trait signatures and the RFC 0028 grammar,
  and four of its parts are the ones listed as dropped above.
- **A checked-in signature snapshot.** The compiler writes each module's
  signature to a file and fails the build if it differs from the committed
  one. No new language rules and no duplication. It gives no hidden
  fields, no clients before bodies and no `cfg`-selected implementations.
- **Pair across the crate.** `impl mod crate::specs::ring { .. }` written
  anywhere. It needs a path after `impl mod`, a rule that the block
  resolves names as if written at the spec's location, and crate-wide
  pairing. The directory layout it aims for is reachable with `#[path]`.
  It can be added later.
- **No bodies in a spec.** Keeps "the spec changed" equal to "the contract
  changed". It makes logic functions a special case, since their bodies
  must be allowed, and forces two blocks for a module of small functions.
- **Overridable bodies in a spec.** One implementation per module makes an
  overridden body dead code. The only use found is a generic body with
  `cfg` overrides.
- **Each block has its own imports.** The implementation would read
  entirely by itself. It is an exception to "one module, one scope".
- **A default file name for `impl mod m;`.** Removes one `#[path]`. It is
  a new loading rule and can be added later.

## Prior art

Written from memory; the sources were not re-read for this draft.

- OCaml pairs `m.mli` with `m.ml` by base name, and attaches a nested
  module's signature where the module is defined. Its signatures have
  abstract types, which this RFC leaves out.
- Ada requires a nested package's body in the same declarative region as
  its spec. This is the closest match to `mod.spec`.
- Modula-2 pairs a definition module and an implementation module by name.
- C++20 lets implementation units anywhere in a program name their
  module, and relies on the build system to find them.

## Unresolved questions

The owner's decisions are queued in
[module-specs](../../issues/module-specs.md). S9 to S15 are recommended
and not yet confirmed. S9 and S10 were put to the owner before the review;
S11 to S15 come from the review.

Not settled by this RFC, and blocking only themselves: hidden type
members, hidden constants, trait associated constants, pairing across
parents, a default file for `impl mod`, and whether std's `{ .. }` bodies
(`mod.std.pending`) should later be expressed as specs with no
implementation.

### Implementation sequence

1. Lean: a checker for pairing, restating and completeness that produces
   the merged module, with a differential test against the Rust side.
2. Parser and grammar chapter: the two forms, `..` in a spec's struct.
   Remove `unparsed` markers as sources parse.
3. Resolution: pair the blocks, build one module scope, report the
   pairing errors.
4. Types: compare restated signatures with the relation trait
   implementations use, then hand the merged module to the existing
   stages.
5. Driver: key dependents on spec signatures. Measure the doubled
   signature work and the unchanged-spec shortcut.

### Review

A fresh reviewer, which did not write the proposal, read the first draft
(commit `a73daaab` on PR #164) against chapters 2, 3, 5, 7, 9, 11, 16, 19 and
22 on `main`, chapter 30 and RFC 0044 to 0046 on the build branches, and
PR #60. It reported two blockers and nine should-fix findings; each is
answered in the issue log. In short:

- A spec could name things written in the implementation, so its text did
  not fix what clients see. Fixed by `mod.spec.closed`.
- The `unfold!` limit was defeated through a logic body in the spec. Fixed
  by applying it to logic bodies too.
- Facts that depend on hidden fields, the status of an incomplete module
  at check, trait impls that add surface for other types, declared `impl`
  matching, `trusted` and `extern`, the grammar revisions and nesting were
  underspecified. Each is now stated.
- Four examples would not have had their stated verdict for the stated
  reason, and about twenty boundary cases were missing. The first are
  fixed and most of the second are added.

Limits of the review: nothing was parsed or run; the reviewer did not read
RFC 0050, RFC 0018 or the full records of RFC 0028 and RFC 0041; expected
error texts were not compared with the compiler's wording. The revised
text has not been re-reviewed, and the RFC stays `draft` until the owner
has answered S9 to S15.
