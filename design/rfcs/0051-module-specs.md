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

Accepting it authorizes the eight rules of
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
the question has a mechanical answer: if the spec did not change, no
client can tell the difference.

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
checking parallel. What it adds to compile time is a cheap test: if the
signatures in a spec are unchanged, no dependent needs rework.

## Design

### The principle

A spec and its implementation mean exactly the regular module you get by
merging them. Items the spec declares take their visibility from the spec,
and their bodies or fields from whichever block writes them. Everything
else in the implementation is private to the module.

Every rule about clients, privacy, imports, models, layout, logical
unfolding and coherence is therefore the regular module's rule. The rules
this RFC adds only reject a pair. None changes what the merged module
means. Each rule below was checked against this principle; the two places
that restrict more than a regular module would are called out.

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
directory.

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

An import in a spec is in scope in the implementation too, since both are
one module. An import never completes an open item: a spec either declares
`push` (and the module must supply it) or re-exports another module's
`push` with `pub use`. Writing both is the ordinary name collision.

### Bodies in a spec are final (`mod.spec.final`)

A function with its body in the spec is complete. The implementation may
not write it again. This holds for runtime and logic functions alike, so a
module of small functions can be a spec alone.

A body in a spec may call a helper the implementation declares. Both
blocks are one module with one scope.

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

**First restriction beyond a regular module.** An `unfold!` in a spec
signature may open only a body written in a spec. RFC 0046 expands an
`unfold!` in a signature once, and callers see the expansion. If the body
were in the implementation, the contract callers see would change with no
spec edit, which is what the feature exists to prevent.

```proverb
pub spec mod m {
    pub logic fn small(n: Nat) -> Prop;                    // body in the implementation
    pub fn next(x: u32) -> (r: u32)
        needs(@(unfold!(small(x))));                       // error: `small` is not written in the spec
}
```

### Restating (`mod.spec.restate`)

The implementation writes each open function again in full: kind,
generics, parameters, results, `needs` and `gives`. The comparison is the
one trait implementations use (`gen.trait.contract.restate`): equal after
renaming bound names, seeing through transparent aliases and expanding
written `unfold!`. Nothing is proved; `x < 100` and `x <= 99` differ.

Callers always see the spec's copy. This is the one difference from a
trait, where a caller at a concrete type sees the implementation's
restated signature. A module has one audience.

Nothing written directly in an implementation carries a visibility
modifier: not an item, not a field. A plain child module inside the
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
models. `size_of` and `align_of` are those of the whole struct.

`pub struct Ring;` was PR #60's spelling. In the RFC 0028 grammar that is
a unit struct. `..` already means "parts written elsewhere" in a field
list (`syntax.body-to-come`, std only today); this gives it a second use.

### Extras are private (`mod.spec.private`)

An implementation may add helpers, types, constants, imports, private
inherent methods on spec types, and plain child modules such as tests. All
are private to the module, which follows from writing no visibility there.

**Second restriction beyond a regular module.** A trait implementation for
a spec type, written in the implementation block, must be declared in the
spec. A trait implementation has no visibility of its own: once it exists,
every client that can name the type and the trait can use it. Undeclared,
it would add public surface from the implementation side.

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
| Something open | Omitted | Clients check; the program does not build |

An open lemma with no proof is never assumed. Proofs that call it check
against its signature, and nothing builds until the proof exists.

Checking a client needs only the spec, with one exception that regular
modules share: a use that depends on the layout of an open struct, such as
`size_of`, needs the implementation's struct.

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

## Rules

All rules are new and staged in
[chapter 51](../../spec/51-proposed-module-specs.md). Every example is a
paper example awaiting syntax; none has been run.

| Rule | Examples |
|---|---|
| `mod.spec` | `litmus-packages/module-specs/pair.accept.json`, `litmus-packages/module-specs/configured-implementations.accept.json`, `litmus-packages/module-specs/nested-spec.accept.json`, `litmus-packages/module-specs/trait-impl-elsewhere.accept.json`, `litmus-packages/module-specs/impl-without-spec.reject.json`, `litmus-packages/module-specs/different-parent.reject.json`, `litmus-packages/module-specs/two-implementations.reject.json` |
| `mod.spec.syntax` | `litmus-packages/module-specs/separate-files.accept.json`, `litmus-packages/module-specs/spec-is-a-name.accept.json`, `litmus-packages/module-specs/same-file.reject.json`, `litmus-packages/module-specs/visibility-on-impl-mod.reject.json` |
| `mod.spec.items` | `litmus-packages/module-specs/items.accept.json`, `litmus-packages/module-specs/nested-spec.accept.json`, `litmus-packages/module-specs/plain-mod-in-spec.reject.json`, `litmus-packages/module-specs/open-enum.reject.json` |
| `mod.spec.final` | `litmus-packages/module-specs/body-in-spec.accept.json`, `litmus-packages/module-specs/unfold-spec-body.accept.json`, `litmus-packages/module-specs/body-written-again.reject.json`, `litmus-packages/module-specs/unfold-implementation-body.reject.json` |
| `mod.spec.restate` | `litmus-packages/module-specs/pair.accept.json`, `litmus-packages/module-specs/renamed-binders.accept.json`, `litmus-packages/module-specs/contract-differs.reject.json`, `litmus-packages/module-specs/contract-missing.reject.json`, `litmus-packages/module-specs/visibility-in-implementation.reject.json` |
| `mod.spec.fields` | `litmus-packages/module-specs/hidden-fields.accept.json`, `litmus-packages/module-specs/model-compared.accept.json`, `litmus-packages/module-specs/size-of-whole-struct.accept.json`, `litmus-packages/module-specs/hidden-field-named.reject.json`, `litmus-packages/module-specs/listed-field-missing.reject.json`, `litmus-packages/module-specs/open-struct-missing.reject.json` |
| `mod.spec.private` | `litmus-packages/module-specs/private-extras.accept.json`, `litmus-packages/module-specs/body-in-spec.accept.json`, `litmus-packages/module-specs/trait-impl-elsewhere.accept.json`, `litmus-packages/module-specs/extra-used-outside.reject.json`, `litmus-packages/module-specs/undeclared-trait-impl.reject.json` |
| `mod.spec.complete` | `litmus-packages/module-specs/spec-alone.accept.json`, `litmus-packages/module-specs/unused-item-missing.reject.json`, `litmus-packages/module-specs/open-struct-missing.reject.json` |

The revisions to `mod.module`, `mod.no-declaration`, `mod.path`,
`mod.signature`, `syntax.body-to-come` and `syntax.lex.names` are listed
in chapter 51 and are not applied by this PR. Two of them name rules of
RFC 0028, which is not on `main`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond the merged module. Coherence and the orphan rule are unchanged. A declared `impl` gives each associated type its value |
| Contracts, logic and proofs | Callers see the spec's signatures. Opacity and `unfold!` access are RFC 0008's and RFC 0046's, with the one limit on `unfold!` in spec signatures. An open lemma is never assumed |
| Ownership and permissions | None. Classes and `Drop` of an open struct are declared in the spec and checked against the whole struct |
| Erasure and runtime behavior | None. No dispatch, wrapper or indirection. The merged module is what is compiled |
| Modules, compilation and caching | The spec is the module's declaration signature. A cache may key dependents on the spec's signatures alone, leaving out bodies written there. Each open signature is parsed, resolved and compared twice |
| C interoperability | None. An open function is not a trusted or imported declaration |
| Diagnostics | A mismatch points at both copies and the first part that differs. A missing item points at the spec. Messages use the words "spec" and "implementation" |
| Trust model and Lean model | No trust entry. The model needs pairing, restating and completeness as a check before the merged module is formed; the merged module is checked by the existing model |
| Finite types and impl termination (RFC 0045, RFC 0044) | Run on the merged module, where every struct is whole. Read in summary only for this RFC; to be confirmed in review |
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
[module-specs](../../issues/module-specs.md). Two are recommended and not
yet confirmed: the limit on `unfold!` in spec signatures (S9) and declared
trait implementations (S10). One was not discussed: where an open struct's
attributes are written (S11).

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

No adversarial review has been done. The RFC stays `draft` until one has.
