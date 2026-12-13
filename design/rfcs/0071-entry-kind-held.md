# RFC 0071: An entry's kind follows its type once known

- **Status:** proposed
- **Issue:** issues/entry-kind-held.md
- **Supersedes:** none

## Summary

A `needs` entry may be declared over a runtime type that is not yet
known: a type parameter or an associated type of one, as in
`fn fail(..) -> ! needs(&Self::Token)`. Whether such an entry is a
permission or a logical value is decided where the type becomes known,
when a call or an implementation replaces the signature's type parameters:
a permission where the type is a permission type, a logical value of the
type's model where it is any other known type, and otherwise still opaque.
Generic code passes an opaque entry on as it passes a permission, and never
inspects or duplicates it.

Accepting this RFC adds `core.entry.held` and the logical type `held T` to
chapter 13 (`core.syntax.types`). It records the owner's decision E1 of
2026-12-13 (option 2 of the issue). The rule, its Lean model, the Rust
checker and elaboration are built on `claude/std-rows-agent3` and merged into
`claude/project-thread-ql41c5` (634d270d5, with the call settlement of the
follow-up commit); what was run is listed under Unresolved questions.

## Motivation

```
pub trait Assurance {
    type Token: ?Discard + Fungible;
    fn fail<p: Prop>(b: @(Self::bound(p)), h: @(!p)) -> ! needs(&Self::Token);
}
impl Assurance for Proved   { type Token = ();    fn fail<..>(..) -> ! needs(&()) { .. } }
impl Assurance for Asserted { type Token = Abort; fn fail<..>(..) -> ! needs(&Abort) { abort() } }
```

Before this RFC, elaboration fixed an entry's kind from its declared type
alone. `&Self::Token` is no permission type, so the trait's entry was a
logical value, while `Asserted`'s `&Abort` is a permission: the core
rejected `Asserted::fail` as not having the trait's signature, and std's
`Asserted` stayed uncovered. Giving every permission type a model would
not help, because `()` and `Abort` would then have the same model and the
entry still needs to be a permission at one and a value at the other.

## Design

`needs(&T)` with `T` a type parameter or an associated type of one is
elaborated to an entry of type `held m`, `m` the model type of `T`, and
the signature records `T` for it. Replacing the signature's type
parameters, by a call's type arguments or an implementation's types,
settles each such entry with `T` normalized:

- `T` a permission type (`Abort`, `K<..>(..)`): a permission of that
  type, taken by the entry's mode;
- `T` with no type parameter or associated type left: a logical value of
  `T`'s model type, passed as a term (`()` passes `()`);
- otherwise opaque, still `held T`: passed only as a variable or place of
  the same type `held T`, by the entry's mode; a `val` one is consumed.
  Its snapshot is a value of the model type, which the logic may read.
  No rule makes or duplicates one.

A trait member's entry is compared with an implementation's after `Self`
and the associated types are replaced (`core.check.trait`), so
`Asserted::fail`'s `&Abort` matches. A generic function
`fn through<G: Guard>(..) needs(&G::Token)` passes its own opaque entry to
`G::check`, and a caller of `through::<Loud>` passes its `Abort`, a caller
of `through::<Quiet>` the value `()`.

The kind is not the source type's: a `needs(&u32)` entry is a logical
value as before, and a permission type's entry a permission. A permission
step's values over a type parameter stay logical values (they are not
`needs` entries).

## Rules

| Rule | Examples |
|---|---|
| `core.entry.held` | `litmus/core-semantics/entry-over-associated-type.accept.prvb`, `litmus/core-semantics/entry-kind-mismatch.reject.prvb` |

The Lean kernel litmus (`KernelLitmus.lean`, `heldCases`) has eight cases:
a permission entry, a value entry, an implementation whose entry kind does
not match, an opaque entry passed on, an opaque entry passed as a term
(rejected), and a generic function's opaque entry settled at a call as a
permission, as a value, and passed a term where it is a permission
(rejected). They are exported to `litmus-chapter13/`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None: the source types are unchanged. |
| Contracts, logic and proofs | An opaque entry's snapshot is its type's model; no proof sees more of it. |
| Ownership and permissions | An opaque entry is linear until settled, since it may be a linear permission. |
| Erasure and runtime behavior | None: entries are erased as before. |
| Modules, compilation and caching | `FnSig` gains `held`, written only when not empty, so existing serialized programs keep their form. |
| C interoperability | None. |
| Diagnostics | A mismatch is the existing signature error (`core.check.trait`, `core.check.call`). |
| Trust model and Lean model | Lean first: `KTy.held`, `FnSig.held`, `settleSig`/`substSig`, `Decls.settle`. |

## Alternatives

- Keep the kind fixed by the declared type (status quo): `Asserted` stays
  uncovered, and any trait whose associated type may be a permission is
  unusable.
- Give every type in such a position the unit model and always pass a
  permission: wrong for value types such as `()` or `u32`, which callers
  hold as values; it special-cases more types instead of deciding by the
  type (the owner's question of 01:17Z).

## Prior art

Rust has no such distinction: a capability is an ordinary value. Systems
with erased capability parameters (e.g. Effekt's capabilities) decide by
the capability's type at instantiation, as here.

## Unresolved questions

None open for the owner. Run on the build: the Lean kernel litmus (424
programs as specified), the Rust Core corpus (738), the elaboration tests,
and std coverage (`Asserted::fail`, `weaken` and its implementation now
covered). `gives` entries over unknown types are not part of this rule;
none exists in std.
