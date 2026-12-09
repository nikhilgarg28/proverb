# RFC 0017: Charter, asset, deed and stake; `perm` records

- **Status:** proposed
- **Issue:** issues/charter-deed-vocabulary.md
- **Supersedes:** none

## Summary

This RFC renames the vocabulary of the permission algebra and gives
permission records their own declaration keyword. It changes spellings and
rule identifiers. It changes no rule's meaning, with one exception: a
permission record is always `Logical`, where the previous spelling wrote
the class. It also extends the RFC process so that an RFC can record
renamed and reworded rules.

| Before | After |
|---|---|
| `trait Resource` | `trait Charter` |
| `Loc<R>`, a location | `Asset<C>`, an asset |
| `Token<R>(loc, v)`, a token | `Deed<C>(asset, stake)`, a deed |
| a contribution | a stake |
| the token rules | the deed rules |
| a resource step | a permission step |
| `Scope::Token<k>`, `Assurance::Token` | `Scope::Deed<k>`, `Assurance::Deed` |
| `#[derive(Logical)] struct Name(indices) { fields }` | `perm Name(indices) { fields }` |

Create, Split, Join, Validate, Update and Validate-two keep their names.

The owner requested the rename and settled each choice in this table on
2026-12-08. The specification, the Lean model, the compiler, the standard
library and the examples are changed together by a design pull request and
a build pull request. The validation that was run is stated in those pull
requests, not here.

## Motivation

The algebra's words were borrowed from separation-logic papers and each
collided with a more common meaning. "Token" also names what the lexer
produces, "location" also names a position in source text, and "resource"
is ordinary English for anything a program holds. A reader of

```
tok: Token<Credits>(pool.loc, share(left))
```

had to know which sense was meant. The new words name the roles directly:
a *charter* says how ownership of one kind of thing combines and which
combinations are valid; an *asset* is one thing governed by a charter; a
*deed* is the permission that records a holder's *stake* in an asset.

```
deed: Deed<Credits>(pool.asset, share(left))
```

A record with indices was written as a struct with a parenthesized index
list. Every such record in the specification, the standard library and
the examples was a logical wrapper around a deed, so the declaration is a
permission in everything but its keyword.

## Design

### Vocabulary

```
trait Charter: Logical { .. }                     // was Resource
struct Asset<C: ?Discard + Charter> { .. }        // was Loc<R>
perm Deed<C: ?Discard + Charter>(asset: Asset<C>, stake: C);   // was Token<R>(loc, value)
```

Only the algebra's sense of each word changes. A lexer token, a source
location and "resource" in its ordinary sense keep their words.

"Token" was also used for any permission: the permission a scope's `enter`
gives, the memory permissions of chapter 9, the associated permission of
`Scope` and of `Assurance`. Those uses become "deed", except in the core:
the core does not know which permission a scope's `enter` gives, so its
rule names it the *pinned permission* (`core.check.enter.pinned`). A logic fn with a
permission in its signature was a "resource step"; it is a *permission
step*. The six trusted primitive steps are the *deed rules*.

### Permission records

```
perm Budget(pool: Asset<Credits>) {
    left: Nat,
    deed: Deed<Credits>(pool, Credits { n: left }),
}
```

`perm Name(indices) { fields }` declares a permission record
(`perm.record`). It is a struct whose type is written `Name(indices)`. It
is always `Logical`, so `#[derive(Logical)]` is not written; other classes,
such as `!Discard`, are written with `#[derive(..)]` as before.

`struct Name(index: T) { .. }` is rejected with a fix that writes `perm`.
There is no period in which both spellings are accepted.

The settled forms are unchanged: `struct Name { .. }`, a struct indexed
through its generics such as `struct NodeId<g: GraphId> { .. }`, and the
bodiless primitive `perm Name(indices);`.

### Rule identifiers

The renamed rules are listed under [Renamed rules](#renamed-rules), and
the rules whose text changes only in vocabulary under
[Reworded rules](#reworded-rules).

### Process: renaming and rewording rules

The RFC process had no way to record a change that renames a rule or
changes only its words. A renamed rule looked like a new rule with no
examples, and a reworded rule had to be claimed by a Rules row with
examples even where the frozen inventory had none. This RFC adds two
optional sections to an RFC, and `cargo xtask check` and `pr-check` read
them.

- `## Renamed rules` is a table of the old identifier and the new one. The
  new identifier inherits the standing of the old: a rule renamed from the
  frozen inventory needs no Rules row. The old identifier may not remain
  in the specification.
- `## Reworded rules` lists rules whose text changes and whose meaning does
  not. `pr-check` accepts a change to such a rule in a pull request that
  changes the RFC. The list is a claim the owner reviews: it authorizes no
  change of meaning.

## Rules

| Rule | Examples |
|---|---|
| `perm.record` | `litmus/perm-record/declared.accept.prvb`, `litmus/perm-record/struct-with-indices.reject.prvb` |

## Renamed rules

| Before | After |
|---|---|
| `perm.resource` | `perm.charter` |
| `perm.resource.empty` | `perm.charter.empty` |
| `perm.loc` | `perm.asset` |
| `perm.token` | `perm.deed` |
| `logic.kept.token` | `logic.kept.deed` |
| `ops.using.token` | `ops.using.deed` |
| `mem.tokens` | `mem.deeds` |
| `core.check.enter.token` | `core.check.enter.pinned` |

## Reworded rules

| Rule |
|---|
| `overview.sorts` |
| `overview.partial` |
| `types.logical.snapshot.perm` |
| `types.logical.opaque` |
| `types.param.perm` |
| `fn.contract.explicit` |
| `logic.fn.kinds` |
| `logic.fn.step.results` |
| `logic.fn.step.calls` |
| `ops.using` |
| `perm.value` |
| `perm.index-eq` |
| `perm.invariant` |
| `perm.rules` |
| `perm.rules.validate-two` |
| `perm.rules.validate-two.borrowed` |
| `perm.define` |
| `perm.state` |
| `perm.state.why` |
| `perm.state.choose` |
| `mem.model` |
| `mem.cell.origin` |
| `mem.no-local-ptr` |
| `mem.frac` |
| `mem.retype` |
| `mem.abandon` |
| `mem.derived` |
| `mem.lend.slice` |
| `mem.inline` |
| `mem.containers.release` |
| `life.lend` |
| `trust.base` |
| `trust.assume.local` |
| `trust.conditional` |
| `trust.abi.definition` |
| `core.shape` |
| `core.syntax.types` |
| `core.syntax.steps` |
| `core.syntax.statements` |
| `core.ctx.own.cell` |
| `core.check.pack` |
| `core.check.call` |
| `core.check.release` |
| `core.check.enter` |
| `core.ghost` |
| `core.ghost.homes` |
| `core.ghost.heap` |
| `core.sound.trusted` |
| `core.sound.kernel` |
| `elab.table` |
| `elab.hold` |
| `elab.drop-order` |
| `mod.std.trusted` |
| `perm.fungible.same.kind` |
| `perm.fungible.builtin` |
| `perm.root` |
| `ops.assurance` |
| `mem.alloc.heap` |
| `trust.import.roots` |
| `ops.try.cleanup` |
| `ops.try.join` |
| `logic.unfold.checked` |
| `logic.unfold.diagnostic` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Charter`, `Asset` and `Deed` replace three standard names. A permission record is a `perm`, and is logical |
| Contracts, logic and proofs | None beyond the names |
| Ownership and permissions | None. The invariant, the six rules and their conditions are unchanged |
| Erasure and runtime behavior | None. Permission records were already erased as logical structs |
| Modules, compilation and caching | The serialized core spells the renamed constructors and fields with the new words; exported core programs are regenerated |
| C interoperability | None |
| Diagnostics | Messages use the new words. `P0017` reports a struct with an index list and offers `perm` |
| Trust model and Lean model | The trusted steps are the same six, renamed in `design/TRUST.md`. The Lean model is renamed with no change to a definition or a proof |

## Alternatives

- **Keep the words.** No migration, and the collisions with lexer tokens
  and source locations remain in every chapter and in the compiler.
- **Rename the words and keep `struct Name(indices)`.** A smaller change,
  but the declaration of a permission would still read as data, and the
  `Logical` class would still be written on every one.
- **Accept both record spellings for a time.** Nothing outside this
  repository uses the old spelling, so a deprecation period buys nothing
  and leaves two spellings to check.
- **Let `perm` take an optional `#[derive(Logical)]`.** The compiler in
  the build pull request accepts the redundant class without complaint.
  Rejecting it would give one spelling. This is an open choice below.

## Prior art

Iris (Jung et al., "Iris from the ground up", 2018) calls the algebra a
resource algebra, its names ghost locations and its ownership assertion
`own`. Those are the papers' words for the same structure; this RFC only
chooses different words for Proverb's source and documents.

## Unresolved questions

- **Is a redundant `#[derive(Logical)]` on a `perm` an error?** Recorded in
  [the decision issue](../../issues/charter-deed-vocabulary.md). It blocks
  nothing. The recommendation is to reject it, so that a permission record
  has one spelling.
- Accepted RFCs, dated issue logs and earlier changelog entries keep the
  words they were written with.
