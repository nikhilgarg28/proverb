# RFC 0056: Recorded dependencies for item caches

- **Status:** draft
- **Issue:** issues/recorded-dependencies.md
- **Supersedes:** none

## Summary

The compiler caches three per-item results: typed bodies, lowered
bodies and Core-check memos. Each is keyed today by a hash of the whole
program. This RFC keys each one by the item's own selected text and by
what the item consulted while it was computed, each consulted thing at
the revision it was seen. Then a test build, a feature change or an edit
elsewhere reuses every item whose text and consulted declarations are
unchanged.

This is the recorded-dependencies part (W2) of the draft RFC 0013
(pull request #92), taken out on its own. The rest of RFC 0013 (content
store, test launcher, debug information, rename inheritance) is not
part of this RFC.

No language rule changes. A build that reuses a result must produce what
a build without caches produces. This RFC states how the keys are formed
and how that equality is checked. Nothing here has been built or
measured, apart from the figures quoted from the existing compiler.

## Motivation

Pull request #135 shares item stores across configurations. A dev check
followed by a release check of the spike generator's 20-module package
(1,616 bodies) reused all 1,616 typed bodies, 1,600 lowered bodies and
1,600 Core checks. A test build of the same package reuses none of them.

The typed-body key (`types/src/replay.rs`, `Revisions::body`) hashes:

- the body's selected text, tree shape and resolved names;
- its `FnId` and file number;
- one hash over the whole program, covering every item's name, kind,
  visibility, module and file in order, plus the header of every
  declaration that is not a function.

A test build adds test functions and test modules. That shifts the
numbering of later items and changes the whole-program hash, so every
key changes, though no body consulted anything new. The same happens
when a `cfg` gates any item in or out, or when any struct, trait or impl
header changes anywhere. Lowered bodies and Core memos are keyed the same
way and follow.

For example, take a package with 500 functions in `src/` and this test
module:

```
#[cfg(test)]
mod tests {
    use crate::parse;
    #[test]
    fn empty() { assert!(parse("").is_none()); }
}
```

`proverb test` rechecks all 500 bodies, though none of them names
anything in `tests`. Under this RFC it checks `empty` and nothing else.

## Design

### Identities

Keys and stored results name an item by a path-based identity: the
package instance, the module path, the item's name, and a disambiguator
for an implementation (its trait and self-type head as written) or a
nested item (its position among the nested items of its parent). The
numeric `ItemId`, `FnId` and type indices stay in memory. A stored
result maps identities back to the current indices when it is loaded,
and a result whose identity no longer exists is a miss.

A rename is a new identity. RFC 0013's rename inheritance can come later
without changing these keys, since it only decides which identity a
declaration gets.

### What a computation records

Each stage reads the program through a small set of queries. Every query
records a dependency key and the revision it observed into the scope of
the item being computed.

| Dependency | Its revision covers | Recorded when the stage |
|---|---|---|
| Header of item X | X's signature and contract, or its fields, variants, bounds and associated items | reads a callee, a type, a constant or an associated type |
| Implementations of trait T | the headers of every implementation of T, in order | selects an implementation or meets a bound of T, whether it finds one or none |
| Methods of type head H | H's inherent implementations, and which traits with implementations for H are in scope | resolves a method call on H, whether it finds a method or none |
| Name N in module M | what N resolves to there, or that it resolves to nothing | resolves a name (resolution's per-name record, hashed by identity) |
| Target fact F | the value of F (pointer width, endianness) | reads it |
| Core declaration D | D's Core form | (Core memos) refers to D |
| Lowered form of item X | X's lowered signature, or the lowered form that is embedded | (elaboration) embeds or calls X |

A lookup that finds nothing is recorded too, because adding a
declaration can change its answer.

Revisions are computed once per build, one per dependency key that some
item recorded. They are hashes of the declaration's selected text and
resolved names, using identities, never numeric indices.

### The key

1. The **content key** of an item hashes its selected text, its tree
   shape and its resolved names by identity, and nothing that depends on
   numbering.
2. The store keeps, under the content key, the dependencies recorded
   the last time the item was computed and the result.
3. To look up, the stage computes the current revision of each recorded
   dependency and compares. If all are equal, the result is reused.
   Otherwise the item is computed again, and the new dependencies and
   result replace the old.

The target and the compiler version stay in the store's directory key,
as they are today.

### Stages

| Stage | Today | Records |
|---|---|---|
| Type checking of a body | whole-program hash | headers, implementations, methods, names and target facts it consults |
| Elaboration (lowered bodies) | whole-program hash and callee names | what type checking records, plus the lowered forms it embeds |
| Core-check memo | all structs, enums, logical definitions and statics | the Core declarations the item refers to |

Module signatures (resolution) are left as they are. They are keyed per
module already, and a test module is a module of its own.

### Checks

A missed dependency would be unsound: the reused result could accept a
program that a build without caches rejects. Three measures stand
against that.

1. **Recording happens in the queries.** Each stage reads declarations
   only through the recording queries. While an item is computed,
   reading outside a recording scope is a debug assertion failure.
2. **`--verify-incremental`.** A build option that computes every item
   again, compares each result with the reused one, and reports any
   difference as an internal compiler error, under a code of the
   `P09xx` series given when it is built.
3. **A randomized edit test** in continuous integration. It generates
   packages, applies random edits (adding, removing and renaming items,
   editing headers and bodies, toggling `cfg`, adding tests, reverting),
   and requires the cached and uncached builds to give the same
   diagnostics, typed trees and Core program after each edit.

A stage switches to recorded keys only once these pass for it.

## Rules

None: no language rule changes. The existing rules on reuse,
`types.target.proofs` ("a proof or cached artifact is reused only when
its target assumptions remain valid") and `trust.assume.report` (trust
records survive caching), continue to hold, and the checks above are
how this design keeps them.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Type checking reads declarations through recording queries. No rule changes. |
| Contracts, logic and proofs | Unchanged. A proof is part of its item's result and is reused with it. |
| Ownership and permissions | Unchanged. |
| Erasure and runtime behavior | Unchanged. Object caching is not covered. |
| Modules, compilation and caching | Item keys no longer depend on unrelated items or their numbering. Warnings are stored and replayed with the item's result, as RFC 0050 W1 requires. |
| C interoperability | An `extern` declaration's header is a dependency like any other. |
| Diagnostics | `--verify-incremental` reports a difference as an internal error. Diagnostics are part of each item's result. |
| Trust model and Lean model | The trust report is rebuilt from the stored results, as today. The Lean models describe uncached computation and are unchanged. |

## Alternatives

- **Keep whole-program keys.** Simple and obviously sound, but a test
  build or any header edit rechecks the whole package.
- **Key by each item's transitive dependencies computed syntactically
  before checking.** This needs no recording, but method and impl
  selection are only known after inference, so it over-approximates
  heavily (every impl of every trait named anywhere) or misses
  dependencies.
- **Finer lookup records** (per type and method name, per candidate
  impl). Fewer rechecks when one impl changes, but more entries per body.
  Recommended later, if measurements show the per-trait records recheck
  too much (R2).
- **Adopt RFC 0013 whole.** It brings rename inheritance and the content
  store with it. That is a larger decision, and W2 does not need it.

## Prior art

- rustc's query system records the queries each query reads and reuses a
  result when their fingerprints are unchanged ("red-green" marking):
  [rustc dev guide, incremental compilation](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html).
- Salsa does the same for rust-analyzer, with a revision counter per
  input.
- Bazel's action cache keys an action by its declared inputs. Here the
  inputs are discovered while computing, as in the two above, rather
  than declared.

## Unresolved questions

R1 to R3 are in `issues/recorded-dependencies.md`, with recommendations:
path identities only (R1), one revision per trait and per type head (R2),
and both `--verify-incremental` and the randomized edit test as gates
(R3). They block the build.

Build sequence after acceptance:

1. Identities in keys and stored results, with the mapping back at load.
2. Type checking reads through recording queries. The typed-body key
   switches to the two-phase scheme. `--verify-incremental` and the
   randomized edit test land in the same pull request.
3. Lowered bodies, then Core memos, one pull request each.
4. Measure the spike package in dev, release and test modes. Done means
   only test items, and items whose recorded lookups changed, are checked
   again. Also, a cold type check costs under 3% more instructions than
   before.
