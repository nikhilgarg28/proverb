# RFC 0056: Recorded dependencies for item caches

- **Status:** accepted
- **Issue:** issues/recorded-dependencies.md
- **Supersedes:** none

## Summary

The compiler caches five per-item results: module signatures, typed
bodies, lowered bodies, proof results and Core-check memos. Each is
keyed today by hashes that cover the whole program or numeric indices.
This RFC stores each result under the item's path-based identity, and
reuses it only when the item's own text and everything the item
consulted while it was computed are unchanged. Then a test build, a
feature change or an edit elsewhere reuses every item that did not
consult what changed.

This is the recorded-dependencies part (W2) of the draft RFC 0013
(pull request #92), taken out on its own. The rest of RFC 0013 (content
store, test launcher, debug information, rename inheritance) is not
part of this RFC.

Performance work that changes no language meaning does not need an RFC
under the README's scope. The owner asked for one here (issue log,
2026-12-10), because a missed dependency is a soundness risk. Accepting
it authorizes the cache-key build below and one new build option,
`--verify-incremental`. No language rule changes.

This RFC depends on the configuration-free item stores built on the
build branch of pull request #135 (RFC 0050, issue
`configuration-in-every-key.md` on the RFC 0050 branch). Nothing here
has been built or measured, apart from the figures quoted from the
existing compiler.

## Motivation

Pull request #135 shares item stores across configurations. A dev check
followed by a release check of the spike generator's 20-module package
(1,616 bodies) reused all 1,616 typed bodies, 1,600 lowered bodies and
1,600 Core checks. A test build of the same package reuses none of them,
for three reasons:

1. The shared store's directory is named by a digest that includes
   `test_build` and the entry's needs (`driver/src/cache.rs`,
   `Cache::new`). A test build reads another directory.
2. Archives are addressed by module index (`source_archive`), and a
   test module shifts the indices.
3. The typed-body key (`types/src/replay.rs`, `Revisions::body`) hashes
   one value over the whole program (every item's name, kind,
   visibility, module and file in order, plus the header of every
   declaration that is not a function), with the body's `FnId` and file
   number. Module signatures hash the same value with their numeric
   module range (`signature_shard`). Lowered bodies, proof results and
   Core memos follow.

The same happens when a `cfg` gates any item in or out, or when any
struct, trait or impl header changes anywhere.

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

A stored result is filed under the item's identity:

- the package instance;
- the module path;
- the item's name and kind;
- for an implementation, its full head by identity: the trait path with
  all its arguments, the self type with its generic arguments, and the
  implementation's own generic parameters and bounds;
- an ordinal among the siblings that share all of the above, counted in
  the parsed file before `cfg` selection, so gating an item in or out
  never renumbers another;
- for a nested item, the parent's identity followed by the nested
  item's name, kind and ordinal by the same rule.

Two `cfg` alternatives of the same item get different ordinals, so each
keeps its own stored result and switching features back reuses both.

A rename is a new identity. RFC 0013's rename inheritance can come later
without changing these keys, since it only decides which identity a
declaration gets (R1).

The numeric `ItemId`, `FnId`, `ImplId` and type indices stay in memory.
A stored result names every declaration it refers to by identity,
including the item part of `Associated` types, and every position by its
offset from the start of its own declaration. Indices local to a body
(`ScopedIndex`, `LocalIndex`) are stored as they are. Loading maps each
identity back to the current index and fails over to a miss when any
reference no longer resolves; it never only bounds-checks an index.

### What a computation records

Each stage reads the program through queries. Every query records a
dependency key and the revision it observed into the scope of the item
being computed.

| Dependency | Its revision covers | Recorded when the stage |
|---|---|---|
| Header of item X | X's signature and contract, or its fields, variants, bounds and associated items | reads a callee, a type, a constant or an associated type |
| Trait declaration T | T's header, supertraits and `where` bounds | reads T; supertrait and `where` closures record each trait they pass through |
| Implementations of trait T | the full heads and headers of every implementation of T, ordered by identity | selects an implementation, meets a bound of T, checks coherence of T, or reads evidence for a class trait (`Copy`, `Discard`) or `Drop`, whether it finds one or none |
| Inherent members of type head H | H's inherent implementations and their headers | resolves a method or associated name on H, whether it finds one or none |
| Field closure of type X | the headers of every type reached through X's fields | asks whether X holds a type (drop, finite and class checks) |
| Name N in module M | what N resolves to there, or that it resolves to nothing | resolves a name (resolution's per-name record, hashed by identity) |
| Derived set S | the members of S by identity, for each whole-program set (traits that require themselves, traits with invalid associated items) | asks whether something is in S |
| Build flag F | the value of F (`impl_equalities`, `test_build`, the entry's needs) | reads it |
| Standard library | the digest of the standard library in use, including one given by `--std` | reads a standard or lang item |
| Core declaration D | D's Core form, or its admission | (proof results, Core memos) refers to or unfolds D, with the access that allowed it |
| Lowered form of item X | X's lowered signature, or the lowered form that is embedded | (elaboration) embeds or calls X |

A lookup that finds nothing is recorded too, because adding a
declaration can change its answer.

The trait imports in scope of a body are part of the body's own text and
resolved names, so the "inherent members" record does not depend on
scope, and one revision per type head serves every body.

Target facts (pointer width, endianness) are not recorded: the target is
in the store's directory key.

Revisions are computed once per build, one per dependency key that some
item recorded. They are hashes of the declaration's selected text and
resolved names, using identities, never numeric indices.

### Memos inside a build

A memo shared across items (for example `CheckedPrograms` in the solver
and `foreign::Values.seen`) stores, with each memoized answer, the
dependencies recorded while computing it. A later item that hits the
memo has those dependencies replayed into its own scope. A memo that
cannot do this is not shared across items.

### The key

1. The store files entries under each identity, with no cap per
   identity. Each entry has a **content hash**, a **dependency list**
   (the dependency keys recorded when it was computed), the hash of
   those keys' revisions at that time, and the result.
2. The content hash covers the item's selected text, its tree shape and
   its resolved names by identity, and nothing that depends on
   numbering. The item's parent (an implementation or trait header) is
   always one of its recorded dependencies.
3. Entries of one identity and content hash that recorded the same keys
   share one stored dependency list. Their revisions differ (a dev and a
   test build see different implementations of a trait), so each entry
   is filed under (identity, content hash, revision hash).
4. To look up, the stage takes each distinct dependency list stored for
   the identity and content hash, hashes the current revisions of its
   keys, and probes for that entry. A hit costs one hash per distinct
   list, usually one, however many configurations are stored. On a miss
   the item is computed and its entry added.
5. The whole store has one size budget (a default, and a configuration
   key to change it). A hit marks the entry used. When a build ends over
   budget, the least recently used entries are removed, so a
   configuration no longer built ages out (R4).

Two bodies with the same text in different implementations have
different identities and different parents, so one never reuses the
other's result.

The store's directory key keeps only the compiler version and the
target. `test_build` and the entry's needs leave it, and are recorded as
build flags by the items that read them. Archives are addressed by
module identity, not module index.

A typed body with errors is not stored, as today. Its diagnostics are
computed again on the next build.

### Stages

| Stage | Today | Records |
|---|---|---|
| Module signatures (resolution) | whole-program hash and numeric module range; standard modules by layout and indices | names, headers and trait declarations the module's signatures consult |
| Type checking of a body | whole-program hash, `FnId`, file number | the dependencies in the table above that it consults |
| Elaboration (lowered bodies) | whole-program hash and callee names; refuses reuse when a node index or span moved | what type checking records, plus the lowered forms it embeds; positions relative to the declaration |
| Proof results (`logical-body`, `-predicate`, `-certificate`) | hash of every admitted definition, in order | the Core declarations each proof unfolds or refers to, with the access that allowed each unfold |
| Core-check memo | every struct, enum, logical definition, static, generic, permission, scope, type export, abstract and discard type, shape slot, deed-step admission and source overlay | the Core declarations, scopes and exports the item refers to, each by identity |

Core names become identity-based (derived from the item's identity, not
from node positions or `FnId`), so a Core memo's receipt is filed by a
unique name and the first-declaration-wins rule for duplicate names is
no longer needed.

The standard library is checked once when the compiler is built. Its
results are keyed by the standard library's digest, and a user item that
reads it records that digest.

### Positions and trust

Stored payloads are relative to their own declaration: node offsets and
spans are counted from the declaration's start, and literal deed indices
and proof events are relative too. Loading re-anchors them at the
declaration's current position. A trust record's provenance is
re-anchored the same way, and loading checks that the text at the
re-anchored location is the text recorded; if not, the entry is a miss,
so `trust.assume.report` never reports a stale location.

### Warnings

Warnings are stored and replayed with the item's result, as RFC 0050 W1
requires. A warning that depends on more than the item (for example an
unused import, which depends on the whole module's uses) is computed in
the stage that owns that scope (resolution, per module) and recorded
there. The build audits every warning in `check/unused.rs` and the
resolver for this before switching a stage.

### Checks

A missed dependency would be unsound: the reused result could accept a
program that a build without caches rejects. Four measures stand
against that.

1. **Recording happens in the queries.** The signature tables (`Sigs`
   and their kin) lose their public fields and are read only through
   recording accessors. Today there are about 190 direct reads in the
   type checker and solver; replacing them is part of the build. While
   an item is computed, reading outside a recording scope is a debug
   assertion failure.
2. **Order by identity.** Any choice that depends on order (for example
   the first matching implementation) iterates in identity order, so
   cached and uncached builds pick the same one.
3. **`--verify-incremental`.** A build option that computes every item
   again, compares each result with the reused one in a canonical
   encoding (identities instead of indices, sorted maps), and reports
   any difference as an internal compiler error, under a code of the
   `P09xx` series given when it is built.
4. **A randomized edit test** in continuous integration. It generates
   packages, applies random edits (adding, removing and renaming items,
   editing headers and bodies, toggling `cfg`, adding tests, alternating
   dev and test builds, reverting), and requires the cached and uncached
   builds to give the same diagnostics, typed trees and Core program
   after each edit. The generator must produce implementations with
   identical heads, identical method bodies in different
   implementations, and uses of standard and lang items.

A stage switches to recorded keys only once these pass for it.

## Rules

None: no language rule changes.

The existing rules on reuse, `types.target.proofs` ("a proof or cached
artifact is reused only when its target assumptions remain valid") and
`trust.assume.report` (trust records survive caching), continue to
hold. The checks above are how this design keeps them.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Type checking and resolution read declarations through recording queries. No rule changes. |
| Contracts, logic and proofs | Proof results are cached per item and record the definitions they unfold, with the access used (RFC 0046). |
| Ownership and permissions | Unchanged. |
| Erasure and runtime behavior | Unchanged. Object caching is not covered. |
| Modules, compilation and caching | Item keys no longer depend on unrelated items, their numbering, or the test or entry settings of the build. |
| C interoperability | An `extern` declaration's header is a dependency like any other. |
| Diagnostics | `--verify-incremental` reports a difference as an internal error. Warnings are replayed with their item; typed bodies with errors are not stored. |
| Trust model and Lean model | Trust records are re-anchored and validated on load. The Lean models describe uncached computation and are unchanged. |

## Alternatives

- **Keep whole-program keys.** Simple and obviously sound, but a test
  build or any header edit rechecks the whole package.
- **File results under the content hash alone.** Lets a moved item keep
  its result, but two identical bodies in different implementations
  then share one entry and one reuses the other's checks. Rejected.
- **Key by each item's transitive dependencies computed syntactically
  before checking.** This needs no recording, but method and impl
  selection are only known after inference, so it over-approximates
  heavily (every impl of every trait named anywhere) or misses
  dependencies.
- **Finer lookup records** (per type and method name, per candidate
  impl). Fewer rechecks when one impl changes, but more entries per body.
  Recommended later, if measurements show the per-trait records recheck
  too much (R2).
- **One entry per identity.** Smaller store, but a test-only
  implementation of a trait makes dev and test builds overwrite each
  other's entries for every body that meets that trait.
- **A fixed number of entries per identity.** Bounds lookups and disk,
  but a fifth configuration evicts one per item. Shared dependency lists
  bound lookups and the global budget bounds disk without that (R4).
- **Adopt RFC 0013 whole.** It brings rename inheritance and the content
  store with it. That is a larger decision, and W2 does not need it.

## Prior art

- rustc's query system records the queries each query reads and reuses a
  result when their fingerprints are unchanged ("red-green" marking):
  [rustc dev guide, incremental compilation](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html).
  Its results are filed by stable `DefPath` identities, as here.
- Salsa does the same for rust-analyzer, with a revision counter per
  input, and replays a memoized query's dependencies into its caller.
- Bazel's action cache keys an action by its declared inputs. Here the
  inputs are discovered while computing, as in the two above, rather
  than declared.

## Unresolved questions

None. The owner decided R1 to R4 (`issues/recorded-dependencies.md`):
path identities only (R1), one revision per trait and per type head (R2),
`--verify-incremental` and the randomized edit test as gates (R3), and a
global least-recently-used size budget with shared dependency lists (R4).

Build sequence after acceptance:

1. Identities in stored results and archive addresses, with the mapping
   back at load; relative positions; identity-based Core names; the
   directory key reduced to compiler and target.
2. Signature tables behind recording accessors; memos that replay
   dependencies; identity order for choices. Type checking switches to
   the new key. `--verify-incremental` and the randomized edit test land
   in the same pull request.
3. Module signatures, lowered bodies, proof results, then Core memos,
   one pull request each, each behind the same two checks.
4. Measure the spike package (1,616 bodies; 1,600 lowered and Core
   checked) with callgrind on `xtask bench-one`, as for RFC 0050:
   - dev then test: all 1,616 `src` typed bodies, 1,600 lowered bodies
     and 1,600 Core checks reused; only test items computed;
   - toggling a `cfg` on one item that no other body names: no other
     body computed;
   - a hit costs under a fifth of computing the item (RFC 0013 found
     hits costing about as much as a recompute; that must not repeat);
   - a cold build costs under 5% more instructions than before
     (the project's compile-time rule).
