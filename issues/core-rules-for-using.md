# The core chapter has no rules for `using`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C12 decision after reviewing PR #27 on 2026-12-01
- **Rules:** `ops.using`

## Question

The core chapter has no rules for `using`. Chapter 6 defines it,
and chapter 13 was not extended. The model adds two statements: `lend`,
which makes a fresh lifetime, binds a reference to a local, puts the token
`Alive(k)` in `L`, and marks the local as lent; and `unlend`, which
consumes the token and releases the local. A lent local can be read if lent
shared and cannot be moved, assigned, borrowed by `&mut`, opened or ended.
The surface `using` is `lend` at the start of its block and `unlend` before
each exit. Chapter 13 needs these as rules, and a content form for "lent
for a lifetime" beside the existing `lent(M)` of parameters.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 11).

## Decision

Adopt the general scope design reviewed in
[PR #27](https://github.com/nikhilgarg28/proverb/pull/27), at commit
`e44edf8ad341fbe84ac5acc54e160686bcfbecb2`. The core has separate `hold`
and `release` statements plus `enter`; elaboration writes ordinary calls
of the appropriate `exit`. Lifetime types and rules remain library
declarations, not lifetime-specific core forms or lent-content states.
The core knows the `Scope` interface and checks the general discipline.

A hold records which places remain borrowed and their modes. Shared
holds permit compatible reads; exclusive holds permit access through the
held name and block incompatible overlapping uses. The same mechanism
serves aliases, accessor calls and scopes. Accessor final facts become
available at the appropriate release, or pass to the caller with the
accessor's returned hold.

`enter` applies once to a shared hold of the scope place, binds the key
and token explicitly, and pins the token to that hold. Helpers may borrow
the token. Only the corresponding `exit` on that same held place may take
it by value, even if another helper would return it. The token cannot be
hidden in a struct or transferred through a step or control-flow argument.
Release requires that the token has reached `exit`.

The checker follows holds on every control-flow path. Holds must agree at
joins and loop backedges; normal returns leave none in force except a
hold explicitly transferred as an accessor result. No hold may be released
while another hold keeps its name or a part of it. A mutable hold must be
restored whole, with the correct final contents, before release.

Elaboration inserts exits and releases for fallthrough and every
`return`, `break`, `continue` or `?` leaving the surface scope, interleaved
with local destruction in the specified reverse order. Abort retains its
no-cleanup behavior. The statement form is equivalent to a block for what
elaboration produces; independent holds in arbitrary core programs may
end in orders that nested blocks cannot express.

Hold and token checking introduces no runtime ownership flags or token
tracking. Actual accessor and scope calls retain their runtime effects.
The accepted key-binding and freshness consequences are recorded in
[core-key-is-a-logical-variable](core-key-is-a-logical-variable.md) and
[lifetime-key-fresh](lifetime-key-fresh.md).

Reconcile the local branch with the reviewed design and model work through
[core-semantics-reconciliation](core-semantics-reconciliation.md), including
the explicit nested-field coverage limit. Recording this decision does
not certify the full compiler pipeline.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, core revision

Decided: the core gets no lending statement and no content state for a
lifetime. A `using` is a hold of its place (`hold`, `release`) and an
`enter` statement, and the token `enter` gives is pinned to the hold until
it is passed to `exit` (`core.check.hold`, `core.check.enter`,
`core.check.enter.token`). Lending is a trusted declaration of the
lifetime library, checked from its signature.

### 2026-12-01, owner, core-semantics review (C12)

After review and clarification of PR #27's token restrictions, semantic
freshness, nested dependencies, release ordering and block-equivalence
claim, the owner requested recording the accepted general scope design.
This replaces the earlier unaccepted recommendation for lifetime-specific
`lend`/`unlend`. PR #28 at `a669882` is directly stacked on the reviewed
PR #27 head and contains the nested-release check and rejection example;
the review inspected them but did not rerun tests. Record only now;
implementation reconciliation and validation remain deferred.
