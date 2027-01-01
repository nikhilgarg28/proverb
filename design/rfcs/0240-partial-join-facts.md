# RFC 0240: Keep unchanged field terms at partial joins

- **Status:** draft
- **Issue:** issues/partial-join-facts.md
- **Supersedes:** none

## Summary

When control paths leave an owned product partly moved in the same
shape, keep a whole field's original logical term if every path supplies
that term. Apply the same test to loop exits. This revises the fresh
variable requirement in chapter 13. The path-end drops of RFC 0237
and the rules for listing fields stay in force.

## Motivation

In [#1284](https://github.com/nikhilgarg28/proverb/issues/1284), G has a
destructor and take consumes its argument. The field p proves a fact
about n.

```proverb
struct D { a: G, n: u32, p: @(n < 10u32), b: G }
fn f(c: bool) {
    let mut v = make();
    if c { take(v.a); }
    v.a = G { n: 4u32 };
}
```

One branch takes a. The other drops it before the join. Both leave
n and p alone. Today the join gives those fields independent fresh
names. The checker can then lose the connection needed to pack D
when the assignment restores a. The proposal keeps both projections
of the original D, so the proof still has the required type.

## Design

Use the state at the join statement as the common point of comparison.
In the example, if v holds term d there, the candidates are d.n, d.p
and d.b. No candidate for a enters the continuation because a is missing.
The test works recursively for w.d.n and for a product already open at
the statement. At a loop exit compare with the state before the loop.
A loop-head variable introduced for a written place is distinct from
the original term. A single break must pass the same test.

| Incoming contents for n | Result |
|---|---|
| Both supply the original d.n | Keep d.n and its existing facts. |
| One supplies a different term | Freshen n. A proof tied to d.n cannot justify a claim about the new n. |
| Both supply the same new term | Freshen n even if both paths prove it equals d.n. |
| No base term exists | Freshen n. A name local to a branch cannot escape. |
| One path returns | Compare only the paths reaching this join. |

The comparison uses variable identities. Reordering the jumps cannot
change the result. Every retained proof must type-check against the
selected subject in the continuation. In particular, a path replacing
the whole record cannot pair a new n with stale evidence for the old n.
For a fresh proof parameter, each jump must establish its instantiated
type. Missing fields, holds and obligations must still agree as before.

### Boundary programs

The proposed new acceptances are refilling a beside p, doing so inside
a wrapper after two breaks, and proving an untouched n still equals
3 after moving a. A branch or break writing 4 to n still defeats that
proof. Reading a before refilling it still fails. The examples are
design fixtures. These outcomes await the owner's decision.

I checked the six source files against the ownership work at 798cfd93a7.
The two refills received P0300, the three equations P0312, and the
missing field P0310. A straight-line refill and a proof without the
move passed. The Lean source importer did not cover these programs.
No implementation of the proposed rule was tested.

## Rules

| Rule | Examples |
|---|---|
| `core.check.join` | `litmus-packages/partial-join-facts/refill.accept.json`, `litmus-packages/partial-join-facts/unchanged.accept.json`, `litmus-packages/partial-join-facts/nested.accept.json`, `litmus-packages/partial-join-facts/changed.reject.json`, `litmus-packages/partial-join-facts/break-write.reject.json`, `litmus-packages/partial-join-facts/missing.reject.json` |
| `core.check.loop` | `litmus-packages/partial-join-facts/nested.accept.json`, `litmus-packages/partial-join-facts/break-write.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Check dependent field types in declaration order. No signature changes. |
| Contracts, logic and proofs | Existing facts about retained terms remain usable. No branch-local hypotheses escape. |
| Ownership and permissions | No changes to drops, listing restrictions, borrows, loop heads or back edges. |
| Erasure and runtime behavior | No additional run-time state or checks. |
| Modules, compilation and caching | The checker compares existing terms without proof search. |
| C interoperability | No ABI change. |
| Diagnostics | Reject stale evidence or unavailable fields at checking time. |
| Trust model and Lean model | No new trusted assumption. Both checkers need the same test before this can ship. |

## Alternatives

Keeping every variable fresh is simpler but loses the evidence needed
for a refill. Taking a term from the first jump can let a branch-local
name escape. Asking the prover to find equalities on every edge would
make ordinary ownership checking depend on proof search.

## Prior art

[Chapter 13](../../spec/13-core.md) already compares unlisted siblings
with their original contents when a field is listed. RFC 0237 establishes
the surviving shape before this proposal compares those contents.
[Common facts at joins](../decisions/join-facts-by-structural-equality.md)
explains why the proposal introduces no conditional equation.

## Unresolved questions

[The owner decision](../../issues/partial-join-facts.md) is whether to
adopt the structural comparison and dependent typing checks above.
I recommend adoption if both checkers can validate the six examples
independently of jump order and reject stale evidence in hand-written
Core. Until then the existing rules govern.

After acceptance, specify retention in Lean's Arrives and Enters, prove
the executable check, then implement the Rust checker and elaboration.
Test both jump orders, a single break, repeated joins, shadowed names,
a changed dependency and a missing obligation. Compare both checkers
on those Core programs before lifting the source restriction.
