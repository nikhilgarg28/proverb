# RFC 0255: Use an independent fact beside a contradiction

- **Status:** accepted
- **Accepted:** 2027-01-02 04:33 UTC by Nikhil
- **Issue:** issues/ruled-out-in-an-inconsistent-scope.md
- **Supersedes:** none

## Summary

This amends [RFC 0202](0202-inconsistent-facts-prove-false.md). A hole
may use a formula and a fact deciding one of its parts even when other
facts in scope contradict each other. Nikhil chose option 2 in the
[issue](../../issues/ruled-out-in-an-inconsistent-scope.md). The wording
below is proposed for review.

## Motivation

```proverb
logic fn unrelated(p: Prop, q: Prop, r: Prop, h: @(p), n: @(!p),
                   o: @(q || r), m: @(!q)) -> @(r) { _ }

logic fn or_left(p: Prop, q: Prop, s: Prop, a: @(p), b: @(!p),
                 m: @((p || q) ==> s)) -> @(q) { _ }
```

Accept `unrelated`. The proof needs only `o` and `m`. Removing `m`
leaves no proof of `r`. Refuse `or_left`. The premise of `m` mentions
`p || q`, but the only way to build that disjunction uses `a`. Ruling
out its left side with `b` would turn the contradiction into a proof of
an arbitrary `q`.

## Design

For `p || q`, `p ==> q`, `p <==> q` and `!(p && q)`, check the proof
used to decide a part. A step that uses the denial of a part cannot
rely on a formula built from that part. The same holds for using a
part when the formula was built from its denial. Transport along an
equation leaves that dependence intact.

An independent proof suffices wherever it comes from. For example,
`t` and `t ==> (p || q)` supply the disjunction independently of `p`.
With `!p` the hole can prove `q` even if it had already used `p` to
construct the disjunction.

A contradiction alone still proves only `False`. The rule for closing a
case by a contradiction that first arises in that case stays as written.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/unrelated.accept.prvb`, `litmus/logic-hole/or-left.reject.prvb` |
| `logic.hole.ruled-out` | `litmus/logic-hole/unrelated.accept.prvb`, `litmus/logic-hole/or-left.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Unchanged |
| Contracts, logic and proofs | Explicit and implicit holes use the same test. |
| Ownership and permissions | Unchanged |
| Erasure and runtime behavior | Proofs still erase. |
| Modules, compilation and caching | Unchanged |
| C interoperability | Unchanged |
| Diagnostics | A hole with no proof still gives P0312. |
| Trust model and Lean model | Search must still produce a checked proof. No new trusted step. |

## Alternatives

Disabling elimination whenever the scope proves `False` loses
`unrelated`. Allowing it for every derivable formula admits `or_left`.

## Prior art

[RFC 0104](../../spec/104-proposed-proof-holes.md) restricts how a hole
can rule out a case. RFC 0202 distinguishes contradictions already in
scope from those introduced during search. This proposal distinguishes
a direct use of a denial from closing a case by contradiction.

## Unresolved questions

The compiler on #1357 accepted
`unrelated` and refused `or_left` with P0312. The shared Lean reader
could not read their `Prop` parameters. Once supported, both programs
should give the same answers in the comparison.
