# RFC 0202: Inconsistent facts prove False

- **Status:** draft
- **Issue:** issues/inconsistent-facts-at-a-hole.md
- **Supersedes:** none

## Summary

A proof hole in a scope with inconsistent facts may prove `False` from
that inconsistency. A programmer who wants to use the inconsistency to
finish an unrelated goal writes `unreachable(_)`. The rule applies to
implicit obligations such as overflow and separation checks. Accepting
this RFC authorizes the rule and its implementation in proof search.
[Owner direction](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210366259)

## Motivation

The compiler can currently use `d === true` and `d === false` to prove the
separation obligation for `swap(&mut xs[i], &mut xs[j])` in an impossible
source branch. The Lean fragment requires the source to state that the
branch is unreachable. The compiler also treats some forms of inconsistency
differently. The example with opposing numeric comparisons already asks
the programmer to write `unreachable(_)`. [Issue #1028](https://github.com/nikhilgarg28/proverb/issues/1028)

## Design

### A hole in a written branch

In an explicit `if` or `match` arm, facts introduced by that arm are already
in scope at the written hole. If those facts contradict a fact already
known, the hole can use that contradiction to prove `False`. For a different
goal, the programmer can finish the arm with `unreachable(_)`, or explicitly
supply an impossible proof with `unreachable` at the requested proof type.

```proverb
fn value(d: bool) -> u32 {
    if d {
        if d { 0 } else { unreachable(_) }
    } else {
        1
    }
}
```

This applies equally to a proposition and its denial, to different
constructors made equal, and to a `False` fact directly in scope. If
`h: @(False)` is already bound, `unreachable(h)` supplies the result directly.
For example, `foundation/option/option.prvb` already uses that form in both
mixed-variant arms of `ExactEquiv::exact`: there the assumed equivalence
`h` reduces to `False`.

In the example from #1028, an explicit separation proof can be supplied as
`swap(&mut xs[i], &mut xs[j]) # (_, _, unreachable(_))`. For an implicit
overflow obligation in an impossible arm, such as the one in `a + b`, the
programmer can replace the arm's computation with `unreachable(_)`.

A proof the facts give by another rule still checks. For example, a
directly known `q` proves a goal `q` even in a scope that also contains
inconsistent facts.

### A case opened by the hole

A case that the hole opens itself may be discharged when its case
assumption proves `False`. The proof obligation is for the reachable
cases. No source expression corresponds to that new case, so there is
no source arm in which to write `unreachable`.

```proverb
logic fn surviving(p: Prop, q: Prop, either: @(p || q), np: @(!p)) -> @(q) {
    _
}
```

Here the `p` case is ruled out by its case assumption and `np` under
`logic.hole.ruled-out`. The same treatment applies to a Boolean or
another logical case that search opens. When the surrounding facts
already establish `False`, opening an unrelated case cannot use that
same inconsistency to evade the rule for the written hole.

An implication goal can still follow from its denied premise. Search may
introduce the premise and discharge that hypothetical case. `linear`
can still refute a goal's negation using its arithmetic facts. The
goal-negation rule for `linear` stays as specified.

### Replacement for the constructor sentence

In `logic.hole.fact`, an equation between values made by different
constructors establishes a contradiction. The hole can use that
contradiction as specified above. The rule for equal fields of the same
constructor still applies. RFC 0201's `logic.hole.equal` may discover the
contradiction after chaining equalities or comparing their parts. The
same limit on how the contradiction discharges a goal applies regardless
of which rule discovered it. [RFC 0201](https://github.com/nikhilgarg28/proverb/pull/1026)

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus-packages/inconsistent-facts/source-scope.reject.json`, `litmus-packages/inconsistent-facts/false-fact.reject.json`, `litmus-packages/inconsistent-facts/explicit-unreachable.accept.json`, `litmus-packages/inconsistent-facts/opened-by-hole.accept.json` |
| `elab.hole` | `litmus-packages/inconsistent-facts/implicit-separation.reject.json`, `litmus-packages/inconsistent-facts/explicit-separation.accept.json` |

The rules for opening internal cases and recognizing equal terms are
retained. `litmus-packages/inconsistent-facts/opened-by-hole.accept.json`
exercises the retained case and implication rules.

### Standard library cost

In `std/result.prvb`, `PartialEquiv::symm` and `ExactEquiv::exact` each
contain two mixed-variant arms. For example, the `Ok` arm for `a` tries
this for an `Err` value of `b`:

```proverb
Err(_) => {
    prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv))
},
```

In `PartialEquiv::symm`, the original search requests the symmetric
equivalence. The replacement asks search for `False` and supplies the
symmetric equivalence explicitly:

```proverb
Err(_) => {
    unreachable(
        prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv)),
    )
},
```

In `ExactEquiv::exact`, the original search requests sameness:

```proverb
Ok(_) => {
    prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv))
},
```

The same change supplies sameness explicitly, using the proof of
`False` in that arm:

```proverb
Ok(_) => {
    unreachable(
        prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv)),
    )
},
```

Formatted against main, each law replaces two proof lines with six lines,
a net increase of four lines per law and eight across both laws. The
same-variant proof lines are retained.

The review's trace lists 41 goals where the old search uses a contradiction
step after the RFC 0201 table misses. That is a lower bound on use of those
steps. It includes literal `False`, implications and search-opened cases,
so it does not give the number of source edits. An instrumented #1029 build
at `9fbc0f7fb` observed 362 root `False.elim` results from the table while
building std for 32-bit and 64-bit little-endian targets. In all 362, the
recorded goal was `False`. This measurement covers those std builds. The
review's six external benchmark programs were outside this run.
[Review trace](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210396923)

### Existing decided examples

The earlier experiment recorded in
`issues/denied-reflexive-equations.md` changed four of 3,367 example
verdicts. It also refused `std::tuple::lex_total`. Its log gives the count,
without paths for the four programs, and the experiment used a different
rule. This RFC retains the rule that a denied premise proves an
implication. In the `Or::Right @ np` branch of `lex_total`, `q` follows
from `p || q` and `!p`, and `p ==> s` follows from the denied premise.
No change to the lemma is proposed. Its current body checked in the
instrumented std builds.

The complete list of decided examples requiring edits remains open. The
compiler implementation must measure it and include each changed
example and its replacement in the implementation PR. No existing
decided example is edited here.

## Interactions

The Core logic continues to allow explicit elimination of `False`. There
is no new assumption, runtime check, or authority. Search diagnostics can
point at `unreachable(_)` when a goal fails in an inconsistent written
scope. The known differential discrepancy remains identified by its cause
until the compiler implements this RFC.

## Alternatives

Allow elimination of `False` for every goal as part of automatic search.
This leaves fewer source lines in explicit impossible arms and can also
discharge hidden checks in those arms. Requiring the written
`unreachable` makes the use of inconsistency visible at the place
where the programmer relies on it.

Restrict contradictions even in cases that search opens. That removes
ordinary disjunction elimination and denied-premise proofs and leaves
no source arm for an explicit `unreachable`.

## Prior art

Proverb already requires a written `unreachable(_)` for an arm ruled out
by a denied reflexive equation. The same explicit elimination extends to
the other forms of inconsistency. [December 26 decision](../decisions/write-unreachable-in-an-impossible-arm.md)

## Unresolved questions

The owner reviews this text before implementation. The compiler change
builds on the reduction of old search steps in #1036. The implementation
must verify the migration against decided examples and std, including
`lex_total`, and report how many source sites were actually changed.
[Implementation order](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8211220047)
