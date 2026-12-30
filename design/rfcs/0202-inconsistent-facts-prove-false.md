# RFC 0202: Inconsistent facts prove False

- **Status:** accepted
- **Issue:** issues/inconsistent-facts-at-a-hole.md
- **Supersedes:** none

## Summary

A proof hole in a scope with inconsistent facts may prove `False` from
that inconsistency. A programmer who wants to use the inconsistency to
finish an unrelated goal writes `unreachable(_)`. The rule applies to
implicit obligations such as overflow and separation checks.
[Nikhil accepted this rule on 30 December](https://github.com/nikhilgarg28/proverb/pull/1039#issuecomment-8214453715).
[Nikhil’s direction](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210366259)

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

In the example from #1028, replace the impossible arm with
`unreachable(_)`. The local trial still rejects a separation obligation
when `unreachable(_)` is written in a call's `# (...)` list. The compiler
introduces that obligation for the indexed arguments. The same whole-arm
rewrite applies to an implicit arithmetic obligation in an impossible
arm.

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

### Specification text

Add to `logic.hole.fact`:

> Facts that contradict each other prove the goal `False` and no other
> goal. A fact of type proposition `False` in scope has the same effect.
> This is decided by the facts in scope where the hole stands, before the
> hole takes a case or introduces a premise. If a proof strategy opens
> named functions, the facts are read with those functions opened.
> A contradiction that needs the assumption of a case or premise
> introduced by search closes that case. The rule
> applies to explicit and implicit holes.

Replace the constructor sentence of `logic.hole.fact`:

> An equation between two values of an enum or struct model, after
> evaluation, is read by their constructors. Between different
> constructors it establishes a contradiction. Between values of one
> constructor it gives the equation of each corresponding pair of
> fields, except a field whose type depends on another field.

Add after the paragraph on contradictions in `logic.hole.equal`:

> A contradiction found through equal terms is used by a hole under
> the rules of `logic.hole.fact`.

Replace the last two sentences of the first paragraph and the Boolean
paragraph of `logic.hole.ruled-out`:

> A side contradicts the other facts when adding that side makes
> `False` provable and the other facts alone do not prove `False`.
> If the other facts already prove `False`, the hole does not rule out a
> side on that basis. A fact with neither side ruled out is not taken
> apart: `_` never proves a goal in one case and then in the other.
>
> A `bool` value `b` that is in the goal and in a fact, and that no
> fact decides, counts as the fact `b === true || b === false`. A value
> already decided both ways opens no case.

Add to `elab.hole`:

> A hole introduced by elaboration uses the same rules for inconsistent
> facts as a written hole (`logic.hole.fact`).

### Trial results

The local trial on #1036 checked std on all four target combinations.
Strict search was tried at each hole. Where it failed, a checked proof
from the existing search let the audit continue. The same **23 source
holes** need attention across the targets. No implicit std obligation
needed the fallback. These are obligation sites, and one edit can
address more than one site.

| Standard library source | Lines and columns |
|---|---|
| `foundation/logical/mod.prvb` | `833:33`, `836:26`, `890:33`, `893:26`, `2181:17`, `2213:13`, `2249:13`, `2303:13` |
| `foundation/marker/drop.prvb` | `91:34`, `94:32` |
| `std/ascii/body.prvb` | `545:13` |
| `std/heap/heap_impl.prvb` | `6715:5` |
| `std/lifetime/body.prvb` | `467:17`, `470:17` |
| `std/result.prvb` | `131:21`, `136:21`, `200:21`, `205:21` |
| `std/slice/body.prvb` | `3386:13`, `3803:13`, `3811:13`, `5015:5`, `5169:5` |

At each site, the existing contradiction proof supplies the argument
to an explicit `unreachable(..)`. In `id_eq_sound`, for example:

```proverb
TypeId::App(_, _) => prove!(_) by |g: Goal| g.search(names!(id_eq)),
```

```proverb
TypeId::App(_, _) => unreachable(prove!(_) by |g: Goal| g.search(names!(id_eq))),
```

In the trial, two of 2,635 standalone litmus programs and one package
changed from acceptance to P0312. The two standalone cases now retain
their accept verdicts using explicit `unreachable(_)`. The package is a
reject case for P0312. The package audit attempted 2,324 of 2,806
entries. Another 482 are pending, paper-only or lack a source entry.
In both modes, 256 attempted entries stop during package setup.

| Changed case | Line |
|---|---|
| `litmus/gen-equiv-laws/catch-all-hypothesis.accept.prvb` | 7 |
| `litmus/logic-hole/equal-snapshots-known.accept.prvb` | 19 |
| `litmus-packages/proof-holes/facts-that-contradict.reject.json` | 1 |

Both versions of `two-successes` still pass. The three implication and
disjunction controls accept, and the runtime range-contract control
returns zero. The trial keeps `linear` available. The 17 checks under
`examples/`, `packages/` and `website/content/` had the same outcomes
in both modes, including their 12 baseline failures. The private
workloads were excluded.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus-packages/proof-holes/facts-that-contradict.reject.json`, `litmus-packages/inconsistent-facts/source-scope.reject.json`, `litmus-packages/inconsistent-facts/false-fact.reject.json`, `litmus-packages/inconsistent-facts/explicit-unreachable.accept.json`, `litmus-packages/inconsistent-facts/opened-by-hole.accept.json`, `litmus-packages/inconsistent-facts/denied-premise.accept.json`, `litmus-packages/inconsistent-facts/constructor-premise.accept.json`, `litmus-packages/inconsistent-facts/disjunction-premise.accept.json`, `litmus-packages/inconsistent-facts/bound-hypotheses.accept.json` |
| `logic.hole.equal` | `litmus-packages/equal-terms/a-fact-about-an-equal-term.accept.json`, `litmus-packages/equal-terms/unequal-terms.reject.json` |
| `elab.hole` | `litmus-packages/inconsistent-facts/implicit-separation.reject.json`, `litmus-packages/inconsistent-facts/avoided-separation.accept.json` |
| `logic.hole.ruled-out` | `litmus-packages/inconsistent-facts/opened-by-hole.accept.json`, `litmus-packages/inconsistent-facts/unrelated-disjunction.reject.json` |

The rules for opening internal cases and recognizing equal terms are
retained. `litmus-packages/inconsistent-facts/opened-by-hole.accept.json`
exercises the retained case and implication rules.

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

The compiler change builds on the reduction of old search steps in #1036. The implementation
must verify the migration against decided examples and std, including
`lex_total`, and report how many source sites were actually changed.
[Implementation order](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8211220047)
