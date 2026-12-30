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

### Proposed specification text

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
recorded goal was `False`. The table in #1029, now on main, already
sets its unreachable flag from a proposition and its denial on entry.
`Table::found` then declines non-`False` goals, which are absent from the
362 results. Legacy search can still prove those goals. This baseline
measurement therefore gives neither a count of every contradiction nor
an estimate of source edits. The six benchmark workloads are private
copies and are outside the repository trial.
[Review trace](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210396923)

### Existing decided examples

The earlier experiment recorded in
`issues/denied-reflexive-equations.md` changed four of 3,367 example
verdicts. It also refused `std::tuple::lex_total`. That experiment used
a different rule. The trial at #1036 determines the current migration
list. This RFC retains the rule that a denied premise proves an
implication. In the `Or::Right @ np` branch of `lex_total`, `q` follows
from `p || q` and `!p`, and `p ==> s` follows from the denied premise.
No change to the lemma is proposed. Its current body checked in the
instrumented std builds.

### Trial results

The local trial used compiler branch #1036 at `f1c012a36`. It checked
std on both pointer widths and both endiannesses. The audit tried strict
search at each hole, then used the old, checked proof where needed to
continue counting. There are **59 distinct affected obligations**.
Thirty-nine are logical source holes and twenty are implicit Core holes.
The same sites recur across targets. A single source edit may repair
several holes in one function, so this counts obligations rather than
edits. The trial leaves `linear` available.

| Logical source file | Affected lines and columns |
|---|---|
| `foundation/logical/mod.prvb` | `833:33`, `836:26`, `890:33`, `893:26`, `2181:17`, `2213:13`, `2249:13`, `2303:13` |
| `foundation/marker/drop.prvb` | `91:34`, `94:32` |
| `foundation/typed/typed.prvb` | `1352:5` |
| `std/arena_impl.prvb` | `277:27`, `282:5`, `2146:5` |
| `std/ascii/body.prvb` | `545:13` |
| `std/heap/heap_impl.prvb` | `6715:5`, `6821:38`, `6822:29`, `6884:44`, `6885:30`, `7078:17`, `8647:29`, `10211:46` |
| `std/lifetime/body.prvb` | `467:17`, `470:17` |
| `std/loans_impl.prvb` | `139:38`, `140:35`, `142:36`, `143:30`, `474:26`, `485:26` |
| `std/result.prvb` | `131:21`, `136:21`, `200:21`, `205:21` |
| `std/slice/body.prvb` | `2606:40`, `3386:13`, `5015:5`, `5169:5` |

The implicit sites in `std/prim.prvb` are identified by the declaration's
line and the elaborator's hole IDs.

| Declaration | Function | Affected hole IDs |
|---|---|---|
| `std/prim.prvb:8491` | `is_ascii_alphabetic` | 1 |
| `std/prim.prvb:8517` | `is_ascii_alphanumeric` | 1, 5 |
| `std/prim.prvb:8545` | `is_ascii_hexdigit` | 1, 5 |
| `std/prim.prvb:8573` | `is_ascii_whitespace` | 2, 10 |
| `std/prim.prvb:8631` | `is_ascii_punctuation` | 1, 5, 9 |
| `std/prim.prvb:14107` | `is_ascii_alphabetic` | 1 |
| `std/prim.prvb:14133` | `is_ascii_alphanumeric` | 1, 5 |
| `std/prim.prvb:14161` | `is_ascii_hexdigit` | 1, 5 |
| `std/prim.prvb:14189` | `is_ascii_whitespace` | 2, 10 |
| `std/prim.prvb:14245` | `is_ascii_punctuation` | 1, 5, 9 |

Three of 2,635 standalone litmus programs and two of 2,806 litmus
package entries change from acceptance to P0312. Of the package entries,
480 are pending syntax or lack a package body, and 2,326 were checked in
both modes.

| Changed case | Location |
|---|---|
| `litmus/gen-equiv-laws/catch-all-hypothesis.accept.prvb` | line 7 |
| `litmus/logic-hole/equal-snapshots-known.accept.prvb` | line 19 |
| `litmus/ops-try/two-successes.accept.prvb` | line 55 |
| `litmus-packages/proof-holes/facts-that-contradict.accept.json` | line 1 |
| `litmus-packages/try-blocks/two-successes.accept.json` | line 9 |

The checked entries under `examples/`, `packages/` and
`website/content/` showed no changed verdict. Eleven of those entries
already fail in the baseline, including the two allocator packages
whose C headers are absent. These checks cover source acceptance.
The private workloads were excluded.

The trial passed the explicit whole-arm `unreachable(_)`, the denied
premise, the case opened by the hole, and a directly known fact in an
inconsistent scope. It rejected the unrelated disjunction and the
implicit separation hole. The monitored change is paused for review of
the migration size. No existing decided example is edited here.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus-packages/inconsistent-facts/source-scope.reject.json`, `litmus-packages/inconsistent-facts/false-fact.reject.json`, `litmus-packages/inconsistent-facts/explicit-unreachable.accept.json`, `litmus-packages/inconsistent-facts/opened-by-hole.accept.json`, `litmus-packages/inconsistent-facts/denied-premise.accept.json`, `litmus-packages/inconsistent-facts/constructor-premise.accept.json`, `litmus-packages/inconsistent-facts/disjunction-premise.accept.json`, `litmus-packages/inconsistent-facts/bound-hypotheses.accept.json` |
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

Nikhil reviews this text before implementation. The compiler change
builds on the reduction of old search steps in #1036. The implementation
must verify the migration against decided examples and std, including
`lex_total`, and report how many source sites were actually changed.
[Implementation order](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8211220047)
