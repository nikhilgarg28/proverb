# RFC 0104: What a proof hole may do

- **Status:** accepted
- **Issue:** issues/proof-holes.md
- **Supersedes:** none

## Summary

A hole `_`, written or left by an operation, finds easy proofs by itself. This
RFC says what "easy" means, with two conditions that every step of a hole meets:

1. **There is nothing to tell it.** The goal and the facts give the step, so
   there is no definition, lemma, value or case for the programmer to name.
2. **It proves nothing twice.** What is left to prove is a part of what there was,
   and never one goal several times under different facts.

Everything else is a strategy, which the programmer asks for by name
([RFC 0101](0101-proof-strategies.md)). One thing that `_` does today fails the
second condition: proving a goal once in each case of a fact `p || q`, or of a
fact that is an `if`. `_` stops doing that, and instead uses such a fact where one
of its sides is ruled out by the other facts. Four steps that meet both
conditions are new: `f(a) === f(b)` from `a === b`, `b === a` from `a === b`,
`a === c` from `a === b` and `b === c`, and `p` from `decide!(p) === true`. The RFC
also lists the steps that the compiler takes and the specification does not mention.

By RFC 0101 a hole asks for the strategy `check`, so this RFC says what `check`
does. The owner accepted both on 2026-12-23
([record](../decisions/rfc-0104-accepted.md)).

It extends the owner's decision of 2026-12-19, that
[only the programmer splits on an enum or struct value](../decisions/explicit-value-cases.md),
to every fact. It depends on RFC 0101. Accepting it authorizes a build. Nothing is
implemented; a trial build measured the effect, and the last section says how.

### The choices

The owner made them on 2026-12-23. They are on
[proof-holes](../../issues/proof-holes.md) with their alternatives. H6 was whether to
accept this RFC.

| # | Choice | Chosen |
|---|---|---|
| H1 | What decides whether a step is in `_` | The two conditions, as a rule |
| H2 | Whether `_` splits on a fact | No, but it takes the side that is left when the other is ruled out |
| H3 | Whether `_` proves a goal that is an `if` in both branches | Yes, since they are parts of the goal |
| H4 | How the programmer splits on a fact | By an `if` on its condition, or a `match` on its proof |
| H5 | What becomes of steps the specification does not mention | They get rules |
| H7 | Whether `_` proves `f(a) === f(b)` from `a === b`, and reads an equation both ways | Yes |
| H8 | Whether `_` proves `a === c` from `a === b` and `b === c`, as it does for `==` | Yes, in one step that does not chain |
| H9 | Whether `_` reads `decide!(p) === true` as `p`, and `decide!(p) === false` as `!p` | Yes, as facts and as goals |

## Motivation

`logic.hole` says that a hole "tries exactly three things": a known fact,
`compute` and `linear`. The compiler tries 25 kinds of step before the last two.
Most are ways to read a fact and are covered by `logic.hole.fact`. Others have a
rule elsewhere: known values in chapter 39, the first arm of a `match` in chapter
84, written unfoldings in chapter 22. Proving a `forall` goal for a new variable has
none, nor has putting a known value into a fact. Nothing says which further steps
would be welcome.

A step that splits on a fact is of another kind than the rest:

```
logic fn small(x: Nat, h: @(x === 1 || x === 2)) -> @(x <= 2) { _ }
```

Here the hole proves `x <= 2` twice. With a second such fact in scope it may prove
it four times, whether or not that fact has to do with the goal. When it fails,
the programmer sees the goal and not the case that failed. An `if` in the proof
says which split is meant, and gives each case an error of its own:

```
logic fn small(x: Nat, h: @(x === 1 || x === 2)) -> @(x <= 2) {
    if decide!(x === 1) { _ } else { _ }
}
```

## Design

### What stays, and why

| Step | Nothing to tell it | Nothing twice |
|---|---|---|
| A known fact, or a part of one | Yes | Yes |
| Taking the goal apart by its form | Yes | Yes: `&&` leaves two different goals |
| Putting in a known value, `x === 3` or `m === Some(x)` | Yes: one direction, and `x` or `m` is gone | Yes |
| Reading `a === b` as `b === a` | Yes | Yes |
| `x.f === y.f` from `x === y`, for structs | Yes: the goal or a fact reads the field `f` | Yes: nothing is left to prove |
| `f(a) === f(b)` from `a === b` | Yes: the goal has `f` in it | Yes: one equation for each argument |
| `a === c` from `a === b` and `b === c` | Yes: the facts have `b` in them | Yes: nothing is left to prove |
| Reading `decide!(p) === true` as `p`, and `=== false` as `!p` | Yes | Yes |
| `compute` | Yes | Yes: it evaluates what is written |
| `linear` | Yes | It splits, but 3 times at most |

`linear` is a solver, so it meets the stricter test for one. It needs no input and
its limits are fixed (`logic.hole.linear`). And the language itself asks for what
it proves: `a + b`, `v[i]` and the `needs` of a call are obligations at places
where nobody writes a proof. A solver for lists or for bits would not pass this
last test, however useful, and would be a step with a name.

### What is asked for by name

| Step | Why it is not in `_` |
|---|---|
| Opening a definition, using a lemma | The programmer says which |
| Using a `forall` fact at a value | The programmer says which value |
| Rewriting by `x === y` | Either direction is possible, and the goal gets no smaller |
| Going through more than one middle value | The search would be over chains of facts. Numbers are an exception, by `linear` |
| Splitting on a fact | It proves the goal once for each case |

All but the last are so today.

### A side that is ruled out

Without any use of such facts, ordinary code would stop working:

```
for i in 0usize..8usize { s = s.wrapping_add(v[i]); }
```

What the loop knows of `i` is `Range`'s `step`, an `if`: either `start < end` and
the item is `Some(start)`, or the item is `None`. In the body the item is
`Some(i)`, so the second branch contradicts a fact. Only one branch is left, there
is nothing to tell the hole, and the goal is proved once. The same is true of
`!done === false` after `while !done { .. }`.

So `logic.hole.ruled-out` uses a fact whose other side is contradicted. The
contradiction is looked for without this rule, and what it gives is a fact like any
other, for the next round. Each round settles at least one fact, so there are at
most as many rounds as facts.

The test for a contradiction does not use the rule again. So `r` is not proved
from `p || q`, `p ==> r` and `q ==> r`: assuming `!r`, each side of `p || q` is
impossible, but seeing that takes `p || q` apart. Such a goal needs both cases, and
the programmer writes them. Using the rule inside its own test would accept it, and
the work would grow exponentially: a trial that did took 4 seconds for 6 facts
`p || q` and an unprovable goal, and over 55 seconds for 7.

### A goal that is an `if`

`if c { p } else { q }`, as a proposition, says the same as
`(c ==> p) && (!c ==> q)`. Its two halves are parts of the goal, and each is proved
once. This stays in `_` (H3). An `if` inside a value, as in `max(a, b) >= a`
once `max` is open, is not a part of the goal in this sense, and `_` leaves it, as
it does today.

### Equal arguments

`congr` in std gives `f(a) === f(b)` from `a === b` for an `f` that the programmer
writes. When `f(a) === f(b)` is the goal, `f` is known, so there is nothing left to
write:

```
logic fn one(x: Nat, y: Nat, h: @(x === y)) -> @(square(x) === square(y)) { _ }
```

The step comes last, because the goal may hold where the arguments differ:
`first(x, a) === first(x, b)` holds when `first` ignores its second argument, and
`_` does not find that, since it opens no definition. It leaves a call alone where a
proof about an argument that differs is an argument too, since the two proofs then
have different types; `rewrite` or `g.substitute()` handles it. Going the other way, from
`a === b` to `f(a) === f(b)` as a new fact, is not a step, since any `f` would do.
One such `f` is fixed by the language, the model of a value: RFC 0110 made that a
step, from equal snapshots to equal models. Another is a field that the goal or a
fact already reads. The owner added that step on 2026-12-25
([record](../decisions/equal-structs-have-equal-fields.md)), when the build of RFC
0115 showed that no contract about an object behind an `Own` could be proved by `_`
without it: an accessor says which object it lends, and the contract speaks of a
field of that object.

With `sym` read off the facts too, most uses of `congr` and `sym` for a goal can be
`_`. `subst` and `rewrite` stay with the programmer.

### The laws of `==`

`logic.hole.laws`, which the owner decided on 2026-12-19, proves a goal `a == c`
from facts `a == b` and `b == c`, in one step and without chaining. The same step for
`===` meets both conditions: the facts give `b`, as a fact `p ==> q` gives the premise
to look for. So `===` gets it (H8), and the two equalities are used alike:

```
logic fn third(a: List<Nat>, b: List<Nat>, c: List<Nat>, h: @(a === b), k: @(c === b)) -> @(a === c) { _ }
```

It looks at pairs of facts, and does not use what it proves for another round, so
`a === d` from three equations is left to a strategy.

### A condition that `decide!` decided

An `if` on `decide!(p)` gives the fact `decide!(p) === true` in one branch and
`decide!(p) === false` in the other (`logic.if`). Where `p` is a comparison, or
the `!` of one, `_` reads it as `p` or `!p` today. Where `p` is made of others by `&&`,
`||`, `==>` or `<==>`, it does not. Only `||` works, because trying both of its cases
also finds it. Without that, the second line here would stop working:

```
if decide!(x < 3 || x > 10) {
    _                                  // needs `x < 3 || x > 10`
} else { .. }
```

By H9 the condition is a fact in the form it was written in, whatever `p` is made
of. As a goal, `decide!(p) === true` is proved from `p`. It is one reading of one
fact, so it meets both conditions. It matters more with this RFC than without, since
a split that `_` no longer makes is written as an `if` on such a condition.

### What to write instead of a split

A split on a condition that can be decided is an `if` in the proof, and one on an
enum value is a `match`, both as today. A fact `p || q` between propositions that
cannot be decided has no such form today. It gets the one that a declared
proposition has, a `match` on the proof (`logic.prop.match`):

```
logic fn swapped(p: Prop, q: Prop, h: @(p || q)) -> @(q || p) {
    match h {
        Or::Left @ a => _,
        Or::Right @ b => _,
    }
}
```

This RFC adds no rule for it. RFC 0070, which gives the core its declared
propositions, makes `p || q` one of them (`logic.prop.or`), and records the
decision. Until that is built, `g.search(names!())` covers such a proof, because it
splits on facts by itself (`logic.strategy.search`).

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.principle` | `litmus-packages/proof-holes/forall-goal.accept.json`, `litmus-packages/proof-holes/if-goal.accept.json`, `litmus-packages/proof-holes/known-value.accept.json`, `litmus-packages/proof-holes/cases-by-hand.accept.json`, `litmus-packages/proof-holes/solver-with-no-input.accept.json`, `litmus-packages/proof-holes/equal-arguments.accept.json`, `litmus-packages/proof-holes/through-a-third.accept.json`, `litmus-packages/proof-holes/opened-by-hand.accept.json`, `litmus-packages/proof-holes/forall-fact.reject.json`, `litmus-packages/proof-holes/if-in-a-value.reject.json`, `litmus-packages/proof-holes/equation-of-variables.reject.json`, `litmus-packages/proof-holes/two-cases.reject.json`, `litmus-packages/proof-holes/both-branches.reject.json`, `litmus-packages/proof-holes/constructors-not-listed.reject.json`, `litmus-packages/proof-holes/equal-for-another-reason.reject.json`, `litmus-packages/proof-holes/goal-from-either-side.reject.json`, `litmus-packages/proof-holes/swapped-sides.reject.json` |
| `logic.hole.goal` | `litmus-packages/proof-holes/goal-taken-apart.accept.json`, `litmus-packages/proof-holes/forall-goal.accept.json`, `litmus-packages/proof-holes/if-goal.accept.json`, `litmus-packages/proof-holes/known-value.accept.json`, `litmus-packages/proof-holes/decided-condition.accept.json`, `litmus-packages/proof-holes/equal-arguments.accept.json`, `litmus-packages/proof-holes/known-value-in-a-fact.accept.json`, `litmus-packages/proof-holes/if-in-a-value.reject.json`, `litmus-packages/proof-holes/equation-of-variables.reject.json`, `litmus-packages/proof-holes/constructors-not-listed.reject.json`, `litmus-packages/proof-holes/equal-for-another-reason.reject.json`, `litmus-packages/proof-holes/argument-in-a-proof.reject.json`, `litmus-packages/proof-holes/record-by-its-fields.reject.json` |
| `logic.hole.ruled-out` | `litmus-packages/proof-holes/other-side.accept.json`, `litmus-packages/proof-holes/ruled-out-in-turn.accept.json`, `litmus-packages/proof-holes/cases-by-hand.accept.json`, `litmus-packages/proof-holes/branch-ruled-out.accept.json`, `litmus-packages/proof-holes/range-index.accept.json`, `litmus-packages/proof-holes/negated-bool.accept.json`, `litmus-packages/proof-holes/decided-side-ruled-out.accept.json`, `litmus-packages/proof-holes/bool-ruled-out.accept.json`, `litmus-packages/proof-holes/two-cases.reject.json`, `litmus-packages/proof-holes/both-branches.reject.json`, `litmus-packages/proof-holes/decided-two-cases.reject.json`, `litmus-packages/proof-holes/goal-from-either-side.reject.json`, `litmus-packages/proof-holes/swapped-sides.reject.json` |
| `logic.hole` | `litmus-packages/proof-holes/goal-taken-apart.accept.json`, `litmus-packages/proof-holes/solver-with-no-input.accept.json`, `litmus-packages/proof-holes/opened-by-hand.accept.json`, `litmus-packages/proof-holes/two-cases.reject.json` |
| `logic.hole.fact` | `litmus-packages/proof-holes/other-side.accept.json`, `litmus-packages/proof-holes/negated-bool.accept.json`, `litmus-packages/proof-holes/decided-condition.accept.json`, `litmus-packages/proof-holes/decided-side-ruled-out.accept.json`, `litmus-packages/proof-holes/equation-reversed.accept.json`, `litmus-packages/proof-holes/through-a-third.accept.json`, `litmus-packages/proof-holes/known-value-in-a-fact.accept.json`, `litmus-packages/proof-holes/facts-that-contradict.accept.json`, `litmus-packages/proof-holes/two-cases.reject.json`, `litmus-packages/proof-holes/decided-two-cases.reject.json`, `litmus-packages/proof-holes/through-two-values.reject.json`, `litmus-packages/proof-holes/goal-from-either-side.reject.json`, `litmus-packages/equal-structs/fields-that-are-read.accept.json`, `litmus-packages/equal-structs/another-field.reject.json`, `litmus-packages/equal-structs/one-equal-field.reject.json` |
| `logic.hole.narrow` | `litmus-packages/proof-holes/cases-by-hand.accept.json`, `litmus-packages/proof-holes/forall-fact.reject.json` |
| `logic.eq.use` | `litmus-packages/proof-holes/equal-arguments.accept.json`, `litmus-packages/proof-holes/through-a-third.accept.json`, `litmus-packages/proof-holes/known-value-in-a-fact.accept.json`, `litmus-packages/proof-holes/through-two-values.reject.json` |

The amendments to `logic.hole.length`, `logic.hole.laws` and `elab.hole` change only
how they refer to the steps, so they have no examples of their own.

Two decided examples change with this RFC. `litmus/logic-hole/or-fact-cases.accept.prvb`,
from RFC 0047, asked whether a hole reads a `||` fact case by case. Two of its
lemmas need two cases, and each now has an `if`.
`litmus/unfold-term/signature-restated.accept.prvb`, from RFC 0046, copies `Range` from
std, and its lemma `within_step` has an `if`, as std's needs; what it asks about stays
the same.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. RFC 0110, accepted since this was first written, lets a fact `snap!(a) === snap!(b)` give `a === b`. That meets both conditions, and as a sentence of `logic.hole.fact` it stays as it is. |
| Contracts, logic and proofs | A lemma whose proof is `_` and needs two cases gets an `if`, a `match` or a strategy. Contracts mean the same. |
| Holes left by operations | They take the same steps. A bounds proof in a `for` over a range still needs nothing written, by `logic.hole.ruled-out`. |
| Loops and contracts | The facts of a loop are used as now: `while !done` gives `done === true` after it. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: proofs are erased. |
| Modules, compilation and caching | A proof that was found stays valid, so a stored one needs no new search (`logic.hole.store`). |
| C interoperability | None. |
| Diagnostics | Where a hole fails, and its goal holds in each case of a fact with two open sides, P0312 names the fact and suggests an `if` on its condition. |
| Trust model and Lean model | None: the kernel checks what a hole finds. |

## Alternatives

- **Keep splitting** (H2 (b)). No program changes. The hole goes on proving goals
  several times, with nothing to say when it stops.
- **Split at most 3 times** (H2 (c)), as `linear` does. The work is bounded, and
  no program measured would change. The programmer cannot tell which 3 splits
  were tried, and one more fact in scope can use them up.
- **Never use such a fact** (H2 (d)). This is the simplest rule. It breaks 7 of the
  648 programs measured, among them `for i in 0..8 { v[i] }` and `while !done`.
- **Facts and evaluation only** (H1 (c)). `linear` would then be written at every
  `a + b` and `v[i]` that needs arithmetic.
- **A list with no reason given**, as now. Each new step is then argued by itself.
- **No step for equal arguments** (H7 (b)) or for a third value (H8 (b)). `_` stays
  smaller by three steps, and the programmer goes on writing `congr`, `sym` and
  `trans` where the goal and the facts say which.
- **Leave `decide!(p)` as it is** (H9 (b)). `_` stays smaller by one step. A branch of
  `if decide!(p || q)` would have to split again on what its condition says.
- **A step `split_fact` of strategies** (H4 (a)). It needs no syntax, but takes
  the newest fact that has two sides, and the programmer cannot say which.

## Prior art

Lean proves the bound of `a[i]` with a fixed short list: a hypothesis, `trivial`,
`simp +arith` and `omega`, its linear arithmetic
([`get_elem_tactic`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Tactics.lean)).
It splits on no hypothesis outside `omega`. Users may extend that list for all
code after it, which this RFC does not allow. In other proofs Lean finds nothing
unless a tactic is named. Using a clause when all sides but one are ruled out is
unit propagation, which SAT solvers do between the splits they choose.

## Unresolved questions

No choice of this RFC is open. The spelling of the arms of `p || q`, `Or::Left` and `Or::Right`, is RFC 0070's to
settle.

Implementation: first the changes in std, then the steps in
elaboration, with an error that names the fact. Verification: the examples, all
of std and the litmus programs with the same core output but for the proofs
listed below, and `xtask bench` for elaboration.

The step from a fact `p ==> q` to the goal `p` can go in circles, as it can today:
5 propositions with all 20 implications between them, and a goal that does not
follow, take over 55 seconds in both. The build should remember which goals it is
proving and which have failed. That changes no answer.

### What has been run

Trial builds of the compiler, not in this pull request, ran the search as this
RFC says. The programs are std, the litmus programs and the examples.

| | Number | `_` as now | Never uses a fact with two sides | This RFC without H9 | This RFC |
|---|---|---|---|---|---|
| std, proofs per target | 1,933 | all | 40 not found | 38 not found | 12 not found |
| Programs that the compiler accepts | 648 | all | 7 refused | 3 refused | 2 refused |

The 12 are one lemma, `within_step` of `Range`, which std writes for 12 integer types.
Without H9, the overflowing operations of the signed integers (24) and two proofs
about `bool` need a split too. The 2 programs are the decided examples named above.
Without the sentence on `bool` values in `logic.hole.ruled-out`, more proofs of std
and more programs are refused. None of the 1,393 programs that the compiler refuses
now is accepted.

**It does not change the time to check std.** The search for std's proofs, on its
four targets, was timed three times each way, in turn. Single runs of the same
compiler differed by up to 3 s, so the figures take each proof's fastest run:

| | `_` as now | This RFC without H9 |
|---|---|---|
| The 7,580 proofs that both find | 18.96 s | 18.95 s |
| The 152 that need a split | 3.53 s | 3.73 s |

The second row goes away when those proofs get their split. With H9 and the splits
written, the whole check of std was timed four times each way, in turn. The fastest
run took 25.7 s, and 25.8 s as now. The slowest took 30.2 s and 29.4 s. Two ways to save
repeated work were tried: keeping the proof that a side is impossible, and
remembering the sides already tested. Neither saved measurable time. The search is
about 18% of the time to check std. The reason for the change is that the rule can
be stated, not speed.

The 33 examples were run too. The trial agrees with all of them. Today's compiler
agrees with 23. The other 10 are the changes: `two-cases`, `both-branches`,
`goal-from-either-side` and `swapped-sides` need two cases, and `equal-arguments`,
`equation-reversed`, `through-a-third`, `bool-ruled-out`, `decided-condition` and
`decided-side-ruled-out` have proofs that it does not find.
