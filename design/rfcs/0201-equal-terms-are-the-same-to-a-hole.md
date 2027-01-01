# RFC 0201: Equal terms are the same to a hole

- **Status:** accepted
- **Issue:** issues/equal-terms-in-a-hole.md
- **Supersedes:** none

## Summary

Where the facts make two terms equal, `_` treats them as the same term, wherever they
occur in the goal and the facts. From `i === j` and `v[i] < 7` it proves `v[j] < 7`,
and from `x === y` it proves `x * z <= y * z`. Today it proves neither, because
`logic.hole.goal` says that no such equation rewrites a goal or a fact.

This adds one rule, `logic.hole.equal`, and amends the rules that said otherwise. It
covers four special cases that `_` has now. It adds no trust: the kernel checks the
proof, as it does today.

Nikhil chose this direction on 2026-12-30
([record](../decisions/equal-terms-are-the-same-to-a-hole.md)), and accepted this text at
02:58Z the same day, which authorizes a build that turns it on. A trial of it exists,
off by default, on the branch `claude/fact-table`. Every example below has run on that
trial with the outcome given here.

It reverses these decided points:

| Decided in | What it says | Now |
|---|---|---|
| RFC 0104, choice H8 | `a === c` from `a === b` and `b === c` in one step that does not chain | It chains |
| RFC 0104, "What is asked for by name" | Rewriting by `x === y` is not in `_` | `_` counts `x` and `y` as the same, so there is nothing to rewrite |
| RFC 0104, `logic.hole.goal` | `f(i, p) === f(j, q)` is not tried where `p` and `q` are proofs about `i` and `j` | Proofs are not compared |
| RFC 0110, "No rewriting" | `f(a) <= f(b)` does not follow from `a === b` | It does |
| RFC 0008, `logic.unfold.scope` | An equation with an `unfold!` in it does nothing by itself | It is a fact like any other |
| RFC 0120, `logic.eq.replace` | Replacing equals is asked for by a step | The steps stay, and most proofs no longer need them |

## Motivation

```proverb
fn at(v: &[u32], i: usize, j: usize)
    needs(@(i === j), @(i < v.len()), @(v[i] < 7))
{
    prove!(v[j] < 7);       // refused today
}
```

A reader sees that this holds. Today the programmer has to apply `subst` with the right
predicate, which says nothing about the program.

`_` does use equations already, each time by a rule of its own:

| Special case | Where it is said |
|---|---|
| `f(a) === f(b)` from `a === b`, as a goal | `logic.hole.goal` (RFC 0104) |
| `a === c` from `a === b` and `b === c`, one step only | `logic.hole.fact` (RFC 0104) |
| Equal models from equal snapshots | `logic.hole.fact` (RFC 0110) |
| Equal fields from equal structs | `logic.hole.fact` (RFC 0141) |

So `f(x) === f(y)` is proved and `f(x) <= f(y)` is not, and the rules promise a chain of
two equations and not one of three. Whether a goal needs a written proof depends on details
that no reader can be expected to know.

The second reason is speed. Each special case is a step that `_` tries in turn, for each
hole, by comparing the goal with every fact. One table that keeps equal terms together
answers all of them at once. That table applies equations everywhere: keeping it to the
places where today's rules allow an equation would be extra work, for a weaker `_`.

## Design

```proverb
logic fn f(n: Nat) -> Nat { n + 1 }
logic fn p(n: Nat) -> Prop { n === n }

// accepted
logic fn product(x: Nat, y: Nat, z: Nat, h: @(x === y)) -> @(x * z <= y * z) { _ }
logic fn call(x: Nat, y: Nat, h: @(x === y)) -> @(f(x) <= f(y) + 1) { _ }
logic fn carry(x: Nat, y: Nat, h: @(p(x)), e: @(x === y)) -> @(p(y)) { _ }
logic fn denied(x: Nat, y: Nat, h: @(p(x)), n: @(!p(y))) -> @(x !== y) { _ }
logic fn nested(x: Nat, y: Nat, h: @(f(x) === y), i: @(f(y) === x)) -> @(f(f(x)) === x) { _ }

// rejected
logic fn unknown(x: Nat, y: Nat, z: Nat, h: @(x === z)) -> @(f(x) <= f(y)) { _ }
logic fn inside(y: Nat, z: Nat, e: @(y === z), h: @(forall |x: Nat| f(x) <= y)) -> @(forall |x: Nat| f(x) <= z) { _ }
logic fn numbers(x: Nat, y: Nat, h: @(x <= y), k: @(y <= x)) -> @(f(x) <= f(y)) { _ }
logic fn opened(m: Nat, n: Nat, h: @(m === n)) -> @(p(n)) { _ }
```

### Which terms are the same

`logic.hole.equal` in [chapter 104](../../spec/104-proposed-proof-holes.md) has the
precise list. In short:

- An equation that is a fact makes its two sides the same.
- Equal parts make equal terms: calls, operators, fields and constructors. Proofs are
  not compared.
- Equal values of one constructor have equal fields, and values of two constructors are
  never equal.
- A field of a known constructor, a `match` or `if` on one, and arithmetic on known
  numbers are the same as their results.

This is congruence closure, which SMT solvers have used for decades, with the
constructor rules of Lean's `grind`.

### Where it stops

- **Only terms that are there**: those of the goal, of the facts, and the results just
  named. A result can name new terms, so the rule also has a fixed limit, 4,000 joins of
  two terms for each fact and each goal.
- **No definition is opened.** `p(n)` is not proved because its body holds. An equation
  that has the opened body in it, `p(n) === unfold!(p(n))`, is a fact like any other,
  and makes the two the same.
- **No `forall` fact is used at a value.** Which value to use is for the programmer to
  say.
- **Nothing under a binder is replaced**, except by a known value such as `y === 3`, as
  today. That is the body of a `forall`, an `exists` or a closure, an arm of a `match`
  and a branch of an `if`.
- **Arithmetic does not make terms the same.** From `x <= y` and `y <= x`, `linear`
  proves `x === y`, but `_` does not try that for every pair of numbers. It asks only for
  a goal `f(x) === f(y)`, as today.
- **`p <==> q` is not `p === q`.** Its two halves are used, as `logic.eq.replace` says.
- **Equal fields do not make two structs the same.** Two values `Point { .. }` that are
  written out are the same when their fields are; two variables are not.
- **`by linear` is as before.** It reads what is written. Only the arithmetic inside `_`
  counts equal terms as one.

### Why it fits the conditions of RFC 0104

`logic.hole.principle` asks that there is nothing to tell a step, and that it proves
nothing twice. RFC 0104 left rewriting out of `_` for two reasons: "Either direction is
possible, and the goal gets no smaller". Neither applies here. Nothing is rewritten, so
there is no direction to choose, and no new goal is left to prove.

### What changes for existing programs

No proof that `_` finds today is lost: the build keeps today's steps after the table, and
every accepted program in `litmus/` that passes today passes on the trial. Some written
proofs are no longer needed, and stay valid. Nine decided examples say that `_` refuses a
program that this RFC accepts:

| Example | Decided by |
|---|---|
| `litmus/logic-hole/equal-snapshots-no-rewrite.reject.prvb` | RFC 0110 |
| `litmus/unfold-term/equations-not-implicit.reject.prvb` | `logic.unfold.open` |
| `litmus/unfold-term/equations-not-implicit-variant-2.reject.prvb` | `logic.unfold.open` |
| `litmus-packages/logical-unfolding/equation-no-effect.reject.json` | RFC 0008 |
| `litmus-packages/proof-holes/equation-of-variables.reject.json` | RFC 0104 |
| `litmus-packages/proof-holes/through-two-values.reject.json` | RFC 0104 |
| `litmus-packages/proof-holes/argument-in-a-proof.reject.json` | RFC 0104 |
| `litmus-packages/without-rewrite/one-proof-only.reject.json` | RFC 0120 |
| `litmus-packages/without-rewrite/substitute-leaves-facts.reject.json` | RFC 0120 |

Each is now an `.accept` example of the same name. Compiler tests run most of them, so
those tests fail until the pull request that turns the rule on. The last two are about what `g.substitute()` replaces. That
does not change, but `check` after it now proves the goal anyway.

In three of them the programmer states `p(n) === unfold!(p(n))` and then needs `p(n)`.
The `unfold!` is written there, so nothing is opened behind their back.

### What it costs

Measured with the trial, which asks `linear` first, then the table, and today's steps
only where the table finds nothing. A clean compile on one core, in ms, with the table off
and on, on `main` d136334a46 plus the branch and one 4-core cloud machine
([details](https://claude.ai/artifact/FLLadGstJqLiCW9Ejz4sA4)):

| Program | Today | Trial |
|---|---|---|
| JSON | 538 | 330 |
| LZ4 | 376 | 287 |
| Hash map | 332 | 257 |
| Allocators | 220 | 176 |
| B+ tree | 158 | 146 |
| LevelDB port | 89 | 88 |

A goal with no proof costs more than today while the old steps are still tried after
the table. That ends when they are removed, which needs its own decision.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.equal` | `litmus-packages/equal-terms/inside-a-comparison.accept.json`, `litmus-packages/equal-terms/a-fact-about-an-equal-term.accept.json`, `litmus-packages/equal-terms/through-several-equations.accept.json`, `litmus-packages/equal-terms/unequal-terms.reject.json`, `litmus-packages/equal-terms/inside-a-forall-fact.reject.json`, `litmus-packages/equal-terms/inside-a-branch.reject.json`, `litmus-packages/equal-terms/a-function-given-by-an-equation.reject.json`, `litmus-packages/equal-terms/equal-only-by-arithmetic.reject.json`, `litmus-packages/equal-terms/equal-fields-of-two-structs.reject.json`, `litmus-packages/equal-terms/linear-by-name.reject.json`, `litmus-packages/proof-holes/argument-in-a-proof.accept.json`, `litmus-packages/proof-holes/equation-of-variables.accept.json`, `litmus-packages/proof-holes/through-two-values.accept.json`, `litmus-packages/logical-unfolding/equation-no-effect.accept.json`, `litmus-packages/without-rewrite/one-proof-only.accept.json`, `litmus-packages/without-rewrite/substitute-leaves-facts.accept.json` |
| `logic.hole.goal` | `litmus-packages/equal-terms/proofs-are-not-compared.accept.json`, `litmus-packages/equal-terms/a-known-value-in-a-forall-fact.accept.json`, `litmus-packages/equal-terms/unequal-terms.reject.json` |
| `logic.hole.principle` | `litmus-packages/equal-terms/inside-a-comparison.accept.json`, `litmus-packages/equal-terms/a-definition-stays-closed.reject.json` |
| `logic.unfold.open` | `litmus-packages/equal-terms/an-equation-with-an-opened-body.accept.json`, `litmus-packages/equal-terms/a-definition-stays-closed.reject.json` |
| `logic.unfold.scope` | `litmus-packages/equal-terms/an-equation-with-an-opened-body.accept.json`, `litmus-packages/equal-terms/a-definition-stays-closed.reject.json` |
| `logic.eq.replace` | `litmus-packages/equal-terms/a-fact-about-an-equal-term.accept.json`, `litmus-packages/equal-terms/one-proposition-for-an-equivalent.reject.json` |

Chapter 104 also changes the text that `logic.eq.use`, `logic.hole.fact` and
`logic.hole.linear` will get. Their text in chapter 5 stays as it is until the build.
The paragraphs of `logic.hole.fact` on snapshots (RFC 0110) and struct fields (RFC 0141)
stay too: both are instances of the new rule, and still true.

## Reworded rules

Only the lists of amendments at the end of chapters 104 and 120 change here. The checker
counts them as part of the rule before them.

| Rule |
|---|
| `logic.hole.ruled-out` |
| `syntax.lex.rewrite` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | `_`, and so `needs`, `gives`, `v[i]` and arithmetic, need fewer written proofs. A contract can state one equation where it stated each consequence |
| Ownership and permissions | None: the facts are about models |
| Erasure and runtime behavior | None: proofs are erased |
| Modules, compilation and caching | The table is built for a function's facts and extended at each hole. The times are above |
| C interoperability | None |
| Diagnostics | A refused goal is reported as before |
| Trust model and Lean model | None: the proof is written out and the kernel checks it. The Lean model has no proof search |

## Alternatives

- **Keep today's rules and give the table their limits.** It would have to remember, for
  each equation, in which places it may be used. That is more code than the rule needs,
  and it was not built, so what would be left of the gain is not known.
- **Add only the cases that programs ask for**, as RFC 0110 and RFC 0141 did. Each is one
  more step that every hole tries, and one more limit to know.
- **A strategy that the programmer names**, as `by congruence`. The goals are the ones
  where nobody would expect to write a proof, and `_` would still need its own steps.

## Prior art

- Nelson and Oppen, "Fast Decision Procedures Based on Congruence Closure" (1980), and
  Downey, Sethi and Tarjan, "Variations on the Common Subexpression Problem" (1980).
- Nieuwenhuis and Oliveras, "Proof-Producing Congruence Closure" (2005): how to keep
  enough with each step to write the proof out afterwards, which the trial does.
- Lean's `grind` and `cc` do the same for Lean's terms, constructors included. `grind`
  also uses `forall` facts at values it finds by patterns, and this rule does not.
- Dafny, Verus and F* get it from Z3 for every goal.

## Unresolved questions

None blocks the rule. Two things are left for the build, and the second goes to Nikhil
before it is done:

1. The trial proves 98% of the goals of six programs that `linear` leaves, and about 97%
   of std's 5,750. The rest go to today's steps, which prove them by other rules, such as
   opened definitions inside std. The build turns the table on with those steps behind it.
   It also brings the trial in line where it accepts
   more than the rule: it uses an equation in an arm that binds nothing, for an `Option`,
   and it asks `linear` for the arguments of a predicate.
2. Which of today's steps can be removed. That is shown with numbers, step by step.

The build is verified by this RFC's examples as compiler tests, by all existing tests
with the table on, and by the kernel, which checks each proof that the table writes.
