# RFC 0201: Equal terms are the same to a hole

- **Status:** draft
- **Issue:** issues/equal-terms-in-a-hole.md
- **Supersedes:** none

## Summary

Where the facts make two terms equal, `_` treats them as the same term, wherever they
occur in the goal and the facts. From `i === j` and `v[i] < 7` it proves `v[j] < 7`,
and from `x === y` it proves `x * z <= y * z`. Today it proves neither, because
`logic.hole.goal` says that no such equation rewrites a goal or a fact.

This adds one rule, `logic.hole.equal`, and amends the rules that said otherwise. It
replaces four special cases that `_` has now by one rule. It adds no trust: the kernel
checks the proof, as it does today.

Nikhil chose this direction on 2026-12-30
([record](../decisions/equal-terms-are-the-same-to-a-hole.md)). Accepting the RFC
settles the rule's text and authorizes a build that turns it on. A trial of it exists,
off by default, on the branch `claude/fact-table`. Every example below has run on that
trial with the outcome given here, and `main` refuses each file that is to be accepted.

It reverses one decided point: RFC 0110's "No rewriting".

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
- Equal parts make equal terms: calls, operators, fields, constructors, `match`.
- Equal values of one constructor have equal fields, and values of two constructors are
  never equal.
- A term is the same as what it evaluates to at the known values of its parts.

This is congruence closure, which SMT solvers have used for decades, with the
constructor rules of Lean's `grind`.

### Where it stops

- **Only terms that are there.** The goal, the facts and what those evaluate to. `_`
  makes up no term, so the work ends, and it is close to linear in the size of those
  terms.
- **No definition is opened.** `p(n)` is not proved because its body holds. An equation
  that has the opened body in it, `p(n) === unfold!(p(n))`, is a fact like any other,
  and makes the two the same.
- **No `forall` fact is used at a value, and nothing inside one is replaced.** Which
  value to use is for the programmer to say.
- **Arithmetic does not make terms the same.** From `x <= y` and `y <= x`, `linear`
  proves `x === y`, but `_` does not try that for every pair of numbers. It asks only
  where the form of the goal names the pair, as `f(x) === f(y)` does today, and as `p(y)`
  does where `p(x)` is a fact.
- **Equal fields do not make two structs the same.** Two values `Point { .. }` that are
  written out are the same when their fields are; two variables are not.

### Why it fits the conditions of RFC 0104

`logic.hole.principle` asks that there is nothing to tell a step, and that it proves
nothing twice. RFC 0104 left rewriting out of `_` for two reasons: "Either direction is
possible, and the goal gets no smaller". Neither applies here. Nothing is rewritten, so
there is no direction to choose, and no new goal is left.

### What changes for existing programs

No proof that `_` finds today is lost. Some written proofs are no longer needed, and
stay valid. Three decided examples say that `_` refuses a program that this RFC accepts.
Their outcome changes in the pull request that turns the rule on, since a compiler test
runs them:

| Example | Decided by |
|---|---|
| `litmus/logic-hole/equal-snapshots-no-rewrite.reject.prvb` | RFC 0110, "No rewriting" |
| `litmus/unfold-term/equations-not-implicit.reject.prvb` | `logic.unfold.open` |
| `litmus/unfold-term/equations-not-implicit-variant-2.reject.prvb` | `logic.unfold.open` |

The last two state `relation(n) === unfold!(relation(n))` and then need `relation(n)`.
The programmer has written the `unfold!`, so nothing is opened behind their back.

### What it costs

Measured with the trial, which asks `linear` first, then the table, and today's steps
only where the table finds nothing. A clean compile on one core, in ms:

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
| `logic.hole.equal` | `litmus-packages/equal-terms/inside-a-comparison.accept.json`, `litmus-packages/equal-terms/a-fact-about-an-equal-term.accept.json`, `litmus-packages/equal-terms/through-several-equations.accept.json`, `litmus-packages/equal-terms/unequal-terms.reject.json`, `litmus-packages/equal-terms/inside-a-forall-fact.reject.json`, `litmus-packages/equal-terms/equal-only-by-arithmetic.reject.json`, `litmus-packages/equal-terms/equal-fields-of-two-structs.reject.json` |
| `logic.hole.goal` | `litmus-packages/equal-terms/proofs-are-not-compared.accept.json`, `litmus-packages/equal-terms/unequal-terms.reject.json` |
| `logic.hole.principle` | `litmus-packages/equal-terms/inside-a-comparison.accept.json`, `litmus-packages/equal-terms/a-definition-stays-closed.reject.json` |
| `logic.unfold.open` | `litmus-packages/equal-terms/an-equation-with-an-opened-body.accept.json`, `litmus-packages/equal-terms/a-definition-stays-closed.reject.json` |

Chapter 104 also changes the text that `logic.eq.use` and `logic.hole.fact` will get.
Their text in chapter 5 stays as it is until the build.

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

1. The trial proves 98% of the goals of six programs that `linear` leaves, and about 95%
   of std's. The rest go to today's steps. The build turns the table on with those steps
   behind it, and changes the three examples above.
2. Which of today's steps can be removed. That is shown with numbers, step by step.

The build is verified by this RFC's examples as compiler tests, by all existing tests
with the table on, and by the kernel, which checks each proof that the table writes.
