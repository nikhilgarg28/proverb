# RFC 0101: Proof strategies are logic fns

- **Status:** proposed
- **Issue:** issues/proof-strategies.md
- **Supersedes:** none

## Summary

A proof may be found by a strategy, which is an ordinary `logic fn` from a
goal to a proof or nothing. The programmer composes strategies from small
steps, names the ones worth reusing, and asks for one where it is needed:

```
prove!(a <= max(a, b)) by |g: Goal| g.open(names!(max)).split(|yes| yes.linear(), |no| no.linear())
```

The compiler runs the strategy while it checks the program, and the kernel
checks the proof that comes back. Nothing is added to what is trusted, and
nothing of the strategy is left at run time. A hole `_` finds what it finds
today. That search is now a strategy too, `check`, and `_` runs no other, so code
that names none pays nothing.

This RFC adds chapter 101. `compute` and `linear`, until now two named
procedures, become strategies like any other. It amends the rules about them,
those that say only `unfold!` opens a body, and the one that says what a
declaration depends on. Accepting it authorizes a build. Nothing is
implemented on `main`. A spike, pull request 455, has run the examples; the
last section says which it gets wrong.

### The choices

The owner chose these on 2026-12-23, one at a time. The options and reasons are on
[proof-strategies](../../issues/proof-strategies.md). Accepting the RFC (S11) is
open.

| # | Choice | Chosen |
|---|---|---|
| S1 | What marks a strategy | Its type, `Goal -> Option<Proof>`; no new word |
| S2 | How to ask for "whatever is due here" | `prove!(_) by ..` |
| S3 | What is public in `Goal` and `Proof` | Nothing but the steps that make them, `want()` and `facts()` |
| S4 | Whether a strategy may look inside a proposition | Yes, by `match` on `Term`, which may gain forms |
| S5 | Where definitions and lemmas are named | At the proof only |
| S6 | Whether the large search `search` is a step | Yes, with its order left open |
| S7 | What a strategy returns | `Option<Proof>` |
| S8 | Whether a strategy of one crate runs in another | Only one of std. Once `open logic fn` exists (RFC 0063), also one that its author marks `open` |
| S9 | Which steps are written in Rust | Those that search or rewrite; a step that takes a strategy is in Proverb |
| S10 | What the steps are called | As in Lean where a step does the same thing, and otherwise a short name of its own |

## Motivation

The rule that `_` tries three things and nothing else keeps checking fast and
predictable. It also means that every other step is written out. In the
resolver of pull request 438, a 31-line function has 291 lines of proof. Of
its 262 lines of lemmas, 94 only open or close a definition or an `if`, and 21
only carry a fact along an equation. The same theorem takes 67 lines by hand in
Lean.

```
logic fn max(a: Nat, b: Nat) -> Nat { if decide!(a <= b) { b } else { a } }

logic fn max_is_above(a: Nat, b: Nat) -> @(a <= max(a, b)) {
    rewrite max(a, b) => unfold!(max(a, b));
    if decide!(a <= b) { _ } else { _ }
}
```

Every lemma about a definition with an `if` has this shape. Today there is no
way to say it once and use it again, because a proposition cannot be given to
a function that looks at it. Making `_` do more would slow down every proof,
the ones that need nothing more included.

## Design

### Steps, in the order the programmer chooses

A strategy starts from the goal and applies steps. Some steps return a new
goal; the others finish it.

```
logic fn size_append(xs: List<Nat>, ys: List<Nat>) -> @(size(append(xs, ys)) === size(xs) + size(ys)) {
    match xs {
        List::Nil => prove!(_) by |g: Goal| g.simplify(names!(append, size)).linear(),
        List::Cons(_x, rest) => {
            let ih = size_append(rest, ys);
            prove!(_) by |g: Goal| g.simplify(names!(append, size)).linear()
        }
    }
}
```

The programmer still writes the induction: the `match`, and the recursive call
whose result is the hypothesis. `prove!(_)` takes its proposition from the
place, as `assume!(_)` does, so an arm need not repeat it.

### `compute`, `linear` and `check`

Until now `by` took a proof or one of two procedures, which the specification
describes as anything that takes a goal and the facts in scope and returns a
proof or fails. That is what a strategy is, so there is one word for both, and
one rule: after `by` comes a proof or a strategy, and the type says which.
`by linear` reads as before, and `a + b by my_strategy` works in the same way.

A hole has a meaning of the same kind. `_` is `prove!(_) by check`, and so is
every proof that is not written: `prove!(P)`, `a + b`, `v[i]` and the `needs` of a
call. What `check` does is what `logic.hole` says, and there is no second
definition. In a strategy, `g.simplify(names).check()` changes the goal and then
does what `_` would do with it.

The three names are now ordinary ones, in the prelude. A module that declares its
own `compute` hides the strategy, so `by compute` means its own. One decided
example does so, and would change; it is listed under Rules.

### A strategy of one's own

A sequence worth repeating becomes a `logic fn`. It is called, passed and
documented like any other, and needs no attribute.

```
/// The step of an induction on a list: compute, use the hypothesis, compute.
logic fn step(g: Goal, names: List<Name>) -> Option<Proof> {
    g.simplify(names).substitute().simplify(names).check()
}
```

A step for `&&`, `forall`, `==>` or an `if` takes a strategy for what is left,
so no case can be forgotten. Trying one thing after another is `or_else`, and
repeating is recursion.

### Why the goal is data

A `logic fn` cannot look inside a proposition. The logic treats equivalent
propositions as equal, so no function may tell `p && q` from `q && p`. A `Goal`
therefore holds a description of the proposition, `Term`, on which a strategy
may `match`. A `Proof` is a description too. Neither is evidence of anything:
the compiler builds a proof from the description, and the kernel checks that.

The fields of `Goal` and `Proof` are private (S3). A strategy then cannot write
down a wrong proof by accident, and the compiler can change how it describes
proofs without breaking programs. The cost is that a strategy can do only what
some step does. The review of this draft found one such case, using a fact
`forall |x: A| ..` at a chosen value, and `fact.specialize(t)` was added for
it. `Term` is the part a strategy may read (S4). It will gain forms, so a
`match` on it needs an arm for the rest.

### Names

`names!(max, append)` lists what a strategy may open or use. It is written at
the proof and handed on as a parameter (S5), so a reader sees there everything
the proof depends on. A strategy that needs more than the goal takes it as further
parameters, and is called in a closure. A name cannot open more than `unfold!`
could at the same place, and a lemma cannot use itself through its names. The cost
is that a strategy for lists cannot bring the lemmas of lists with it: each use
lists them. In the spike 63 of 71 lists had at most two names, and the longest had
five. Names inside a strategy can be allowed later without breaking a program.

### What is in Rust

All steps are in `std::proof` and are called alike. Those that search or
rewrite are declared there without a body, and the compiler runs them in Rust
(S9): `check`, `compute`, `linear`, `search`, `open`, `simplify`,
`learn` and `substitute`. `or_else` and the steps that take a strategy, `split`,
`by_cases`, `and` and `intro`, are written in Proverb. They do little
work, and show how a step is made.

A version of `simplify` in Rust was measured in the spike. The 45 proofs that
take steps one by one took 5.0 ms each on average, against 6.9 ms with
`simplify` in Proverb, and all still check. Neither version is trusted. The
cost is that the source of `simplify` cannot be read in Proverb, and that it has
to be written again if the compiler is ever written in Proverb.

### What the steps are called

A step has the name of a Lean tactic only where it does the same thing, so that
the name never misleads someone who knows Lean (S10). Those are `by_cases`,
`intro`, `have`, `specialize` and, on an `if`, `split`. The others have short
names of their own, imperatives where one fits:

| Step | Nearest in Lean | How it differs |
|---|---|---|
| `simplify(names)` | `simp only [..]` | None of the lemmas that Lean marks for `simp` is used |
| `learn(names)` | `simp only [..] at *` | Adds what the facts say once simplified, and leaves the goal and the old facts alone |
| `substitute()` | `simp only [*]` | Uses each equation among the facts once |
| `swap(e)` | `rw [e]` | Does not try to finish the goal |
| `open(names)` | `unfold` | Opens the first call and what is equal to it, not every call |
| `search(names)` | `grind only [..]` | The same kind of search and a smaller one: some proofs that Lean finds are not found |
| `check()` | `trivial` | Does what `_` does, `linear` included. Lean runs a list of small tactics |
| `and(p, q)` | `constructor` | Only for `&&` |
| `linear()` | `omega` | Proverb has the name already |
| `or_else(p, q)` | `first` | A fn, as on Rust's `Option` |

Lean's `split` also takes a `match` apart. Its `exact`, `cases` on data and
`induction` are ordinary code here: an expression, a `match` and a recursive call.

`unfold` and `rewrite` are keywords, so neither could be the name of a step.

### Strategies from another crate

A strategy runs while a program is checked, long before anything is linked, so
its body has to be there. That is so for std, whose checked bodies come with the
compiler: `g.split(..)` is a logic fn of std. For other crates it would be new,
since a crate is checked against the signatures of those it uses.

Putting the bodies of all public logic fns into signatures would undo what
signatures are for. A change to a private helper would change the signature and
recheck every crate that uses it, checking could not start before those bodies
are checked, and an author could not know which bodies others depend on.

So for now a strategy of another crate cannot be run (S8). The owner has chosen
what comes next: once a logic fn can be declared `open` (RFC 0063, pull request
191), other crates may run an `open` strategy. Its body, and those of the logic
fns it calls, are then kept beside the signature and not in it. Each proof
records the bodies its run read, so a change to one rechecks those proofs alone.

`unfold!` and `names!` open no more than they do now, and no proof depends on a
body that was only run. A change to a strategy can therefore stop a proof from
being found, and cannot make one wrong.

### `search`

`g.search(names)` is a search built into the compiler. It opens the given
definitions, uses the given lemmas and the equations among the facts, and
splits on conditions, until the goal follows. It does no induction. Its order
is not specified, so that it can improve (S6). It is deterministic and does a
fixed amount of work at most.

A newer compiler may therefore miss a proof that an older one found. Lean has
the same problem, and answers it with a pinned version per project. Storing found
proofs (`logic.hole.store`) does not help as long as nothing says that another
version of the compiler can read them. A file of found proofs that is kept with
the source, and is read before searching, would; it needs a format that stays the
same across versions, and an RFC of its own.

### When no proof is found

The program is rejected, at the strategy, with the goal that the last step was
left with:

```
error[P0312]: the strategy found no proof
   |
12 |     prove!(max(a, b) <= a) by |g: Goal| g.open(names!(max)).split(..)
   |                                                                   ^ `linear` could not prove `b <= a`
   = known here: `a <= b`
```

A strategy returns `None` and no message (S7), so that steps chain and every
strategy has an error, also one whose author never thought of it. If libraries
need words of their own, a step such as `g.fail("only proves equations")` can
return `None` and give the compiler the text.

### Compile time

A strategy costs time only where it is used. The spike measured, on a 4-core
machine and with 0.2 s for std in each time:

| Checked | Built-in search alone | Strategies |
|---|---|---|
| The resolver of pull request 438, 23 proofs | 1.9 s | 2.1 s |
| Four smaller files, 37 proofs | 1.4 s | 1.5 s |
| The strategy library, which std would check once | none | 0.3 s |

Strategies written in Proverb alone found 36 of the 60 proofs, and the other
24 call the built-in search. The proofs cover lists, sorting, positions, maxima
and the resolver. That search was tuned on the resolver.

A strategy can also be slow, like any recursive program, so a run has a limit
(`logic.strategy.run`). The spike counts evaluation steps only, and stops a run
that does nothing else after 0.9 seconds. It does not count the work of the
built-in steps, and the review wrote a strategy that calls them for over 55
seconds. The rule therefore charges each built-in step for its work. The build
has to choose the limit, and show by measurement that no strategy runs much
longer than a second on that machine.

## Rules

| Rule | Examples |
|---|---|
| `logic.prove.strategy` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/by-its-name.accept.json`, `litmus-packages/proof-strategies/about-goals.accept.json`, `litmus-packages/proof-strategies/in-a-runtime-fn.accept.json`, `litmus-packages/proof-strategies/by-check.accept.json`, `litmus-packages/proof-strategies/check-of-ones-own.accept.json`, `litmus-packages/proof-strategies/strategy-in-an-operation.accept.json`, `litmus-packages/proof-strategies/strategy-in-a-rewrite.accept.json`, `litmus-packages/proof-strategies/compute-of-ones-own.accept.json`, `litmus-packages/proof-strategies/parameter-named-compute.accept.json`, `litmus-packages/proof-strategies/no-proof-found.reject.json`, `litmus-packages/proof-strategies/returns-a-goal.reject.json`, `litmus-packages/proof-strategies/neither-proof-nor-strategy.reject.json` |
| `logic.prove.due` | `litmus-packages/proof-strategies/due-at-its-place.accept.json`, `litmus-packages/proof-strategies/due-by-linear.accept.json`, `litmus-packages/proof-strategies/due-in-an-operation.accept.json`, `litmus-packages/proof-strategies/due-after-rewrite.accept.json`, `litmus-packages/proof-strategies/strategy-in-a-signature.accept.json`, `litmus-packages/proof-strategies/nothing-due.reject.json`, `litmus-packages/proof-strategies/due-without-by.reject.json`, `litmus-packages/proof-strategies/due-by-a-hole.reject.json` |
| `logic.strategy.goal` | `litmus-packages/proof-strategies/reads-the-goal.accept.json`, `litmus-packages/proof-strategies/due-after-rewrite.accept.json`, `litmus-packages/proof-strategies/in-a-loop.accept.json`, `litmus-packages/proof-strategies/fact-at-a-value.accept.json`, `litmus-packages/proof-strategies/fact-rewritten.accept.json`, `litmus-packages/proof-strategies/builds-a-goal.reject.json`, `litmus-packages/proof-strategies/strategy-as-a-proof.reject.json` |
| `logic.strategy.term` | `litmus-packages/proof-strategies/reads-the-goal.accept.json`, `litmus-packages/proof-strategies/by-cases.accept.json`, `litmus-packages/proof-strategies/forms-without-a-rest.reject.json`, `litmus-packages/proof-strategies/symbol-as-a-name.reject.json` |
| `logic.strategy.names` | `litmus-packages/proof-strategies/a-strategy-of-ones-own.accept.json`, `litmus-packages/proof-strategies/lemma-by-name.accept.json`, `litmus-packages/proof-strategies/generic-definition.accept.json`, `litmus-packages/proof-strategies/lemma-with-a-premise.accept.json`, `litmus-packages/proof-strategies/names-in-a-strategy.reject.json`, `litmus-packages/proof-strategies/names-itself.reject.json`, `litmus-packages/proof-strategies/names-a-closed-body.reject.json`, `litmus-packages/proof-strategies/name-not-given.reject.json`, `litmus-packages/proof-strategies/symbol-as-a-name.reject.json`, `litmus-packages/proof-strategies/names-in-a-circle.reject.json`, `litmus-packages/proof-strategies/too-many-names.reject.json`, `litmus-packages/proof-strategies/names-a-runtime-fn.reject.json`, `litmus-packages/proof-strategies/runs-itself.reject.json`, `litmus-packages/proof-strategies/names-another-crate.reject.json` |
| `logic.strategy.equation` | `litmus-packages/proof-strategies/a-strategy-of-ones-own.accept.json`, `litmus-packages/proof-strategies/lemma-by-name.accept.json`, `litmus-packages/proof-strategies/generic-definition.accept.json`, `litmus-packages/proof-strategies/opens-a-measured-fn.accept.json`, `litmus-packages/proof-strategies/one-equation.accept.json`, `litmus-packages/proof-strategies/lemma-with-a-premise.accept.json`, `litmus-packages/proof-strategies/unknown-argument.reject.json`, `litmus-packages/proof-strategies/lemma-with-a-premise.reject.json` |
| `logic.strategy.steps` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/reads-the-goal.accept.json`, `litmus-packages/proof-strategies/a-strategy-of-ones-own.accept.json`, `litmus-packages/proof-strategies/goal-with-parts.accept.json`, `litmus-packages/proof-strategies/by-check.accept.json`, `litmus-packages/proof-strategies/fact-at-a-value.accept.json`, `litmus-packages/proof-strategies/if-in-a-condition.accept.json`, `litmus-packages/proof-strategies/step-that-does-not-apply.accept.json`, `litmus-packages/proof-strategies/simplify-a-fact.accept.json`, `litmus-packages/proof-strategies/one-equation.accept.json`, `litmus-packages/proof-strategies/by-cases.accept.json`, `litmus-packages/proof-strategies/fact-rewritten.accept.json`, `litmus-packages/proof-strategies/decided-by-a-fact.accept.json`, `litmus-packages/proof-strategies/name-not-given.reject.json`, `litmus-packages/proof-strategies/split-with-no-if.reject.json`, `litmus-packages/proof-strategies/step-without-a-body.reject.json` |
| `logic.strategy.search` | `litmus-packages/proof-strategies/search-with-names.accept.json`, `litmus-packages/proof-strategies/search-takes-goals-apart.accept.json`, `litmus-packages/proof-strategies/search-does-no-induction.reject.json` |
| `logic.strategy.run` | `litmus-packages/proof-strategies/a-few-tries.accept.json`, `litmus-packages/proof-strategies/not-needed-is-not-run.accept.json`, `litmus-packages/proof-strategies/too-many-steps.reject.json`, `litmus-packages/proof-strategies/depends-on-a-value.reject.json`, `litmus-packages/proof-strategies/runs-itself.reject.json` |
| `logic.strategy.crate` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/opens-a-step.reject.json`, `litmus-packages/proof-strategies/from-another-crate.reject.json` |
| `logic.strategy.erase` | `litmus-packages/proof-strategies/proof-is-used-like-any-other.accept.json`, `litmus-packages/proof-strategies/strategy-in-a-signature.accept.json`, `litmus-packages/proof-strategies/strategy-as-a-proof.reject.json` |
| `logic.prove` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/due-by-linear.accept.json`, `litmus-packages/proof-strategies/nothing-due.reject.json` |
| `logic.rewrite.by` | `litmus-packages/proof-strategies/strategy-in-a-rewrite.accept.json`, `litmus-packages/proof-strategies/rewrite-by-a-failing-strategy.reject.json` |
| `logic.hole` | `litmus-packages/proof-strategies/by-check.accept.json`, `litmus-packages/proof-strategies/hole-runs-no-strategy.reject.json` |
| `logic.hole.narrow` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/hole-runs-no-strategy.reject.json` |
| `logic.unfold.scope` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/names-a-closed-body.reject.json`, `litmus-packages/proof-strategies/names-another-crate.reject.json` |
| `logic.unfold.open` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/names-a-closed-body.reject.json` |
| `logic.unfold.dependencies` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/opens-a-step.reject.json` |
| `ops.by` | `litmus-packages/proof-strategies/due-in-an-operation.accept.json`, `litmus-packages/proof-strategies/strategy-in-an-operation.accept.json`, `litmus-packages/proof-strategies/closure-with-no-parentheses.reject.json` |
| `ops.by.operands` | `litmus-packages/proof-strategies/operand-with-no-name.accept.json`, `litmus-packages/proof-strategies/operand-with-no-name.reject.json` |
| `ops.by.prop` | `litmus-packages/proof-strategies/strategy-in-an-operation.accept.json`, `litmus-packages/proof-strategies/parameter-named-compute.accept.json`, `litmus-packages/proof-strategies/neither-proof-nor-strategy.reject.json` |
| `ops.match.exhaustive` | `litmus-packages/proof-strategies/reads-the-goal.accept.json`, `litmus-packages/proof-strategies/forms-without-a-rest.reject.json` |
| `mod.check` | `litmus-packages/proof-strategies/steps-in-order.accept.json`, `litmus-packages/proof-strategies/opens-a-step.reject.json`, `litmus-packages/proof-strategies/from-another-crate.reject.json` |
| `mod.prelude` | `litmus-packages/proof-strategies/due-by-linear.accept.json`, `litmus-packages/proof-strategies/check-of-ones-own.accept.json`, `litmus-packages/proof-strategies/compute-of-ones-own.accept.json`, `litmus-packages/proof-strategies/parameter-named-compute.accept.json`, `litmus-packages/proof-strategies/neither-proof-nor-strategy.reject.json` |
| `mod.std.trusted` | `litmus-packages/proof-strategies/by-its-name.accept.json`, `litmus-packages/proof-strategies/step-without-a-body.reject.json` |
| `core.syntax.functions` | `litmus-packages/proof-strategies/by-its-name.accept.json`, `litmus-packages/proof-strategies/step-without-a-body.reject.json` |

The amendments to `mod.check`, `builtin.syntax` and `syntax.expr.builtin` add
the form `names!` and a dependency, and are shown by the examples of
`logic.strategy.names` and `logic.strategy.crate`. The amended rules keep
their text in chapters 5, 13, 16, 20, 22, 30, 31 and 37 until the owner decides.
`logic.prove.procedure` goes, and `logic.prove.strategy` takes its place.

Four decided examples would change:
`litmus/unfold-term/computation-opened-definitions.accept.prvb` and its variants 2,
3 and 4. Each declares a logic fn `compute` and also writes `by compute` for the
procedure, so that fn would need another name. Variant 2 is rejected today
because `compute` in `by compute` never means the parameter of that name, a proof of
the goal. It would mean the parameter, and the program would be accepted, as
`parameter-named-compute.accept.json` says. All four stay as they are until the
owner decides.

## Interactions

| Area | Effect |
|---|---|
| Syntax | `names!` and `prove!(_)` are new. `compute` and `linear` after `by` are ordinary names, and `check` is one more. |
| Types and interfaces | The prelude gains `check`, `compute` and `linear`. `std::proof` adds seven logical types: `Goal`, `Fact`, `Equation`, `Proof`, `Name`, `Symbol` and `Term`. A `match` on `Term` needs an arm for the rest, which amends `ops.match.exhaustive`; no other type has this. |
| Contracts, logic and proofs | A strategy may stand after any `by`, in a lemma or in the body of a runtime fn. An argument that is a proof takes one as `prove!(_) by ..`. |
| Holes | A hole runs the strategy `check` and no other. What it proves does not change here; RFC 0104 changes it. |
| Loops and contracts | The facts of a goal are those of a hole at the same place, kept loop bindings and named branch proofs included. |
| Ownership and permissions | None. A strategy sees propositions about permissions as `Term`s of no listed form. |
| Erasure and runtime behavior | Everything here is logical and compiles to nothing. |
| Modules, compilation and caching | A definition in `names!` is a dependency on its body, as one opened with `unfold!` is. A run also depends on the bodies it reads, of the same crate and of std (S8); signatures do not change. A found proof may be stored (`logic.hole.store`). |
| Opening bodies | `names!` opens a definition exactly where `unfold!` may, and the rules of chapter 22 that say only `unfold!` does so now name both. |
| Export to Lean | An exported declaration holds the found proof, so an export needs no strategies. |
| C interoperability | None. |
| Diagnostics | P0312 gains the goal a strategy was left with. A name that may not be opened is P0250, as for `unfold!`, and a cycle through names is P0326. A run past the limit, and one that needs an unknown value, get messages of their own. |
| Trust model and Lean model | Nothing is trusted: the kernel checks each proof a strategy gives. The core has no strategies, so its model does not change. The reference model of the typer gains `names!`, `prove!(_)` and the strategy form of `by`. |

## Alternatives

- **Write every step out**, as today. It needs nothing new and is the slowest
  to write. The numbers are under Motivation.
- **Do more in `_`.** Every hole would pay for it, and what `_` finds would be
  harder to predict. The owner ruled it out.
- **Only a built-in search**, `auto!(names)`, as in pull request 445. It gives
  the shortest proofs. When it fails, the programmer cannot tell it what to do
  next, and only the compiler can be extended.
- **A separate language of tactics**, as in Lean. It reads well for long proofs,
  and is a second language to learn, parse and document. Functions, `match` and
  recursion already say the same.
- **A new kind of function**, `proof fn`, that may look at propositions. The
  owner does not want another kind of function.
- **A function from facts to a typed proof**, `Option<@(P(xs))>`. It suits a
  decision procedure for one family `P`, and it is an ordinary lemma. It cannot
  open a definition or split a goal it does not know, because it sees neither.
  It does not conflict with this RFC.
- **Macros** that write the proof. A macro writes source before any proof is
  searched for, so it does not see the goal as the checker states it, nor the
  facts in scope.

## Prior art

[Meta-F*](https://arxiv.org/abs/1803.06547) writes tactics as ordinary F*
programs that run at compile time, and keeps them apart from other code with an
effect. Lean has both a tactic language and metaprograms over a public type of
expressions, `Expr`; the kernel checks what they produce. This RFC takes the
second idea, with logic fns in place of a separate monad, and hides more of the
representation.

In the sources of Lean 4.36's own library, about 83,000 uses of tactics are of
142 kinds. Simplifying, rewriting and opening definitions make up 48% of them,
and 26 kinds make up 90%. That is why the list of steps here is short, and why
`simplify` is in it.

## Unresolved questions

S11, whether to accept this RFC, is on
[proof-strategies](../../issues/proof-strategies.md) and blocks the build. The
RFC leaves these out, and none blocks it:

- a rule for `compute`, which chapter 5 names and does not describe;
- a way to write a term of the program inside a strategy, such as
  `term!(x + 1)`. Without it, `by_cases` and `fact.specialize` take only terms
  found in the goal or a fact, and numerals;
- printing a found proof as source to paste;
- whether `_` should do less once these steps exist. That changes what existing
  code means, so it has an RFC of its own, 0104.

Implementation, after acceptance: the reference model of the typer, then the
parser's and typer's forms, the evaluator and the steps in elaboration, and
`std::proof`. Verification: the package cases, broken strategies that must be
refused, `std` and all litmus programs with unchanged core output, and `xtask
bench` for elaboration.

### What has been run

The spike's compiler ran 67 of the 69 examples after a mechanical translation:
the library is a module of the example, its fields are public, its steps have
other names, and a strategy that is a logic fn is wrapped in a closure. It
accepts or rejects 52 of them as this RFC says, though most rejections still
have another message. The other fifteen are:

- twelve that use a form it does not have. In `strategy-in-an-operation.accept.json`,
  `strategy-in-a-rewrite.accept.json`, `rewrite-by-a-failing-strategy.reject.json`,
  `operand-with-no-name.accept.json` and `due-in-an-operation.accept.json` that is a
  strategy for an operation or a rewrite. In `compute-of-ones-own.accept.json`,
  `parameter-named-compute.accept.json`, `neither-proof-nor-strategy.reject.json`,
  `due-by-linear.accept.json` and `by-check.accept.json` it is `check`, `compute` or
  `linear` as an ordinary name. In `strategy-in-a-signature.accept.json` it is a
  strategy in a signature. The last is `about-goals.accept.json`;
- `opens-a-measured-fn.accept.json`: it takes no fn with `#[decreases]` as a
  name;
- `names-a-closed-body.reject.json`: it does not check that a name may be opened
  where it is given;
- `symbol-as-a-name.reject.json`: names and symbols are both numbers there.

`from-another-crate.reject.json` and `names-another-crate.reject.json` need two
crates, and have not been run.

Three differences do not show in the examples. A path such as
`names!(inner::next)` is refused. The limit does not count the work of the
built-in steps. And a lemma with type parameters needs the type of its
hypothesis written, `let ih: @(..) = lemma(rest);`, which is a bug of `main` in
typing a recursive call.

The steps of the spike are written in Proverb, except those it calls `known`,
`linear` and `auto`: `check`, `linear` and `search` here. Its `known` does less
than `check`: it looks for a known fact or two equal sides, and does no
arithmetic. The version of `simplify` in Rust was a trial that is not in the pull
request.
