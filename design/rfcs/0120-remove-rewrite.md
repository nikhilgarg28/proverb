# RFC 0120: Remove `rewrite`

- **Status:** draft
- **Issue:** issues/retire-rewrite.md
- **Supersedes:** none

## Summary

`rewrite t => u;` makes the checker compare every proposition and type after replacing
`t` by `u`, to the end of its block. Since [RFC 0101](0101-proof-strategies.md) a
strategy replaces equals too, in the one proof that asks for it. This RFC removes the
statement. Proofs say it with a step:

```proverb
// today
logic fn is_even(n: Nat) -> @(double(n) % 2 === 0) { rewrite double(n) => unfold!(double(n)); _ }

// after this RFC
logic fn is_even(n: Nat) -> @(double(n) % 2 === 0) {
    prove!(_) by |g: Goal| g.open(names!(double)).check()
}
```

The owner decided on 2026-12-24 that `rewrite` goes
([record](../decisions/rewrite-is-removed.md)). This RFC says what the language is
without it. Accepting it removes four rules, `logic.rewrite`, `logic.rewrite.by`,
`logic.rewrite.compare` and `logic.rewrite.limits`, and authorizes a build that
removes the statement from the parser, the type checker, elaboration and the Lean
model. `unfold!` stays as it is, usable anywhere, as the owner decided on 2026-12-23.

It leaves nothing of [RFC 0086](0086-rewrite-by.md), a rewrite takes its proof after
`by`, which is marked superseded when this one is accepted. The same goes for the
decisions of 2026-12-19 about how that proof is written
([1](../decisions/rewrite-proof-after-by-hard-switch.md),
[2](../decisions/rewrite-proof-has-proof-slot-form.md),
[3](../decisions/rewrite-old-spelling-is-p0017.md)) and the one of 2026-12-16 about when
a rewrite's terms match ([4](../decisions/rewrite-terms-evaluated-before-matching.md)).

### The choices

The first is made. The others are recommendations, and are on
[retire-rewrite](../../issues/retire-rewrite.md).

| # | Choice | Proposed |
|---|---|---|
| W1 | Whether `rewrite` goes | **Decided: yes** |
| W3 | What the word is afterwards | Reserved, as `import` is, with an error that says what to write |
| W4 | Whether both are accepted for a time | No. The repository is converted first, and then one build removes it |
| W5 | Whether steps replace along `p <==> q` | No. It is used by its two halves |

## Motivation

**There are two ways to do one thing, and the older one works at a distance.** A
`rewrite` is no fact. It has no name, no error mentions it, and it changes what every
later line of its block means, `a + b` and the function's result among them. The owner's
standing rule is that everything a proof may use can be named. A strategy meets it: it
stands at the proof, and what several proofs need is a fact with a name.

**Proofs are shorter without it.** All of the heap's 136 lemmas and all of std were
converted and check:

| Proofs | Lines with `rewrite` | Lines without | Work to check without it |
|---|---|---|---|
| Heap, 136 lemmas | 4,353 | 2,181 | 3.6% more |
| Lifetimes | 738 | 511 | 3.7% less |
| Ten shapes in run-time fns, 12 times each | 2,238 | 1,806 | 15% more |
| std, the five files that have a `rewrite` | 7,032 | 6,631 | 8.4% more, for all of std |

Work is counted in instructions. A program that uses std does not pay the last row,
since std is checked when the compiler is built.

**The compiler never did all that the rules say.** Three things that
`logic.rewrite.compare` and `logic.rewrite` promise do not work today:

```proverb
rewrite n => m by h; t                    // `t: Turn<n>` is still refused as `Turn<m>`
rewrite p => q by e; h                    // with `e: @(p <==> q)`: not supported
rewrite a => b by e; let k: @(p(a)) = _;  // `p(b)` is known, and the hole does not find it
```

The first also contradicts `logic.transport`, which says that `t by h` is the only way
a value changes its type's logical arguments. Keeping `rewrite` means building the
three, and checking every later comparison along the statements in force.

## Design

### What to write instead

| With `rewrite` | Without |
|---|---|
| `rewrite f(x) => unfold!(f(x)); _`, where `f(x)` is in the goal | `prove!(_) by \|g: Goal\| g.open(names!(f)).check()` |
| the same, where `f(x)` is in a fact | `prove!(_) by \|g: Goal\| g.learn(names!(f)).check()` |
| `rewrite a => b by h; _` | `prove!(_) by \|g: Goal\| g.substitute().check()` |
| Several of these, on the goal and on facts | `prove!(_) by \|g: Goal\| g.search(names!(f, k))` |
| `rewrite n => m by h; t`, for the type of `t` | `t by h` |
| Any of these, for several operations after it | `let ok: @(p) = prove!(_) by ..;` once |
| `rewrite s.len() => n + 1 by push_len(s, x); _` | Often nothing: `_` uses the equation as a fact |

The fourth row is for proofs with many rewrites. `search` costs more than the others, so
it is the last to try.

A function's guarantee about its result needs the result to have a name, so that the
fact can speak of it:

```proverb
fn next(n: u32) -> (r: u32) needs(@(n < 9)) gives(@(small(r))) {
    let r = n + 1;
    let ok: @(small(r)) = prove!(_) by |g: Goal| g.open(names!(small)).check();
    r
}
```

In a `match` or an `if` whose arms differ, each arm states its own fact.

### What is lost

One statement no longer reaches a whole block. In the ten run-time shapes that is one
named fact for each conclusion the block needs. std's own operators had 108 such
statements, and needed none of them.

### The word

`rewrite` becomes a reserved word (W3), as `export`, `import` and `interface` are: not a
name, with an error (P0017) that says what to write now. Any program written before this
RFC then gets one clear error for each statement. As an ordinary name, `rewrite (a) => b;`
would be read as a call followed by a stray `=>`. A reserved word can be made a name
later without breaking a program, and the other way round cannot.

### Equivalent propositions

`logic.rewrite` allowed `p <==> q`, and the compiler never supported it. A step replaces
only along `===` (W5). From `p <==> q` and `q`, a hole proves `p`, since the fact is two
implications. What that does not give is `r(p)` from `r(q)`. No proof in std, in the
heap or in the examples needs it. If one comes up, `fact.equation()` can accept a
`<==>` later, by a rule of its own.

### Order of work

1. The strategies are built (pull request 534).
2. std, the examples and the litmus files are converted, each in a pull request of its
   own. They use only what is accepted already, so they don't wait for this RFC.
3. Once this RFC is accepted and nothing in the repository writes `rewrite`, one build
   removes it. There is no time in which both are taught (W4).
4. The amendments of chapter 120 are made and the chapter's two rules move to chapters
   5 and 30.

## Rules

| Rule | Examples |
|---|---|
| `logic.eq.replace` | `litmus-packages/without-rewrite/in-a-goal.accept.json`, `litmus-packages/without-rewrite/in-a-fact.accept.json`, `litmus-packages/without-rewrite/stated-once.accept.json`, `litmus-packages/without-rewrite/in-a-type.accept.json`, `litmus-packages/without-rewrite/equivalent-by-halves.accept.json`, `litmus-packages/without-rewrite/in-a-type-unwritten.reject.json`, `litmus-packages/without-rewrite/one-proof-only.reject.json`, `litmus-packages/without-rewrite/no-equation.reject.json`, `litmus-packages/without-rewrite/equivalent-propositions.reject.json` |
| `syntax.lex.rewrite` | `litmus-packages/without-rewrite/longer-names.accept.json`, `litmus-packages/without-rewrite/old-statement.reject.json`, `litmus-packages/without-rewrite/old-statement-with-a-proof.reject.json`, `litmus-packages/without-rewrite/not-a-name.reject.json` |

Chapter 120 lists the rules it amends. Those changes only take out what they say of
`rewrite`, so they have no examples of their own.

## Decided examples

516 litmus files write `rewrite`. Their programs change and their verdicts do not: a file
that is accepted stays accepted, and one that is rejected keeps its error, on the line
that is wrong. Twelve cases are about the statement's own form, and go with
the rules they test:

| Goes | Why |
|---|---|
| The nine cases in `litmus-packages/rewrite-by` that are about the proof after a rewrite's `by` | `logic.rewrite.by` is removed |
| `litmus-packages/proof-strategies/strategy-in-a-rewrite.accept.json`, `litmus-packages/proof-strategies/rewrite-by-a-failing-strategy.reject.json`, `litmus-packages/proof-strategies/due-after-rewrite.accept.json` | A strategy after a rewrite's `by`, and the goal under a rewrite |

`litmus-packages/rewrite-by/by-as-a-name.accept.json` asks whether `by` is still a name. It
keeps the question, with an operation in place of the rewrite. The files in
`litmus/logic-rewrite` ask what an equation proves and what it does not, which is as good a
question about a strategy. They are converted and cite `logic.eq.replace`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A value changes its type's logical arguments by `t by h` only, as `logic.transport` says already. |
| Contracts, logic and proofs | A proof that replaced equals names the step. Contracts mean the same. |
| Holes left by operations | They look at the facts and at nothing else. A bound that needed a `rewrite` needs a fact. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: `rewrite` and what replaces it are erased. |
| Modules, compilation and caching | A definition named in `names!` is recorded as one opened by `unfold!` is (`logic.unfold.dependencies`), so nothing new is recorded. |
| C interoperability | None. |
| Diagnostics | P0017 for the old statement. An error of a proof no longer depends on a statement far above it. |
| Trust model and Lean model | Nothing is trusted that was not. The Lean model of the parser and of the type checker lose the statement; Core never had it. |

## Alternatives

- **Keep `rewrite` beside the strategies.** Nothing needs converting, and one statement
  goes on serving a block. The language keeps two ways to replace equals, one of
  them only partly built. The owner first chose this, on figures from before the proof
  search became faster, and then the other.
- **Keep it only for run-time code**, where a block has several operations. That is
  where the work grew most, by 15%. It keeps all of the statement's rules for one saved
  line in a block.
- **An ordinary name** (W3 (b)). `rewrite` is free for fns and fields at once. The parser
  has to tell the old statement from a call to give a good error, or give a poor one.
- **A time with both and a warning** (W4 (b)). It helps programs outside the
  repository. None is known yet.
- **Replacing along `<==>`** (W5 (b)). It needs a lemma for each form a proposition may
  have, or an axiom that equivalent propositions are equal.

## Prior art

Lean has no statement that changes how later terms compare. Its `rw` and `simp` are
tactics that change one goal, or a hypothesis with `at h`, and `h ▸ t` changes the type
of a term. That is the division this RFC arrives at: steps, `learn` and `t by h`. Rocq's
`rewrite` is a tactic on one goal too. Dafny and Verus have none: an equality is a fact
for the solver, and a definition is opened for a block by `reveal`.

## Unresolved questions

W3, W4 and W5 are on [retire-rewrite](../../issues/retire-rewrite.md), each with the
recommendation above. Each can be answered without the others. None blocks the
conversion of std or of the litmus files.

### What has been run

On a compiler with the strategies of pull request 534, not in this pull request:

- The heap's lemmas, the lifetimes, the ten run-time shapes and std, as in the table
  above.
- The litmus files that are accepted: 241 files with 593 places. A script converts 563
  of them, and std's conversion used the same forms. 273 places needed nothing
  in place of the statement. The other 30, in 22 files, were not all converted; each
  kind among them was, by hand.
- The examples of this RFC. All but two give the verdict they state. Today's compiler
  accepts the two with an old statement, because it still has it.

Not run: the 275 rejected litmus files that write `rewrite`.
