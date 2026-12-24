# RFC 0120: Remove `rewrite`

- **Status:** proposed
- **Issue:** issues/retire-rewrite.md
- **Supersedes:** none

## Summary

`rewrite t => u;` makes the checker compare every proposition and type after replacing
`t` by `u`, to the end of its block. Since [RFC 0101](0101-proof-strategies.md) a
strategy replaces equals too, in the one proof that asks for it. This RFC removes the
statement, and proofs name a step instead:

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

It takes the place of [RFC 0086](0086-rewrite-by.md), a rewrite takes its proof after
`by`, which is marked superseded when this one is accepted. So are the decisions that
are only about `rewrite`:
[1](../decisions/rfc-0086-accepted.md),
[2](../decisions/rewrite-proof-after-by-hard-switch.md),
[3](../decisions/rewrite-proof-has-proof-slot-form.md),
[4](../decisions/rewrite-old-spelling-is-p0017.md),
[5](../decisions/rewrite-terms-evaluated-before-matching.md). Of
[a sixth](../decisions/exact-equiv-rewrite-unchanged.md), `exact(h)` stays and what it
says of `rewrite` goes.

### The choices

The first is made. The others are recommendations, and are on
[retire-rewrite](../../issues/retire-rewrite.md).

| # | Choice | Proposed |
|---|---|---|
| W1 | Whether `rewrite` goes | **Decided: yes** |
| W3 | What the word is afterwards | Reserved, as `import` is, with an error that says what to write |
| W4 | Whether both are accepted for a time | No. The repository is converted first, and then one build removes it |
| W5 | Whether steps replace along `p <==> q` | No. It is used by its two halves |
| W6 | What becomes of the statement `unfold E;` in [RFC 0063's draft](https://github.com/nikhilgarg28/proverb/pull/191) | It is dropped there. It stands for `rewrite E => unfold!(E);`, and `g.open` does its work |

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
| `rewrite f(x) => unfold!(f(x)); _`, or with `u` written out and the `unfold!` in the proof; `f(x)` is in the goal | `prove!(_) by \|g: Goal\| g.open(names!(f)).check()` |
| The same, where `f(x)` is in a fact | `prove!(_) by \|g: Goal\| g.learn(names!(f)).check()` |
| `rewrite f(x) => u by lemma(x); _` | `g.open(names!(lemma))`, or `let e = lemma(x);` before `g.substitute()` |
| `rewrite a => b by h; _`, where `h` is a fact and `a` is in the goal | `prove!(_) by \|g: Goal\| g.substitute().check()` |
| `rewrite a => b by h; k`, where `a` is in what `k` proves | `prove!(_) by \|g: Goal\| g.search(names!())`, or `subst(h, p, k)` |
| `rewrite a + b => b + a by linear; _` | `let e: @(a + b === b + a) = _;` before `g.substitute()` |
| Several of these at once | `prove!(_) by \|g: Goal\| g.search(names!(f, lemma))` |
| Any of these, for several operations after it | `let ok: @(p) = prove!(_) by ..;` once |
| On paper only: `rewrite n => m by h; t`, for the type of `t` | `t by h` |

`g.substitute()` uses each equation among the facts once, the newest first. Where one
equation needs another after it, or two facts say the same both ways round, that order
may not fit: `g.swap(e)` uses one equation, and `g.search` finds an order. `search` costs
more than the others, so it is the last to try.

Many places need nothing. Since RFC 0104 a hole uses an equation in more ways, and of
593 places in accepted litmus files, 273 were proved by the hole once the statement was
deleted.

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

By the rules, `rewrite n => m` also changes a type that has `Turn<n>` further inside, such
as `Option<Turn<n>>` or `(Turn<n>, u32)`. The compiler never did that. `t by h` takes a
value whose own type has the argument, so such a value is taken apart first, as today.

### The word

`rewrite` becomes a reserved word (W3), as `export`, `import` and `interface` are: not a
name, with an error (P0017) that says what to write now. Any program written before this
RFC then gets one clear error for each statement. As an ordinary name, `rewrite (a) => b;`
would be read as a call followed by a stray `=>`. A reserved word can be made a name
later without breaking a program, and the other way round cannot.

### Equivalent propositions

`logic.rewrite` allowed `p <==> q`, and the compiler never supported it. A step replaces
only along `===` (W5). From `p <==> q` and `q`, a hole proves `p`, since the fact is two
implications. What that does not give is `r(p)` from `r(q)`. No program that the
compiler accepts today depends on it. If one needs it later, `fact.equation()` can
accept a `<==>`, by a rule of its own.

### The statement `unfold E;`

The draft of RFC 0063 has a statement `unfold E;` that is short for
`rewrite E => unfold!(E);`
([decision](../decisions/logic-fns-sealed-unless-open.md)). It is not on `main` and
not built. Without `rewrite` it would need a meaning of its own, and that would again be
a statement that changes how a block compares. So it is dropped from that draft (W6),
and the rest of it, `open logic fn` among it, is not touched.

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
| `logic.eq.replace` | `litmus-packages/without-rewrite/in-a-goal.accept.json`, `litmus-packages/without-rewrite/in-a-fact.accept.json`, `litmus-packages/without-rewrite/along-an-equation-in-a-fact.accept.json`, `litmus-packages/without-rewrite/along-a-lemma.accept.json`, `litmus-packages/without-rewrite/stated-once.accept.json`, `litmus-packages/without-rewrite/in-a-type.accept.json`, `litmus-packages/without-rewrite/equivalent-by-halves.accept.json`, `litmus-packages/without-rewrite/in-a-type-unwritten.reject.json`, `litmus-packages/without-rewrite/substitute-leaves-facts.reject.json`, `litmus-packages/without-rewrite/one-proof-only.reject.json`, `litmus-packages/without-rewrite/no-equation.reject.json`, `litmus-packages/without-rewrite/equivalent-propositions.reject.json` |
| `syntax.lex.rewrite` | `litmus-packages/without-rewrite/longer-names.accept.json`, `litmus-packages/without-rewrite/old-statement.reject.json`, `litmus-packages/without-rewrite/old-statement-with-a-proof.reject.json`, `litmus-packages/without-rewrite/not-a-name.reject.json` |
| `logic.eq` | `litmus-packages/without-rewrite/in-a-goal.accept.json`, `litmus-packages/without-rewrite/equivalent-propositions.reject.json` |
| `logic.eq.use` | `litmus-packages/without-rewrite/along-an-equation-in-a-fact.accept.json`, `litmus-packages/without-rewrite/one-proof-only.reject.json` |
| `logic.transport` | `litmus-packages/without-rewrite/in-a-type.accept.json`, `litmus-packages/without-rewrite/in-a-type-unwritten.reject.json`, `litmus-packages/without-rewrite/in-a-type-not-sameness.reject.json` |
| `syntax.lex.names` | `litmus-packages/without-rewrite/longer-names.accept.json`, `litmus-packages/without-rewrite/not-a-name.reject.json` |
| `syntax.stmt` | `litmus-packages/without-rewrite/in-a-goal.accept.json`, `litmus-packages/without-rewrite/old-statement.reject.json` |

Chapter 120 has the new wording of these rules and of the others it touches. The others
only lose what they say of `rewrite`, so they have no examples of their own:
`syntax.lex.contextual`, `logic.prove.strategy`, `logic.prove.due`,
`logic.strategy.goal`, `logic.hole.goal`, `logic.fn.opaque`, `logic.unfold.scope`,
`logic.call.infer.proposition`, `gen.std.exact-equiv.helper`, `core.check.impl`,
`core.ty.assoc` and `logic.matches.use`.

## Decided examples

663 files in `litmus/` and 58 cases in `litmus-packages/` write `rewrite`, 721 in all.
They fall into four groups:

| What happens | Which |
|---|---|
| The program changes, and its verdict and error stay | All but those below |
| The program changes, and so does the error it is rejected with | Files whose wrong line is the proof itself: P0312 then says "the strategy found no proof" and no longer "no fact in scope proves". `equation-wrong-rewrite-variant-2`, `-4` and `-5` in `litmus/logic-rewrite` state a wrong equation as a fact, and get P0200 in place of P0312 |
| It goes, with the rule it tests | In `litmus-packages/rewrite-by`, the nine cases about the proof after a rewrite's `by`. In `litmus-packages/proof-strategies`, `strategy-in-a-rewrite.accept`, `rewrite-by-a-failing-strategy.reject` and `due-after-rewrite.accept`. `litmus/logic-rewrite/rewrites-compare-after-evaluation.accept` and `litmus/logic-call-infer/written-after-rewrite.accept` |
| It keeps its question with another program | `litmus-packages/rewrite-by/by-as-a-name.accept`, whether `by` is still a name: with an operation in place of the rewrite |

The other files in `litmus/logic-rewrite` ask what an equation proves and what it does not,
which is as good a question about a strategy. They cite `logic.eq.replace`. The pull
requests that convert the files list each expectation that changes.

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
| Diagnostics | P0017 for the old statement. A failed strategy says what was left to prove. |
| Trust model and Lean model | Nothing is trusted that was not. The Lean reference of the parser and of the type checker loses the statement. The older Lean models that keep the rewrites in force, such as `lean/Proverb/ProofControl.lean`, no longer need them. Core (chapter 13) never had them. |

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

- **Keep `unfold E;` in RFC 0063 with a meaning of its own** (W6 (b)). A block with many
  uses of one definition says so once. The language then still has a statement that
  changes how later lines compare.

## Prior art

Lean's `rw` is a tactic that changes one goal, or a hypothesis with `at h`
([`rewrite`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Tactics.lean)),
and `h ▸ t` changes the type of a term. That is the division this RFC arrives at: steps,
`learn` and `t by h`. Closest to what goes is Agda's `rewrite`, which stands before the
right side of a clause and changes the goal and the context for all of it
([with-abstraction](https://agda.readthedocs.io/en/latest/language/with-abstraction.html)).
Lean's `unseal` and Dafny's `reveal`
([statements](https://dafny.org/dafny/DafnyRef/DafnyRef)) open a definition for what
follows them. They change what a proof may look through and replace nothing, and
`unfold!` and `names!` do that here for one place at a time.

## Unresolved questions

W3 to W6 are on [retire-rewrite](../../issues/retire-rewrite.md), each with the
recommendation above. Each can be answered without the others. None blocks the
conversion of std or of the litmus files.

### What has been run

On a compiler with the strategies of pull request 534, not in this pull request:

- The heap's lemmas, the lifetimes, the ten run-time shapes and std, as in the table
  above.
- 241 of the 325 accepted files in `litmus/` that write `rewrite`, with 593 places: those
  that have the statement at the start of a line. A script converts 563 places. The
  other 30, in 22 files, were not all converted; each kind among them was, by hand.
- The examples of this RFC. All but two give the verdict they state. Today's compiler
  accepts the two with an old statement, because it still has it.

Not run: the 84 accepted files that have the statement in the middle of a line, the 338
rejected files, and the 58 cases in `litmus-packages/`.
