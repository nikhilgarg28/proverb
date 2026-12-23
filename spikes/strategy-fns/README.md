# Proof strategies that are plain logic fns

**Question.** Can a proof strategy be an ordinary `logic fn` from the goal to
a proof, so that people compose their own from small steps, with no new kind
of function? What does that cost in compile time next to `auto!`, which is
all Rust?

**Answer.** Yes. The library here is 311 lines of Proverb, and the compiler
runs it. All 60 proofs of `spikes/auto-strategy` check with it. In 36 of them
the whole search is written in Proverb; the others call `auto`. The resolver
takes 0.2 s longer than with `auto!`, plus 0.3 s to check the library, which
std would pay once.

This branch changes the compiler, so it is for reading and trying out, not for
merging. It contains pull requests 441, 442 and 445. The names and the types
are placeholders: the interface is the owner's to decide, by an RFC.

## What it looks like

```rust
// a few steps, in the order written
logic fn max_is_above(a: Nat, b: Nat) -> @(a <= max(a, b)) {
    prove!(_) by |g: Goal| cases(open(g, names!(max)), |yes: Goal| linear(yes), |no: Goal| linear(no))
}

// a strategy of one's own, used like any other
logic fn step(g: Goal, names: List<Nat>) -> Option<Proof> {
    known(simplify(rewrite_all(simplify(g, names)), names))
}

logic fn append_nil(xs: List<Nat>) -> @(append(xs, List::Nil) === xs) {
    match xs {
        List::Nil => prove!(_) by |g: Goal| step(g, names!(append)),
        List::Cons(_x, rest) => {
            let ih = append_nil(rest);
            prove!(_) by |g: Goal| step(g, names!(append))
        }
    }
}
```

`src/steps.prvb` has more of these. The type `Goal` is what marks a strategy
after `by`; `prove!(_)` proves whatever is due at that place.

## The pieces

| Piece | What it is |
|---|---|
| `Goal` | What to prove, the facts in scope, and the steps taken so far |
| `Term` | A proposition or value as a tree one can `match` on |
| `Proof` | How to build the proof: found by a step, rewrite, split, .. |
| `names!(f, lemma)` | The definitions and lemmas a strategy may use |

A strategy cannot be handed the proposition itself. Logic treats equivalent
propositions as equal, so no function may tell them apart. `Term` is a
description of it.

These are written in Proverb: `open`, `simplify`, `simplify_facts`,
`rewrite_all`, `cases`, `both` (`&&`), `given` (`forall` and `==>`),
`or_else`, and `crush`, which puts them together in 25 lines. The compiler
runs `known`, `linear`, `auto` and the matching of one equation in Rust.

## How it works

1. The compiler gives the strategy the goal as data, one layer at a time and
   only where the strategy looks.
2. It runs the strategy with a small evaluator (`run.rs`, 480 lines). The
   kernel can run the same code, but in an earlier trial it took 1.6 s to open
   400 calls.
3. It builds a proof term from the `Proof` that comes back (`strategy.rs`).
4. The kernel checks that term against the goal.

Only step 4 is trusted, and it is what checks every other proof. A strategy
always finishes, because it is a logic fn, and a run is cut off after 20
million evaluation steps.

## Results

| File | Proofs | By `crush` alone | With `auto!` | With this |
|---|---|---|---|---|
| `lists.prvb` | 10 | 10 | 0.3 s | 0.3 s |
| `sorted.prvb` | 15 | 13 | 0.4 s | 0.5 s |
| `position.prvb` | 6 | 3 | 0.3 s | 0.3 s |
| `largest.prvb` | 6 | 0 | 0.3 s | 0.3 s |
| `resolver.prvb` | 23 | 10 | 1.9 s | 2.1 s |

The last column leaves out the 0.3 s for the library. Every time includes 0.2 s
to start and load std. The other 24 proofs call `auto`. The ones I looked at
have to use a fact that starts with `forall` at the right value, which nothing
written in Proverb here does yet.

`check.py` checks the examples, then 11 broken versions of the resolver and 7
strategies that return no proof or a wrong one. The compiler refuses all 18
with P0312, that there is no proof.

## What the interface has to settle

- **How much of `Term` is public.** Strategies that only call `open`, `cases`
  and the like do not depend on it. One that matches on it breaks when the
  compiler changes how it represents logic.
- **Where names come from.** `names!` works only in the closure after `by`, so
  a strategy takes its names as a parameter. That keeps everything a proof may
  open visible where the proof is, but it makes calls longer.
- **Failure messages.** The error says that no proof was found, at the
  strategy. It should show the goal the last step was left with, which
  `PROVERB_AUTO=1` prints for a compiler developer.
- **Storing the proof,** as for `auto!`: it searches again at every check.

## What got in the way

- **A bug on `main`.** A recursive logic fn could mean something else than it
  says. Pull request 452 fixed it on `main`; this branch does not have the fix,
  and the library is written to avoid the bug. The first version of `crush` was
  not: it never took a goal apart, so it proved 29 of the 60 and not 36.
- An argument of type `Option` is read as run-time code, so it cannot contain
  a closure or a call of a function parameter. A `let` before it helps.
- An enum used in logic cannot have a field `List<Self>` yet. So `Term` has
  calls with one argument.
- A `#[decreases]` logic fn with several nested branches takes seconds to
  accept. `Limit` counts down by structure instead.

## What is still wrong

The draft of RFC 0101 found these. Its examples show each.

- `names!` does not check that a body may be opened where it is named. It opens
  a private body of a child module that `unfold!` refuses (P0250).
- `names!` takes neither a path (`names!(inner::next)`) nor a fn with
  `#[decreases]`.
- `prove!(_)` works as a result, an argument and the value of a typed `let`,
  but not after the `by` of an operation, and only a strategy may follow it.
- A lemma with type parameters needs the type of its hypothesis written,
  `let ih: @(..) = lemma(rest);`. That is a bug of `main` in typing a recursive
  call.
- The limit counts evaluation steps and not the work of the built-in steps, so
  a strategy that calls `linear` in a loop can run for a minute.
