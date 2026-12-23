# A proof strategy you ask for by name

**Question.** The resolver of `spikes/verified-stages` (pull request 438)
needs about four times as many lines of proof as the same theorem takes in
Lean. Can a heavier proof search, used only where it is asked for, close that
gap without changing `_` or slowing down the programs that never ask for it?

**Answer.** Yes. The resolver goes from 295 lines of proof to 56, and checks
faster than before. For std and all 2,040 litmus and example programs, the
compiler produces exactly the same Core as without the change.

This branch changes the compiler, so it is for reading and trying out, not for
merging: a new procedure needs an RFC first (`logic.hole.narrow` closes the
list). It contains pull requests 441 and 442.

## What it looks like

`auto!(a, b, ..)` stands where `_` can, and after `prove!(P) by`. Each name is
a lemma it may use or a definition it may open. It sees the same facts as `_`.

```rust
logic fn sorted_insert(xs: List<Nat>, y: Nat, h: @(sorted(xs))) -> @(sorted(insert(xs, y))) {
    match xs {
        List::Nil => auto!(sorted, insert, at_least),
        List::Cons(_x, rest) => {
            let ih = sorted_insert(rest, y, auto!(sorted));
            auto!(sorted, insert, at_least, at_least_less, at_least_insert)
        }
    }
}
```

You still choose the induction and the lemmas. `auto` never does an induction,
and it never looks at a definition or a lemma that is not named.

## How it works

It is `compiler/crates/elab/src/from_typed/auto.rs`, about 1,600 lines. It
returns a proof term, and the kernel checks that term like any other, so a bug
in it can refuse a good program or waste time, but not accept a bad one.

1. Take the goal apart: introduce `forall` and `==>`, split `&&`.
2. Add facts until nothing new appears: instances of quantified facts where a
   term matches, opened definitions, the branch of each `if` whose condition is
   known, conclusions whose premises hold, and equals for equals.
3. Stop when the goal is a fact, follows by `linear`, or the facts contradict
   each other.
4. Otherwise guess an instance, prove a premise separately, or split on an `||`
   or an undecided condition. Then start again.

One request takes at most 4,000 steps, 400 facts and 6 nested splits.

## Results

| The resolver | Written out | With `auto` | Lean by hand |
|---|---|---|---|
| Lines of proof, with the invariant's definition | 295 | 56 | 67 |
| Time to check | 3.1 s | 1.9 s | 1 s |

About 0.7 s of the 1.9 s is spent in `auto`, over 23 uses. The slowest use
takes 0.25 s.

I tuned `auto` on the resolver, so I then tried it on five things I had not
looked at. All of them check now, but only one did at the first attempt:

| File | What it proves | What `auto` lacked at first |
|---|---|---|
| `lists.prvb` | size and sum of `append` | using equations between lists |
| `lists.prvb` | `append` is associative, `rev` of `append` | rewriting a goal with such an equation |
| `sorted.prvb` | inserting keeps a list sorted and keeps its elements | `\|\|`, and an `if` inside the goal |
| `position.prvb` | a loop finds the first position of a value in a slice | conditions the code gives a name |
| `largest.prvb` | a loop finds the largest value of a slice | nothing |

Each of those files checks in about half a second or less. The missing steps
are all general ones, but expect the next examples to find more of them.

`check.sh` checks every file here and then `broken.py`. That breaks the
resolver in seven ways, states four false lemmas and leaves out a needed name
twice. The compiler refuses all thirteen.

## What the interface has to settle

- **One list or two.** The compiler can tell a lemma from a definition, so one
  list was enough here, instead of `open: [..]` and `use: [..]`.
- **What a function `gives`.** `_` proves those facts without being written, so
  there is no place to ask for `auto`. The resolver states what it needs just
  before the end, with `prove!(..) by auto!(..)`.
- **Failure messages.** It says only that no proof was found. It should say
  what it was left with, which `PROVERB_AUTO=1` prints for a compiler
  developer.
- **Storing the proof.** It searches again at every check
  (`logic.hole.store` would allow keeping the result).

It does not open functions with a `#[decreases]` measure yet, and nothing here
uses signed integers, traits or raw pointers.

## Compiler bugs found on the way

Both are on `main` and fixed on this branch:

- `let ih = lemma(rest);` for a recursive call gets a wrong type, so nothing
  after it can be proved. Writing the type out avoids it.
- `unfold!` of a recursive function is refused when an arm of its `match`
  contains an `if`.

One gap is left alone here: `_` as the proof argument of a recursive call is
refused with "no fact in scope", even when the fact is in scope.
