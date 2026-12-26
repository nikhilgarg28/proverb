# Whether `rewrite` is still needed once strategies exist

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, accepting RFC 0120 (PR #604)
- **Blocks:** [RFC 0120](../design/rfcs/0120-remove-rewrite.md), which removes `rewrite` from the language
- **Rules:** `logic.rewrite`, `logic.rewrite.compare`, `logic.unfold.open`, `logic.eq.replace`, `syntax.lex.rewrite`

## Question

[RFC 0101](../design/rfcs/0101-proof-strategies.md) gives steps that open a
definition and replace equals in a goal. `rewrite` does the same as a statement, for
the rest of its block. Does the language need both?

| Today | With strategies |
|---|---|
| `rewrite a => b by h; _`, on a goal | `prove!(_) by \|g: Goal\| g.substitute().check()` |
| `rewrite f(x) => unfold!(f(x)); _`, on a goal | `prove!(_) by \|g: Goal\| g.open(names!(f)).check()` |
| the same, on a fact | `g.learn(names!(f))` |
| a value of type `Turn<n>` used as `Turn<m>` | `t by h` (`logic.transport`) |

What would be lost is the reach of one `rewrite`: it covers every proof to the end
of its block, those of `a + b` and of what a function returns among them. Without
it, the programmer states the fact once and `_` uses it:

```
let ok: @(a < 32) = prove!(_) by |g: Goal| g.learn(names!(small)).check();
v[a]
```

| # | Question | Options |
|---|---|---|
| W1 | Does `rewrite` go? | (a) yes, if converted proofs come out as short and check as fast; (b) no. **The owner chose (a)** |
| W2 | What becomes of `unfold!`? | (a) it stays only in signatures, where it states a definition's body and nothing is proved, and proofs open definitions by strategies; (b) it stays as it is, usable anywhere. **The owner chose (b)** |

Four smaller choices follow from W1 (a). RFC 0120 is written with the recommended ones,
and **the owner chose (a) for all four** by accepting it.

| # | Question | Options |
|---|---|---|
| W3 | What is the word `rewrite` afterwards? | **(a) recommended:** reserved, as `import` is, so that the old statement gets an error that says what to write; it can become a name later. (b) an ordinary name at once |
| W4 | Are both ways accepted for a time? | **(a) recommended:** no, the repository is converted first and one build removes the statement. (b) a warning for some releases |
| W5 | Do strategy steps replace along `p <==> q`? | **(a) recommended:** no, a fact `p <==> q` is used by its two halves; `rewrite` along one was never supported by the compiler. (b) yes, by a lemma for each form of a proposition or by an axiom |
| W6 | What becomes of the statement `unfold E;` in the draft of RFC 0063 (pull request 191), which is short for `rewrite E => unfold!(E);`? | **(a) recommended:** it is dropped from the draft, since `g.open(names!(f))` does its work where it is needed. (b) it stays, with a meaning of its own |

## The plan

1. Build RFC 0101, once it is accepted.
2. Convert the proofs of the heap and of `Vec`, which use `rewrite` most, and compare
   their length and the time to check them.
3. If they are as short and as fast, a small RFC removes the word. If not, the
   proofs that got worse show what `rewrite` is still for.

Nothing changes for existing code until then.

## Log

### 2026-12-23, project thread "Brainstorm compiler verification"

The owner asked: "Do we still need rewrite as language word vs proof search
strategy?" The plan above was the answer, and the owner said "Yes please do" to
recording it. W1 is answered by step 2.

A small example of each row of the first table was tried, on trial builds or on
today's compiler, and works. No proof of std has been converted. std on `main` has
199 rewrites. In 141 of them only one expression follows. The heap and `Vec`
branches have about 1,150 more. `logic.rewrite.compare` says that a rewrite also
changes how types compare, but today's compiler refuses `Turn<n>` for `Turn<m>`
under one.

The owner then asked whether `unfold!` goes too, which is W2. std on `main` writes
`unfold!` in 898 places: 658 inside a proof, 228 of those in a `rewrite`, and 240 in a
signature, as in `gives(@(unfold!(Self::step(self, item, final!(self)))))`. A
strategy cannot replace the last kind, since callers may not open `step`
themselves. W2 (a) was recommended. The owner chose (b): "Unfold makes sense though
once it's in the language we should permit its usage anywhere not just
signatures". `unfold!(f(x))` is a term for the body of `f`, and a term may be written
wherever a term may.

### 2026-12-23, project thread "Build proof strategies"

Step 2, for logic fns. Two sets of proofs were converted by hand and by script, on
branch `claude/project-thread-uwy26i`: those about lifetimes, and the first 4,949
lines of the heap's proofs from pull request 463, which have 136 lemmas with a
`rewrite`. Work is counted in instructions of a release build on one thread, less
the 1.13 billion that an empty package takes.

| Proofs | Lines | Work to check |
|---|---|---|
| Lifetimes, with `rewrite` | 738 | 0.32 billion |
| Lifetimes, a strategy for each `rewrite` | 511 | 0.35 billion, 10% more |
| Lifetimes, one `search` for each lemma | 99 | 1.14 billion, 3.5 times as much |
| Heap, with `rewrite` | 4,949 (4,353) | 11.6 billion |
| Heap, with strategies | 2,290 | 14.3 billion, 23% more |

The heap with `rewrite` was counted with 17 of its lemmas already converted, the
4,353 lines, since the compiler refused those as written when the comparison began.

132 of the 136 lemmas are left without a `rewrite`. Most are a single `search` that
names the definitions and lemmas it needs. The extra work is spread over the terms
that `search` builds, and no part of it stands out. How `search` is
asked matters: for `distinct_cells`, one `search` with ten names takes 0.7 billion
more than two, the first for an equation that the second then uses.

No strategy was found for the other four:

| Lemma | What is missing |
|---|---|
| `stride_of` | Replacing equals in a fact: the goal is about `n`, the lemma about `layout_size<T>()`, and `substitute` rewrites the goal only. `fact.with` does it in a strategy written for this |
| `CellSides::none_of` | `search` does not see that a struct equals a literal when it learns so from what a call returns |
| `coherent_swap`, `coherent_carve` | Not known. They are the longest, with 8 and 14 rewrites |

So the proofs are less than half as long, and slower to check.

Then the run-time fns, where a `rewrite` also reaches the proofs of `a + b` and of
what the fn returns.

- **std has 108, and needs none of them.** They are one statement in each shift, bit
  and `!` operator of the twelve integer types, about the operator's own bound. With
  all of them deleted std checks, on `main`'s compiler too. Pull request 576 deletes
  them. Checking std takes 1.5% fewer instructions without them.
- **Pull request 463 has 62, for the heap, `Box` and `Vec`.** Each stands in a named
  proof, `let ok: @(..) = { rewrite ..; _ };`, so none uses the reach. Its std does not
  run on a compiler with strategies yet, so they were not converted in place. They
  have ten shapes, by the number of equations and by what follows. Each shape was
  written in a small package, inside a run-time fn, with a `rewrite` and without.

| Ten shapes, 12 times each | Lines | Work to check |
|---|---|---|
| With `rewrite` | 2,238 | 0.46 billion |
| `substitute`, `open`, or a plain `_` | 1,806 | 0.48 billion, 5% more |
| `search` | 1,794 | 0.61 billion, 33% more |

Two of the ten need only `_`. Seven need one or two steps, and the one that goes
on to use a lemma needs `search` with the lemma's name.

This answers step 2 of the plan. Proofs come out shorter everywhere, and take from
5% to 23% more work to check. Four lemmas still need `rewrite`. By the test that the
plan set, as short and as fast, W1 (b) is recommended: `rewrite` stays, and
strategies are used where they are shorter.

### 2026-12-24, project thread "Build proof strategies"

The owner picked W1 (b), then asked: "Wait - why did we reverse our position on
rewrite? Why did you recommend to keep it instead of removing it". The figures above
come from the search as it was before pull request 592, and most of the extra work
was the search's own. So W1 is open again, and the proofs were converted and counted
once more on top of 592.

**Everything converts.** The four heap lemmas that had no strategy now have one:
`search` passes a known value from one equation to the next, and reads what the
propositions in a fact open to. In a copy of std, all 274 `rewrite`s that pull request
576 left were converted, and std checks. That needed one addition, `names!` taking
`<Self as PartialEquiv>::equiv`, since a tuple has no `Self::equiv`.

Work is counted as before, less the 1.16 billion instructions of an empty package,
and for std it is all of a check from nothing.

| Proofs | Lines, with `rewrite` | Lines, without | Work, with | Work, without |
|---|---|---|---|---|
| Heap, 136 lemmas | 4,353 | 2,181 | 5.95 billion | 6.17 billion, 3.6% more |
| Lifetimes | 738 | 511 | 0.285 billion | 0.275 billion, 3.7% less |
| Ten run-time shapes, 12 times each | 2,238 | 1,806 | 0.37 billion | 0.42 billion, 15% more |
| std, the five files that have a `rewrite` | 7,032 | 6,631 | 38.7 billion | 41.9 billion, 8.4% more |

The extra work in std is mostly in the 88 proofs about `==` on tuples of up to
twelve parts, which carry two dozen type parameters each, and no one step stands out. A
program that uses std does not pay it, since std is checked when the compiler is
built. Looking for its cause found two walks that read shared terms again and again.
With both fixed, std without `rewrite` takes less work (41.9 billion) than std with it
took before (44.0 billion).

Not converted: the litmus examples, where 516 files have about 1,790 `rewrite`s, some
of them there to test `rewrite` itself, and the rest of the heap branch.

W1 (a), `rewrite` goes, is now the recommendation. No proof was found that needs it,
proofs are shorter without it, and the extra work is small where programs pay it.

### 2026-12-24, project thread "Build proof strategies": W1 decided

The owner chose "Remove it" for "Remove `rewrite` from the language, now that
strategies can replace it?". So W1 is (a). RFC 0120 drafts the language without it and
adds W3 to W6. std, the examples and the litmus files are converted in pull
requests of their own, which the owner reviews.

The entry above says that 516 litmus files write `rewrite`. That count missed statements
in the middle of a line and the cases in `litmus-packages/`. There are 721: 663 files, 325
of them accepted, and 58 cases.

A trial on 241 of the accepted files converted 563 of 593 places with a script. 273 of them needed nothing in place of the statement. Each kind
of place that the script left was converted once by hand.

### 2026-12-24, project thread "Build proof strategies": W3 to W6 decided

The owner chose "Accept it" for "Accept RFC 0120, which removes `rewrite`, with its four
recommendations?". W3 to W6 are (a). What is left is the build: std
([#607](https://github.com/nikhilgarg28/proverb/pull/607)), then the litmus files, the
compiler's test programs and the examples, and last the statement itself.

### 2026-12-24, project thread "Build proof strategies": five examples proved again

Five of the litmus files that main can't check were converted wrongly. Their `rewrite`
changed the type of the proof after it, and the `let known = ..` in its place doesn't.
The Box/Vec branch showed it, and with their last lines proved from the facts above them
they check there. Whoever converts a `rewrite` that a returned proof follows should state
a proof, `prove!(_) by |g: Goal| g.substitute().check()`, not the name of the old one.

### 2026-12-24, std with `Box`, `Vec` and the arenas

The owner chose W1 (a), and RFC 0120 removes the statement (pull request 604). This
branch converts what the heap's branch adds to std: 2,633 `rewrite`s in 921 lemmas, 38
functions and the generated tuple laws. None is left.

| std and foundation, checked from nothing | With `rewrite` | Without |
|---|---|---|
| Lines changed | 7,508 | 3,486 |
| One thread, three runs each | 53.4 s, 58.4 s, 54.0 s | 48.7 s, 41.6 s, 50.6 s |
| Four threads, two runs each | 36.7 s, 36.8 s | 33.6 s, 32.1 s |
| Memory, one thread | 3.87 GB | 3.49 GB |

The time is wall time, which varies on this machine, so read it as "not slower".

`std::proof` is now defined in `foundation::proof`, and std re-exports it, because
foundation's proofs use strategies too. A program sees no difference.

Four gaps in the compiler were in the way, and are fixed on this branch: an equation
between two claims (they are in a higher universe), and three in how a lemma over any
type is opened at a claim. Two are left:

- a lemma over any type that a program declares itself, called at a claim, ends in
  P0907. std's `logical::sym`, `trans` and `subst` work there.
- a tuple of claims, as in `p((x, y))` for `p: (HeapStake, HeapStake) -> Prop`, can't be
  replaced in, by `rewrite` or by a strategy. `p(x)(y)` works.

### 2026-12-24, project thread "Build proof strategies": the statement is gone

With [#651](https://github.com/nikhilgarg28/proverb/pull/651) the compiler no longer has the
statement, from the parser to the proof search, and neither does the Lean reference. `rewrite` is a reserved word, and P0017 says what to write
instead (`syntax.lex.rewrite`). Taking it out removed about 950 lines of compiler code and
added no step to the search.

- A fact that a `?` continues with (`ops.try.fact`) was found through the same marker as a
  proof compared along a `rewrite`. It keeps a marker of its own.
- `examples/arena.prvb` still writes `rewrite`. It is a study in a spelling that today's
  parser does not read, over lemmas that std does not have, so nothing could check a
  conversion. Its header says so now.
- `old-statement` and `old-statement-with-a-proof` in `litmus-packages/without-rewrite` say
  that the parser rejects them (`"stage": "syntax"`). Their programs and errors did not
  change.

Left: the chapters. Chapter 120's rules move to chapters 5 and 30, and the rules
`logic.rewrite*` go.
