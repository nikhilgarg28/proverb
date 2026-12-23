# What a proof hole may do by itself

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0104 (PR #502)
- **Blocks:** RFC 0104; a closed list of the steps of `_`
- **Rules:** `logic.hole.principle`, `logic.hole.goal`, `logic.hole.ruled-out`, `logic.hole`, `logic.hole.fact`, `logic.hole.narrow`

## Question

[RFC 0104](../design/rfcs/0104-proof-holes.md) gives a rule for which steps a
hole `_` takes by itself, now that heavier ones can be asked for by name
([RFC 0101](../design/rfcs/0101-proof-strategies.md)). The owner has made
them all. H2 changes what existing programs mean.

| # | Question | Options | Chosen |
|---|---|---|---|
| H1 | What decides whether a step is in `_`? | (a) two conditions: there is nothing to tell it, and it proves nothing twice; (b) a closed list with no reason given, as now; (c) facts and evaluation only, with `linear` always asked for by name | (a). With (c), every `a + b` and `v[i]` that needs arithmetic would need a proof written: 12% of the proofs measured |
| H2 | Does `_` prove a goal once in each case of a fact `p \|\| q`, or of a fact that is an `if`? | (a) no, but where the facts rule one side out it uses the other; (b) yes, as now; (c) yes, but at most 3 times, as `linear` does; (d) never use such a fact | (a). With (d), `for i in 0..8 { v[i] }` needs a proof |
| H3 | Does `_` prove a goal that is itself an `if` by proving both branches? | (a) yes: they are the goal's two parts; (b) no | (a) |
| H4 | How does the programmer split on `p \|\| q` where neither can be decided? | (a) a step `split_fact` of strategies; (b) a `match` on the proof, as for a declared `prop`; (c) a lemma of std | (b): it names the fact, and is how a declared `prop` is taken apart. RFC 0070 makes `\|\|` one. With (a), the step has to guess which fact is meant. The recommendation was (a) at first |
| H5 | `_` proves a `forall` goal for a new variable, and puts known values into facts as well as goals, and no rule says so. | (a) add the rules; (b) remove the steps | (a): both meet H1. 8% of the proofs measured use the first, and 6% use known values |
| H6 | Accept RFC 0104? | accept; reject | accept, after a fresh review and together with RFC 0101, whose steps it needs |
| H7 | Does `_` prove `f(a) === f(b)` from `a === b`, and `b === a` from `a === b`? | (a) both; (b) neither, and the programmer writes `congr` and `sym`, as now; (c) also `a === c` through a `b` in the facts | (a): both meet H1. The owner was told that with (c) the hole would have to pick `b`, which is not so: see H8 |
| H8 | `logic.hole.laws` proves `a == c` from facts `a == b` and `b == c`, in one step that does not chain. Does `_` do the same for `===`? | (a) yes, one step; (b) no, and `==` keeps its step; (c) no, and `==` loses its step | (a): the facts give `b`, so it meets H1, and in a trial it cost no measurable time |
| H9 | Does `_` read a fact `decide!(p) === true` as `p`, and `=== false` as `!p`, and prove such a goal from `p`, or from `!p`? | (a) yes, for each `p` that `decide!` takes; (b) no: as now it does so for a comparison only | (a): it meets H1. With (b), H2 (a) would stop `if decide!(p \|\| q) { _ } else { .. }` from proving its own condition |

## Said by the owner

- 2026-12-19: only the programmer introduces a case split on an enum or struct
  value.
- 2026-12-23: `_` does not get more complex, because of compile time. "maybe
  default prove or _ should be even simpler with even less search if we have
  library of tactics?" And: "can we tightly define the principle for what to keep
  inside _ vs not? Like why should rewrite be here? Or linear or compute?"

## Log

### 2026-12-23

Raised with the draft of RFC 0104. The first idea was to remove every split on a
fact, H2 (d). A trial build showed that 7 of the 648 programs that the compiler
accepts then stop working, a `for` that indexes an array among them, which led to
(a).

The owner went through the choices in the same discussion.

- H2 (a): "Yep a works. Are there other kinds of splits like this? Say with or or
  imply?" The owner was told that a `==>` fact is never split: it gives its
  conclusion where its premise is known. The same holds for `<==>` and
  `!(p && q)`. A `bool` value is treated as in H2.
- H7 (a): the owner raised `congr`, which the draft did not mention, and said of
  both steps "Yes these seem important".
- H1, H3 and H5 were shown as part of one list of what `_` does with each form of
  fact and goal, to which the owner had no objection.
- What `_` means is S12 of [proof-strategies](proof-strategies.md): it asks for
  `check`.
- H4 (b), which RFC 0070 records: "Yep a is right and this makes me think that we should add inductive props
  too and this style of proof matching?", where "a" was the `match`. RFC 0070 is
  being brought up to date for it.

A fresh review read this text together with RFC 0101. It found no way to have a
false proposition accepted. It found that the list of steps left out some that
accepted rules give (chapters 2, 22, 39 and 84), that the rule for known values was
narrower than RFC 0039's, and that `either`, a decided example, needs two cases by
the rule and so changes with `range`. It also raised H8.

H8 (a): the owner was told that the earlier reason against the step was wrong, and
was asked whether `_` should prove `a === c` "in one step, as it already does for
`==`". The answer was "Sure".

H9 (a): building the search showed the gap. The owner was shown the `if` on
`decide!(x < 3 || x > 10)` that would stop working, and was asked "Should `_` read
`decide!(P) === true` as `P`, and `=== false` as `!P`?", with (a) recommended. The
answer was "Yep".

H6: asked "Do you accept RFCs 0101 and 0104?", with accept recommended for both, the
owner answered "Yep I accept all your recommendations". The build is pull request
518. In a trial of it two decided examples needed an `if`, as RFC 0104 says, and
those two are changed here.
