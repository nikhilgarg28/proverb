# RFC 0119: A denied conclusion denies the premise

- **Status:** accepted
- **Issue:** issues/denied-conclusions.md
- **Supersedes:** none

## Summary

When `_` knows `p ==> q` and `!q`, it also knows `!p`. It reads the negation of
`||`, `&&`, `==>` and a comparison the same way, by form. This changes
`logic.hole.fact`, and one sentence of `logic.hole.principle`. It adds no rule and
no trust. The owner accepted it on 2026-12-24, first
[that `!q` denies `p`](../decisions/denied-conclusion-denies-the-premise.md) and
then [the reading by form](../decisions/denied-is-read-by-form.md). A trial of the
compiler runs this RFC's examples with the outcomes given here; the compiler on
`main` rejects the accepted ones.

## Motivation

A helper that returns a `bool` says in its contract what the `bool` means. The
caller returns early, and then needs the opposite:

```proverb-loose
fn outside(i: usize, lo: usize, hi: usize) -> (r: bool)
    gives(@(r <==> (i < lo || i >= hi)))
{ i < lo || i >= hi }

fn get(v: &[u32], i: usize, lo: usize, hi: usize) -> u32
    needs(@(hi <= v.len()))
{
    if outside(i, lo, hi) { return 0; }
    v[i]            // P0312: cannot prove that `v[i]` is in bounds
}
```

After the `return`, `r` is `false`, and one half of the `<==>` is
`i < lo || i >= hi ==> r`. So `i < hi` follows from the facts by their form
alone. `_` proves `!(i < lo || i >= hi)` if that is the goal, because it can then
assume the opposite and find `False`. It does not find `i < hi`, because the
goal does not say which negation is wanted, and `linear` reads no implication
(`logic.hole.linear.never`). The programmer has to write the steps:

```proverb-loose
let no: @(!(i < lo || i >= hi)) = _;
let in_range: @(!(i >= hi)) = _;
v[i]
```

Both lines are needed, and neither says anything about the program.

The mirror image, `p ==> q` with `p` known, already gives `q` as a fact that
`linear` can use.

## Design

`logic.hole.fact` uses the conclusion of a `==>` fact whose premise is known. It
now also uses the negation of the premise where the conclusion is **denied**. Both
words are read by the proposition's form:

| Proposition | Is known where | Is denied where |
|---|---|---|
| any `p` | `p` is a fact | `!p` is a fact |
| `p && q` | `p` and `q` are known | `p` or `q` is denied |
| `p \|\| q` | `p` or `q` is known | `p` and `q` are denied |
| `p ==> q` | `p` is denied, or `q` is known | `p` is known and `q` is denied |
| `!p` | `p` is denied | `p` is known |
| `x === y` | `y === x` is a fact | `y !== x` is a fact |
| `decide!(p) === true` | `p` is known | `p` is denied |
| `b === false`, for a `bool` | `b === true` is denied | `b === true` is known |
| a comparison, as `x < 7` | the negation of its opposite is a fact, as `!(x >= 7)` | its opposite is a fact, as `x >= 7` |

`p <==> q` is `(p ==> q) && (q ==> p)`, so the table covers it. The "known" column
is what a premise already meant for `&&` and `||`; the other rows are new there.

A fact that is a negation gives facts in the same way:

- `!(p || q)` gives `!p` and `!q`.
- `!(p && q)` gives `!q` where `p` is known, and `!p` where `q` is.
- `!(p ==> q)` gives `p` and `!q`.
- `!!p` gives `p`. A helper that promises `r <==> a != b` needs this: where `r` is
  `false`, the denied premise is `a != b`, and the caller wants `a === b`.

The last two give `p` only where `p` can be decided: an equation or a comparison of
numbers, or that a `bool` is `true` or `false`. For any other `p`, `!!p` does not
prove `p` in Proverb's logic.

```proverb-loose
logic fn negated(p: Prop, x: Nat, h: @(x < 7 ==> !p), k: @(p)) -> @(x >= 7) { _ }        // accept
logic fn neither(p: Prop, x: Nat, h: @(!(p || x < 7))) -> @(x >= 7) { _ }                // accept
logic fn converse(p: Prop, x: Nat, h: @(p ==> x < 7), n: @(!p)) -> @(x >= 7) { _ }       // reject: does not follow
logic fn one_of_them(p: Prop, x: Nat, h: @(!(p && x < 7))) -> @(x >= 7) { _ }            // reject: does not follow
logic fn twice(p: Prop, h: @(!!p)) -> @(p) { _ }                                         // reject: `p` is not decided
```

- **What it gives is a fact.** It is known like any other, so `linear` uses it in
  a hole, and it can be the premise, or deny the conclusion, of the next
  implication. Every fact given is a part of one in scope or the negation of such
  a part, and there are finitely many, so this ends.
- **It meets `logic.hole.principle`.** The facts alone decide the step, so there is
  nothing for the programmer to name, and no goal is proved twice. The principle
  lists the goals a step may leave, and had only the premise of a fact. It now also
  has the negation of a fact's conclusion.
- **Form only.** A comparison is denied by its opposite as written, and not by
  one that implies it. With `p ==> x < 7` and `x >= 9`, `!p` is a fact once
  `x >= 7` is stated. Otherwise every implication in scope would cost a run of
  `linear`. In the same way `x === None` is not denied by `x === Some(3)`, though
  the two contradict each other. (Where the goal itself is `!p`, a hole assumes `p`
  and finds the contradiction, as today.)
- **Opposites.** The opposite of `x < y` is `x >= y`, and that of `x <= y` is
  `x > y`. A side without variables is read by its value, so `x < 3 + 4` in a
  contract and `x >= 7` in an `if` are opposites.
- **A `||` fact still tries its sides.** `y <= 3 || x < 7` with `x >= 9` gives
  `y <= 3`, because `logic.hole.ruled-out` proves that the other side is impossible,
  by arithmetic if need be. `y > 3 ==> x < 7` says the same and does not, because no proof is
  searched for on behalf of an implication. The `||` rule stays as it is, and this
  RFC does not extend its cost to every implication in scope.
- **`by linear` alone** reads what it read before (`logic.hole.linear.facts`).

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/denied-conclusion.accept.prvb`, `litmus/logic-hole/denied-connectives.accept.prvb`, `litmus/logic-hole/denied-comparison.accept.prvb`, `litmus/logic-hole/denied-comparison.reject.prvb`, `litmus/logic-hole/denied-premise.reject.prvb`, `litmus/logic-hole/denied-and.reject.prvb`, `litmus/logic-hole/denied-negation.accept.prvb`, `litmus/logic-hole/denied-negation.reject.prvb` |
| `logic.hole.principle` | `litmus/logic-hole/denied-conclusion.accept.prvb`, `litmus/logic-hole/denied-comparison.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | A caller can use `r <==> p` where `r` is `false` as it does where `r` is `true`. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the proof is erased. |
| Modules, compilation and caching | See [Cost](#cost). |
| C interoperability | None. |
| Diagnostics | Fewer P0312. No new code. |
| Trust model and Lean model | None. Each step is a term that the kernel checks. |

## Cost

The step is a lookup of facts by the identity of their terms, with one proof to
write where a lookup succeeds. It starts no search. As before, it is taken only
after the steps that need no new fact have failed.

Proving `std` for its targets took 38.9 and 38.6 seconds of processor time without
the rule and 39.1 and 38.8 with it, in turn on one machine (27.9 and 26.1 seconds of
wall time against 26.3 and 25.4). All 2,860 single-file programs of the repository
took 570 seconds in total without it and 569 with it. Programs made to stress the
search, such as one with 48 calls and a loop with 24 index reads, take the same time.
Both compilers were built from the search that PRs #592 and #590 bring.

One of those programs changes its result:
`litmus/logic-prop/witness-as-logical-result.accept.prvb`, which the compiler refuses
today, is accepted. The conclusion of its implication is a `&&` whose right side
needs the left as a proof.

## Alternatives

- **Leave it to the programmer.** `let no: @(!p) = _;` works today, once for each
  step. The programmer has to know that `_` can prove the negation but does not
  use it, at the place where a proof that looks finished fails.
- **Only `p ==> q` with `!q`.** The rule is shorter. The program in the
  motivation stays rejected, because its premise is a `||`, and so does an
  `if x >= 7` where the contract says `x < 7`.
- **Let `linear` read implications.** It would have to try cases, which
  `logic.hole.linear.never` rules out for the sake of its cost.
- **Prove each conclusion's negation by a full search.** This would accept the
  program with `x >= 9` as well. It costs one search per implication in scope for
  every hole that needs more than a known fact.

## Prior art

Lean's `grind` does the same step: from a true `a → b` and a false `b` it takes `a`
to be false, and it pushes truth values through `∧`, `∨` and `¬`
(`Lean/Meta/Tactic/Grind/ForallProp.lean` and `Propagate.lean` in Lean 4.36).
There it is one part of a larger search. Here it is the whole step.

## Unresolved questions

None.
