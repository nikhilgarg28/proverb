# RFC 0076: Proof by cases on a value

- **Status:** proposed
- **Issue:** issues/proof-by-cases-on-values.md
- **Supersedes:** none

## Summary

Three rules change so that a proof can go by cases on a value:

1. `logic.hole.fact`: proof search proves a goal by cases on an enum or
   struct value that a `match` fact matches on. The owner chose this on
   2026-12-13 06:03Z ("Yes, split by cases").
2. `core.syntax.terms`: the core's `cases t : R` is dependent: `R` is a
   function of the enum's snapshots, so a proof by cases on a run-time
   value is a `cases` whose `R` is a proposition about it. The owner chose
   this on 2026-12-13 09:20Z ("Yes, dependent cases").
3. `logic.hole.linear.facts`: `linear` reads the value of a primitive
   operation's result, which the core names with its value
   ([core.ctx](../../spec/13-core.md)). This is the build's proposal, not
   yet an owner decision: decision P3 in the issue.

The specification text is in this PR. Accepting the RFC authorizes the
builds of all three. Run so far, on the build branch: the examples below
were checked with `proverb check --chapter13` (accept examples are
accepted, reject examples give the error marked), and the Lean model of
dependent `cases` passes its kernel tests (473/473).

## Motivation

```proverb
fn pick(r: Option<Dir>) -> (n: u32)
    gives(@(match r { Some(Dir::Left) => n == 1, Some(Dir::Right) => n == 2, None => n == 3 }))
{ .. }

fn through(r: Option<Dir>) -> u32 {
    let n = pick(r);
    positive(n)        // needs 1 <= n && n <= 3
}
```

`1 <= n && n <= 3` holds in every case of `r`, but no single fact says so;
search must go through the cases. Std needs the same step: the default
`PartialOrd::lt` reads `partial_cmp`'s `match` contract.

A union whose variant a fact names (`litmus/ops-union/union-known-variant.accept.prvb`)
needs the same reasoning in the core: the run-time value's snapshot is
split, and each arm proves its case. With a `cases` whose result type is
fixed, an arm cannot use that it is in its own variant.

`-(x as i64)` on `x: u32` needs `x as i64 != i64::MIN`. The cast's result
is a defined logical variable whose value is `x`, but `linear` treated it
as an unknown atom.

## Design

**Split on a value** (`logic.hole.fact`). When the goal is not otherwise
known, search picks a value of an enum or struct type that a `match` fact
in scope matches on, and proves the goal in each variant: the fields
become new variables, and the facts that mention the value are taken at
the variant (so the `match` fact reduces to its arm). Inside a split it
splits again at most three deep, which reaches a nested pattern's payload.
A value of a recursive type is not split. The fact must mention a variable
of the goal. The proof is a `rec` on the value's model, checked by the
kernel before it is used.

**Dependent `cases`** (`core.syntax.terms`). `cases t : R {a1, .., an}`
eliminates `t`, a snapshot of an enum, into `R`, a function of the enum's
snapshots to types; each arm is a function of its variant's payload to
`R` at the snapshot made of it, and the analysis is of type `R t`. The old
form is the case `R = fun _ => A`. `R` may be a family of propositions,
which makes the analysis a proof. In the snapshot encoding it lowers to
`Bool.rec` whose motive is `b ↦ Π(p: fam b), R ⟨b, p⟩`; arms agree with
their case by `PSigma`/`PUnit` eta.

**Defined results in `linear`** (`logic.hole.linear.facts`). An atom that
is a primitive operation's result equals its value, read one result at a
time, so `x as i64` is `x`. A signed value with no defining operation,
`x: i64`, is still an unknown atom.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/match-value-cases.accept.prvb`, `litmus/logic-hole/match-value-case-fails.reject.prvb` |
| `core.syntax.terms` | `litmus/ops-union/union-known-variant.accept.prvb` |
| `logic.hole.linear.facts` | `litmus/logic-hole/linear-defined-value.accept.prvb`, `litmus/logic-hole/linear-defined-value.reject.prvb` |

`core.syntax.terms` has no rejection example: a source program cannot
reach the core's rejection of an ill-typed arm, which elaboration never
emits. The Lean kernel tests cover it (an arm proving another variant's
case is rejected, and so is a family of propositions placed at the sort
of types).

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | More goals are proved by search; no program that was accepted is rejected. A split costs a proof per variant, bounded by the depth limit. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: proofs and `cases` on snapshots are erased. |
| Modules, compilation and caching | The split runs only as search's outermost step, so the std build time is unchanged (measured ~50 s, release). |
| C interoperability | None. |
| Diagnostics | None new. |
| Trust model and Lean model | `cases` changes in the Lean kernel model first; the Rust checker mirrors it and the exported corpus is compared. Search proofs stay checked by the kernel. |

## Alternatives

- Keep search without the split; users write the `match` proof by hand.
  The std `PartialOrd` defaults would need hand proofs.
- Split inside every search step: tried, and it made the std build take
  over ten minutes. Hence the outermost-step limit.
- Keep `cases` non-dependent and prove a variant's case with an equation
  carried into each arm (`t === C(..)`): it needs a separate equality
  proof per arm, and the core would restate what the dependent eliminator
  gives directly.

## Prior art

Lean's and Coq's `cases`/`destruct` tactics split a value and rewrite the
hypotheses that mention it; dependent elimination (`rec` with a motive) is
the standard eliminator of inductive types in both.

## Unresolved questions

- P3 in the issue: confirm the `linear` reading of defined results.
- Order of the build: this PR, then the search build (split, `linear`),
  then the dependent `cases` build (Lean done, Rust in progress), then the
  search step that uses it for `union-known-variant`.
