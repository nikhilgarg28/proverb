# RFC 0110: Equal snapshots give equal models

- **Status:** draft
- **Issue:** issues/equal-snapshots-equal-models.md
- **Supersedes:** none

## Summary

When a fact says that two values have equal snapshots, `_` knows that they
have equal models. This adds one sentence to `logic.hole.fact`. It adds no
rule and no trust. A trial of the compiler runs this RFC's examples with the
outcomes given here; the compiler on `main` rejects the accepted ones.

## Motivation

A contract that hands out part of a value should promise its snapshot. The
snapshot has everything, and a model may leave fields out
(`types.logical.model`):

```proverb-loose
fn first<T>(s: &[T]) -> (e: &T)
    needs(live: @(0 < s.len()))
    gives(@(snap!(e) === read_at(snapshots<T>(snap!(s)), 0, live)))
```

The caller usually wants the model: `e === s[0]`. A model is a function of
the snapshot, so this follows for every type. A hole does not find it today,
and answers P0312. The caller must write the step with the model function
spelled out:

```proverb-loose
let same: @(e === s[0]) = congr(h, |v: Snap<T>| T::model(v));
```

So the contracts of `std::slice` state both equations, one after the other.

## Design

```proverb-loose
fn same<T>(a: &T, b: &T)
    needs(@(snap!(a) === snap!(b)))
{
    prove!(a === b);        // accepted
}
```

The language fixes the function here, so the search has nothing to choose:
every type has exactly one model function, and it is total on snapshots.

- **What it reads.** An equation in scope between the snapshots of two values
  of one type, or one that `logic.hole.fact` already reads out of a fact: a
  side of `&&`, the conclusion of `==>`, a field of two equal constructors.
- **What it gives.** The equation of the two models. Like any known fact, it
  is available to `linear`, so `snap!(a) === snap!(b)` and `a < 5` prove
  `b + 1 < 7`.
- **Every type.** A type that declares its own model is included, and so is a
  struct, an `Option` or a slice that contains one.
- **One direction.** From `a === b` a hole does not prove
  `snap!(a) === snap!(b)`. That is false where a model leaves a field out.
- **One step.** The search does not look for an equation of snapshots in
  order to prove one of models, and it does not look for snapshots inside
  other terms.
- **No rewriting.** `f(a) === f(b)` is not proved for a logic fn `f`. For
  that, write `rewrite` or `congr`, as for any other equation.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/equal-snapshots.accept.prvb`, `litmus/logic-hole/equal-snapshots-declared-model.accept.prvb`, `litmus/logic-hole/equal-snapshots-converse.reject.prvb`, `litmus/logic-hole/equal-snapshots-no-rewrite.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | A contract that promises a snapshot also gives its callers the model. The author of a type is not asked for a lemma. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the proof is erased. |
| Modules, compilation and caching | The search builds one more small proof per equation of snapshots, and only for facts of that form. See [Cost](#cost). |
| C interoperability | None. |
| Diagnostics | Fewer P0312. No new code. |
| Trust model and Lean model | None. The proof is one use of `Eq.rec`, which the kernel checks. |

A model that leaves out a private field stays visible as a model only. A
client could already state both equations; this proves the second.

## Cost

A fact is tested for the form `x === y` at a snapshot type before anything
else is done. For an integer, a `char` or a type parameter's value the
equation of models is then added to the facts. For any other type it is built
only where the goal is itself an equation, and compared with that goal.

Proving `std` for four targets took 32.0 and 31.8 seconds on `main`
(87d1ce765) and 31.7 and 33.2 seconds with the trial, both built with the same
settings on one machine. That is within the spread between runs. `std` has few
such facts today, so this measures the test for the form and little else.

## Alternatives

- **State both equations in each contract.** This works today, and it is what
  the slice contracts do. Every accessor and bulk write carries a second line
  that says less than the first, and every library author has to remember it.
- **Keep `congr` as the only way.** No change to the search. The user writes a
  closure that names the type's model function, for a step that holds for
  every type.
- **Let the search apply `congr` generally**, for any function. The search
  would have to choose the function, which makes its cost and its outcome hard
  to predict. `congr` stays explicit.

## Prior art

Lean's `simp` closes `f a = f b` from `a = b` by rewriting, and its `congr`
tactic splits such a goal. Both work for any function. Here only the model
function is used, and only forward from a fact.

## Unresolved questions

None blocks the rule. Whether to accept it is
[the decision issue](../../issues/equal-snapshots-equal-models.md). The build
is ready as a trial: about 200 lines of the proof search, with the examples
here as tests. After it, the second equation can be dropped from the
contracts of `std::slice` and `std::array`.
