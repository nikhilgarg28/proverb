# RFC 0110: Equal snapshots give equal models

- **Status:** proposed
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
the snapshot, so this follows for every type. A hole does not find it, and
answers P0312. The caller has to know the step and write it:

```proverb-loose
rewrite snap!(e) => read_at(snapshots<T>(snap!(s)), 0, live);
prove!(e === s[0]);
```

or apply `congr` with the type's model function. Neither says anything about
the program. To spare callers this, the contracts of `std::slice` and
`std::array` that are being built (PR #472) state both equations, one after
the other.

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

- **What it reads.** An equation whose sides have type `Snap<T>`, whatever
  terms they are: `snap!(e) === read_at(snapshots<T>(snap!(s)), 0, live)` is
  one. It is a fact in scope, or one that `logic.hole.fact` already reads out
  of a fact: a side of `&&`, the conclusion of `==>`, a field of two equal
  constructors.
- **What it gives.** The equation of the two models, known like any other
  fact. It proves the conclusion of `a === b ==> p`, it contradicts
  `!(a === b)`, and with `a === None` it proves `b === None`. In a hole,
  `linear` can use it: `snap!(a) === snap!(b)` and `a < 5` prove `b + 1 < 7`.
  `by linear` alone reads what it read before (`logic.hole.linear.facts`).
- **Every type.** A type that declares its own model is included, and so is a
  struct, an `Option` or a slice that contains one.
- **One direction.** From `a === b` a hole does not prove
  `snap!(a) === snap!(b)`. For a model that leaves a field out it can be
  false. For one that does not, such as an integer's, it is true, but the
  search does not know which models those are. (A `bool` is its own model, so
  there the two equations are one.)
- **No rewriting.** The goal is not rewritten with the new equation:
  `f(a) <= f(b)` is not proved for a logic fn `f`, as from any other
  equation. `rewrite` is the way to write that.
- **Nothing on chains and calls.** Whether a hole proves `f(a) === f(b)` from
  `a === b`, or `a === c` through a `b` in between, is decided for every
  equation alike by RFC 0104, and this RFC says nothing about it.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/equal-snapshots.accept.prvb`, `litmus/logic-hole/equal-snapshots-declared-model.accept.prvb`, `litmus/logic-hole/equal-snapshots-known.accept.prvb`, `litmus/logic-hole/equal-snapshots-converse.reject.prvb`, `litmus/logic-hole/equal-snapshots-converse-integer.reject.prvb`, `litmus/logic-hole/equal-snapshots-no-rewrite.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | A contract that promises a snapshot also gives its callers the model. The author of a type is not asked for a lemma. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the proof is erased. |
| Modules, compilation and caching | Holes that are filled today are filled the same way. See [Cost](#cost). |
| C interoperability | None. |
| Diagnostics | Fewer P0312. No new code. |
| Trust model and Lean model | None. The proof is one use of `Eq.rec`, which the kernel checks. |

A model that leaves out a private field stays visible as a model only. A
client could already state both equations; this proves the second.

## Cost

The trial takes this step last, after everything the search does today has
failed. A hole that is filled today is filled by the same steps, and the new
facts do not count toward `linear`'s limit on them unless `linear` failed
without them. Where the search fails and a fact is an equation of snapshots,
the search runs a second time with the models' equations added.

Proving `std` for four targets took 32.6 and 32.6 seconds on `main`
(87d1ce765) and 32.9 and 33.4 seconds with the trial, both built with the same
settings on one machine. Runs vary by about one second. `std` has few such
facts today, so this measures the cost where the rule is not used.

## Alternatives

- **State both equations in each contract.** This works today, and it is what
  the slice contracts being built do. Every accessor and bulk write carries a
  second line that says less than the first, and every library author has to
  remember it.
- **Leave it to `rewrite`.** No change to the search. One line,
  `rewrite snap!(a) => snap!(b);`, proves the step today for every type. The
  user has to know that the snapshot and the model are two things, at the
  place where a proof that looks finished fails.
- **Let general steps cover it.** RFC 0104 proposes that a hole proves
  `f(a) === f(b)` from `a === b`. That does not give this equation: a hole
  would have to see that a model is a function of the snapshot, and the
  equation would serve only as a goal, not as a fact.

## Prior art

Lean's `simp [h]` closes `f a = f b` with `h : a = b` by rewriting, and its
`congr` tactic reduces that goal to `a = b`. Both work for any function. Here
only the model function is used, and only forward from a fact.

## Unresolved questions

None blocks the rule. Whether to accept it is
[the decision issue](../../issues/equal-snapshots-equal-models.md). The build
exists as a trial on the branch `claude/snapshot-model-facts`: about 270 lines
of the proof search, without its tests yet. After it, the second equation can
be dropped from the contracts of `std::slice` and `std::array`.
