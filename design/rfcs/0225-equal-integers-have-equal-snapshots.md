# RFC 0225: Equal integers have equal snapshots

- **Status:** accepted
- **Issue:** issues/equal-integers-equal-snapshots.md
- **Supersedes:** none

## Summary

Where two integers are known to be equal as numbers, `_` also proves that
their snapshots are equal. The same goes for two `char`s. This changes one
sentence of [RFC 0110](0110-equal-snapshots-give-equal-models.md), which said
that a hole never goes from equal models to equal snapshots. Nikhil decided it
on 2026-12-31 ([record](../decisions/rfc-0225-accepted.md)). It is built, with
the build of RFC 0220, in a pull request that follows this one.

## Motivation

`Structural` (RFC 0052) has a law: where `a == b` is `true`, `a` and `b` are
the same value.

```proverb-loose
struct Point { x: u32, y: u32 }

// what the law asks for, one field at a time
fn back(a: u32, b: u32)
    needs(@(a === b))
{
    prove!(snap!(a) === snap!(b));
}
```

`a === b` compares numbers. `snap!(a)` is the number together with the proof
that it fits in 32 bits, and two proofs of one fact are the same proof, so the
snapshots are equal. No source program could say so: std has no lemma for it,
and RFC 0110 made a hole refuse it, because the search did not know which
models leave nothing out. Without it, neither std nor a user can write the law
for a type with an integer in it.

## Design

For a goal `x === y` whose sides have one bounded integer type (`Snap<u32>`,
`Snap<isize>` and so on), or both type `Snap<char>`, a hole may prove the
equation of their mathematical values instead. That equation is a goal like
any other: it can be a fact, or follow by `linear` from `a <= b` and `b <= a`.

- **It is tried last**, after every step that the search has today.
- **It answers a goal, and adds no fact.** The facts in scope are the same as
  before, so the limits on them are too.
- **Only the two sides of the goal.** For `p === q` between two structs, a
  hole does not put `snap!(p) === snap!(q)` together from the fields, and
  from `small(snap!(a))` it does not prove `small(snap!(b))`. A program
  proves the equation of the integers first and uses `rewrite` or `subst`.
- **Not for other types.** A model that a type declares may leave a field out,
  so the answer there is still P0312.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/equal-snapshots-converse-integer.accept.prvb`, `litmus/logic-hole/equal-snapshots-converse.reject.prvb`, `litmus/logic-hole/equal-integers-inside-a-struct.reject.prvb` |
| `types.logical.snapshot.int` | `litmus/logic-hole/equal-snapshots-converse-integer.accept.prvb`, `litmus/logic-hole/equal-integers-under-a-function.reject.prvb` |

`equal-snapshots-converse-integer` was a rejected example of RFC 0110. Its
outcome changes, and it is renamed.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | A law or a contract about snapshots can be proved from a comparison of integers. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the proof is erased. |
| Modules, compilation and caching | Holes that are filled today are filled the same way. A goal of this form that fails today costs one more search. |
| C interoperability | None. |
| Diagnostics | Fewer P0312. No new code. |
| Trust model and Lean model | None. The kernel checks the proof, which uses only `Eq.rec` and that two proofs of a proposition are equal. |

## Alternatives

- **A named lemma for each integer type** in std, and no change to the search.
  The writer of a law calls it for each integer field. Its cost is one trusted
  or generated lemma for each type, and a proof that looks finished fails
  until its writer finds the lemma. Nikhil chose the search.
- **An equation of snapshots as a new fact** for every equation of integers.
  It would also prove goals under a function, and it would double such facts
  in every scope.

## Prior art

Lean's `Fin.ext` says the same of a bounded number: it is determined by its
value. There it is a lemma, which a proof names or the `ext` tactic applies.

## Unresolved questions

None.
