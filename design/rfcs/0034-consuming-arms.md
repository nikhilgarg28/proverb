# RFC 0034: Consuming arms of a by-value `case`

- **Status:** draft
- **Issue:** issues/core-case-consume.md
- **Supersedes:** none

## Summary

A by-value `case` arm written with a binder list, `V(x..) =>`, moves the
scrutinee, and the list may be empty: `V() =>` moves a variant that has no
runtime payload. An arm written `V =>` leaves the scrutinee as it is
today. Elaboration drops an enum value by a `case` whose every arm is
written with a binder list, then drops the payload each arm binds.

Accepting this authorizes the revision of `core.check.case` (by value)
and of the drop row of `elab.table` given in spec chapter 35 (proposed),
and the grammar line of chapter 13 that goes with them. No other decision
changes. Nothing here is implemented or run; the examples are paper
examples until the build PR.

## Motivation

```
enum Maybe<T> { Nothing, Just(T) }

fn ignore<T>(m: Maybe<T>) {}
```

`Maybe<T>` is not plain, since `T` is a type parameter, so `m` is dropped
at the return. The drop of an enum value is the drop of its payload, which
depends on its variant, so it is a `case`. Chapter 13 says "by value, the
scrutinee operand is moved only in arms that bind a payload field by
value". In the `Nothing` arm nothing is bound, so `m` stays whole there,
of a type that is not plain. `end m` rejects it, and dropping it again is
the same `case`. No Core program ends `m`, so `ignore` has no translation,
and neither has any `match` on a generic enum that does not move the value
in every arm:

```
fn forget<T>(m: Maybe<T>) {
    match m {
        Maybe::Just(x) => {}     // x dropped at the end of the arm
        Maybe::Nothing => {}     // m whole here, and must be dropped
    }
}
```

## Design

```
case move m as h of {
    Nothing() => { ..; jump k() }           // m moved: nothing left to drop
    Just(x) => { $drop<T>(move x); end x; ..; jump k() }
}
```

A by-value arm is one of:

- `V(x..) => s`: the arm moves the scrutinee and binds `x..` to the
  variant's runtime payload fields, one name for each, as today. With no
  runtime payload the list is empty, `V() => s`, and the arm still moves
  the scrutinee.
- `V => s`: the arm leaves the scrutinee where it is, as today's arm that
  binds nothing.

So the rule "moved only in arms that bind a payload field" becomes "moved
only in arms written with a binder list". Which arms move is written in
the program, as it is today for arms with a payload; the change is that a
variant with no runtime payload can now be written either way. A `case` on
a `bool` or on a `copy` operand is unaffected in meaning: moving a copied
operand moves nothing.

Elaboration drops a value of an enum type that is not plain with a `case`
on `move p` whose every arm has a binder list, then, in each arm, the drops
of the bound payload in order, each bound local's `end`, and a jump to a
join point where the rest of the block continues. A `match` whose arm does
not move its scrutinee keeps writing `V =>`; the scrutinee, still whole in
that arm, is dropped at the end of the arm by the same rule.

### Why a binder list

This is K1 (a) of issue `core-case-consume.md`, recommended over two
alternatives:

- **`end` accepts a known payloadless variant.** `end x` would also accept
  `x` when a fact in `L` says its value is a variant with no payload that
  needs a drop. The checker would need a proof search in `end`, and Lean
  and Rust would have to agree on it.
- **A by-value `case` always moves.** Simpler to state, but a `match` that
  uses its scrutinee in an arm that binds nothing (`None => s.head`, as
  `values.match.move` allows) would need a `case` on the place instead.

With a binder list, the checker reads the arm's form, and the existing
rule for arms with a payload is unchanged.

## Rules

| Rule | Examples |
|---|---|
| `core.check.case` | `litmus/core-case-consume/generic-enum-ignored.accept.prvb`, `litmus/core-case-consume/generic-enum-matched.accept.prvb` |
| `elab.table` | `litmus/core-case-consume/generic-enum-ignored.accept.prvb`, `litmus/core-case-consume/generic-enum-matched.accept.prvb`, `litmus/core-case-consume/generic-enum-field-dropped.accept.prvb`, `litmus/core-case-consume/linear-payload-not-dropped.reject.prvb` |

The existing `litmus/values-match/match-moves-per-arm.accept.prvb` keeps
its meaning: its `None` arm is `V =>` and leaves `s.head` in place.

`linear-payload-not-dropped` is rejected by the drop row as today: the
drop of `m` reaches a payload of a type parameter marked `?Discard`. No
surface program is rejected by the revision of `core.check.case`:
elaboration writes the binder lists. Its Core rejections (an empty list for a variant with a
runtime payload, a list of the wrong length, a moved scrutinee used in an
arm with a binder list) are added to `litmus-chapter13/` by the build PR
from the Lean model; a design PR does not touch `lean/`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Plainness is chapter 13's definition. |
| Contracts, logic and proofs | None. The arm's fact `h: @(t === V(..))` is the same in both forms. |
| Ownership and permissions | An enum whose payload holds a permission is not plain; its drop moves the value and takes the payload apart, as for a struct. |
| Erasure and runtime behavior | The binder list is erased with the `case`: a match on the tag. An arm `V() =>` runs no code for the move. |
| Modules, compilation and caching | The JSON form of a by-value arm's binders becomes optional (`null` for `V =>`); the build PR changes the Lean export, the Rust form and erasure together. |
| C interoperability | None. |
| Closures | None. |
| Diagnostics | None: elaboration writes the lists. A Core rejection is an internal error. |
| Trust model and Lean model | The Lean CoreSpec relation and executable checker change first, then the Rust checker; the Lean/Rust differential test covers it. |

## Alternatives

See "Why a binder list". Leaving the rule as it is would leave generic
enums without drops.

## Prior art

Rust's MIR drops an enum through drop glue that switches on the
discriminant and drops the fields of the active variant; a `match` that
binds nothing leaves its scrutinee in place, and the drop at scope end
runs the glue. This RFC writes that glue as a `case` whose arms consume
the value.

## Unresolved questions

None open once K1 is decided (issue `core-case-consume.md`).

Implementation, once accepted: Lean `Syntax`/`Rules`/`Exec` (an arm's
binders become optional; `armState` moves the scrutinee when they are
present), the chapter 13 export and fixtures; the Rust chapter 13 form and
checker; erasure; then elaboration's enum drops and match arms.
