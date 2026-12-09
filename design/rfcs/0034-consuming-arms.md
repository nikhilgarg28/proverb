# RFC 0034: Consuming arms of a by-value `case`

- **Status:** accepted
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
and the grammar line of chapter 13 that goes with them. It does not change
what the surface accepts: `values.open.join` still rejects a by-value
`match` that moves a non-plain scrutinee on some paths only (K2 of the
issue, left open). Nothing here is implemented or run; the examples are paper
examples until the build PR.

## Motivation

```
enum Maybe<T> { Nothing, Just(T) }

fn ignore<T>(m: Maybe<T>) {}
```

`Maybe<T>` is not plain, since `T` is a type parameter, so `m` is dropped
at the return (`elab.table`, "A place going out of scope"). The drop of an enum value is the drop of its payload, which
depends on its variant, so it is a `case`. Chapter 13 says "by value, the
scrutinee operand is moved only in arms that bind a payload field by
value". In the `Nothing` arm nothing is bound, so `m` stays whole there,
of a type that is not plain. `end m` rejects it, and dropping it again is
the same `case`. No Core program ends `m`, so `ignore` has no translation. The same
holds for every local, parameter, field or overwritten place of a
non-plain enum type: a `Vec<T>` slot, an `Option<T>` result ignored, a
nested `Maybe<Maybe<T>>`.

A by-value `match` that moves the scrutinee in one arm and not another
is a different question. `values.open.join` rejects it at the surface
(P0305: "there are no run-time drop flags"), before Core is involved, and
this RFC leaves that so (K2).

## Design

```
join k() = { return (()) } in
case move m of {
    Nothing() => { jump k() }                         // m moved: nothing left to drop
    Just(x) => { u := drop<T>(move x); end u; end x; jump k() }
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
only in arms written with a binder list". A moving arm also takes each
permission field of the payload into `L` as a permission variable, its
payload name (`h.i`, as the arm's fact names it): a permission in an enum
is never lost when the enum is moved. Today an arm that binds runtime
fields moves the scrutinee and puts only the snapshots of its permission
fields into `L`; this RFC fixes that gap for every moving arm.

An arm of a `case` on a `bool` is written without a list, as today. An
arm with a list on a `copy` operand moves nothing, as a `copy` never does.
A variant whose payload is all logical has no runtime payload, so its
moving arm is `V()`. Which arms move is written in
the program, as it is today for arms with a payload; the change is that a
variant with no runtime payload can now be written either way. A `case` on
a `bool` or on a `copy` operand is unaffected in meaning: moving a copied
operand moves nothing.

Elaboration drops a value of an enum type that is not plain with a `case`
on `move p` whose every arm has a binder list naming every runtime payload
field, plain ones included. Each arm drops its bound fields in order, ends
each, and jumps to a join point where the rest of the block continues.
`p` is moved on every path into the join, so the join lists nothing for
it. A permission the arm takes into `L` is dropped as a permission is: an
error if it is linear, as for any value holding one (the drop row's "An
error if `T` is linear"). For an enum that implements `Drop`, the `case`
follows the call of its `drop`, as "the drops of its fields" follow it for
a struct. A payload of an enum type is dropped by the same rule, so a
nested enum gives nested `case`s, one level per enum in the type; a
recursive enum's recursion goes through a box, whose drop is a call. The
match compiler is unchanged: a source `match` arm that binds nothing still
writes `V =>`.

A `!Discard` enum's obligation is consumed by a moving arm, as it is today
by an arm that binds a payload: a by-value `match` is its explicit
destructuring. Its drop is still an error (the drop row).

### Why a binder list

The owner chose this, K1 (a) of issue `core-case-consume.md`, over two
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
| `core.check.case` | `litmus/core-case-consume/generic-enum-ignored.accept.prvb`, `litmus/core-case-consume/nested-enum-ignored.accept.prvb`, `litmus/core-case-consume/generic-enum-matched.reject.prvb` |
| `elab.table` | `litmus/core-case-consume/generic-enum-ignored.accept.prvb`, `litmus/core-case-consume/nested-enum-ignored.accept.prvb`, `litmus/core-case-consume/generic-enum-field-dropped.accept.prvb`, `litmus/core-case-consume/dropped-in-loop.accept.prvb`, `litmus/core-case-consume/overwritten.accept.prvb`, `litmus/core-case-consume/linear-payload-not-dropped.reject.prvb` |

`generic-enum-matched.reject` is rejected by `values.open.join`, before
and after this RFC: it marks the boundary that a consuming arm in Core
does not make a one-path move legal at the surface (K2).

The existing `litmus/values-match/match-moves-per-arm.accept.prvb` keeps
its meaning: its `None` arm is `V =>` and leaves `s.head` in place.

`linear-payload-not-dropped` is rejected by the drop row as today: the
drop of `m` reaches a payload of a type parameter marked `?Discard`. No
other surface program is rejected by the revision of `core.check.case`,
since elaboration writes the binder lists, so its rejections are Core
level. Its Core rejections (an empty list for a variant with a
runtime payload, a list of the wrong length, a moved scrutinee used in an
arm with a binder list) are added to `litmus-chapter13/` by the build PR
from the Lean model; a design PR does not touch `lean/`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Plainness is chapter 13's definition. |
| Contracts, logic and proofs | None. The arm's fact `h: @(t === V(..))` is the same in both forms. |
| Ownership and permissions | A moving arm takes the payload's permissions into `L`, closing a gap where today's binding arm kept only their snapshots. An enum holding a linear permission has no drop, as before. |
| Erasure and runtime behavior | `core.dyn.erasure` and `core.dyn.steps` are unchanged: the `case` is a match on the tag, and an arm `V() =>` runs no code for the move. Lowering to the IR (the erasure crate) reads the optional list. |
| Modules, compilation and caching | The JSON form of a by-value arm's binders becomes optional (`null` for `V =>`). The form has no version number; the Lean export, the Rust form, the IR lowering and both Core printers (`V =>` and `V() =>`) change together in the build. |
| C interoperability | None. |
| Closures | None. |
| Diagnostics | None: elaboration writes the lists. A Core rejection is an internal error. |
| Trust model and Lean model | The Lean CoreSpec relation and executable checker change first, then the Rust checker; the Lean/Rust differential test covers it. |

## Alternatives

See "Why a binder list". Leaving the rule as it is would leave generic
enums without drops.

## Prior art

Rust's MIR drops an enum through drop glue that switches on the
discriminant and drops the fields of the active variant. This RFC writes
that glue as a `case` whose arms consume the value. Rust also allows a
`match` that moves its scrutinee on some paths only, by drop flags;
Proverb has none (`values.open.join`), which is why that stays rejected.

## Unresolved questions

K1 is decided (a) (issue `core-case-consume.md`). K2, a by-value `match` that
moves a non-plain scrutinee on some paths only, is recorded there and left
open: it is a surface question that needs its own proposal.

Implementation, once accepted: Lean `Syntax`/`Rules`/`Exec` (an arm's
binders become optional; `armState` moves the scrutinee and takes the
payload's permissions when they are present), the chapter 13 export,
fixtures and printer; the Rust chapter 13 form, checker and printer; the
IR lowering; then elaboration's enum drops.
