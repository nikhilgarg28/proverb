# RFC 0055: `unreachable` in logical code

- **Status:** accepted
- **Issue:** issues/provisional-rules.md
- **Supersedes:** none

## Summary

`unreachable(p)` (`logic.unreachable`, the language item "unreachable")
may also be called in logical code: there it is the empty match on `p`
at whatever type is expected where the call stands. Its argument may be a
hole, so `unreachable(_)` marks an arm that the facts in scope rule out.
The rule was written while building basic std (agents 2, 3 and 5,
2026-12-10) and is listed in issues/provisional-rules.md: it stays
provisional until the owner confirms it.

## Motivation

A logic fn with a `needs` often has an arm that the `needs` rules out,
such as `List::Nil` in `get(l, i)` under `i < len(l)`. Without this rule,
that arm needs a made-up value of the result type, which does not exist
for a type parameter `T`. Run-time code already writes such an arm as
`unreachable(_)`. The same spelling in logic keeps one way to say it.

## Design

- **Typing.** In logical code, a call of the language item `unreachable`
  has the type expected where it stands; its argument has type `False`
  (`@(false)`).
- **Meaning.** It is the empty match on its argument: `False.elim` at the
  expected type (Core: `False.elim T p`, at level 0 when `T` is a
  proposition and 1 otherwise).
- **Holes.** `unreachable(_)` leaves a hole for `False`, filled from the
  facts in scope like any hole (`logic.hole`); when they do not prove
  `False`, the program is rejected with the hole's error.
- **Arms.** In an arm of a `match` on a logical variable, the facts the arm
  states about the variable are stated at the arm's constructor
  (`logic.match.refine`), so `prove!(len(l) === unfold!(len(l)))` in the
  `Nil` arm gives `len(Nil) === 0` against the `needs`.

## Interactions

- **Run-time code.** Unchanged: a run-time call is Core's `absurd`
  (`logic.unreachable`).
- **Holes and search.** The hole is an ordinary `False` goal; the search
  refutes it from the facts (including `linear`) and opens nothing.
- **Termination and models.** The call has no recursive structure and
  reads no model, so it adds nothing to `logic.fn.total`.

## Prior art

Lean's `absurd` / `False.elim` and the empty `nomatch`; Rust's
`unreachable!()` in the run-time sense.

## Alternatives

- **A made-up value per type.** Not available for type parameters, and it
  hides that the arm cannot happen.
- **A separate logical spelling** (for example `absurd!(p)`). A second word
  for the same thing in two kinds of code.

## Unresolved questions

- None. The owner accepted the RFC, and with it the rule, on 2026-12-13.

## Rules

| Rule | Examples |
|---|---|
| `logic.unreachable.logic` | `litmus/logic-unreachable/empty-arm.accept.prvb`, `litmus/logic-unreachable/reachable-arm.reject.prvb`, `litmus/logic-match-refine/arm-states-variable.accept.prvb` |
