# RFC 0141: Equal structs have equal fields

- **Status:** accepted
- **Issue:** issues/equal-struct-fields.md
- **Supersedes:** none

## Summary

From a fact `x === y` between two structs, `_` also knows `x.f === y.f`, for each
field `f` that the goal or a fact reads. This adds a step to the list that
[RFC 0104](0104-proof-holes.md) gives and changes `logic.hole.fact`. It adds no rule
and no trust. The owner chose it on 2026-12-25
([record](../decisions/equal-structs-have-equal-fields.md)). The step is built, with
RFC 0115's `Own`, and the examples below have run on that build. The compiler on
`main` rejects the accepted one.

## Motivation

An accessor says which object it lends, and a contract speaks of a field of that
object. RFC 0115's `Own<T>` holds an object that C made, and `get_mut` lends it:

```proverb-loose
fn push_two(v: &mut Own<list>) gives(@(final!(v).value().len === v.value().len + 2)) {
    list_push(&mut v.get_mut(), 40);
    list_push(&mut v.get_mut(), 2);
}
```

The contract of `get_mut` gives an equation between two lists: what it lends is
`v.value()`. The contract of `list_push` speaks of `len`, a field. Without the step,
`_` has both facts and proves no goal that needs the two together, so each such
contract needs a proof by hand that says nothing about the program.

## Design

```proverb
struct Point { x: u32, y: u32, tag: Nat }

fn goal(p: &Point, q: &Point) needs(@(p === q)) gives(@(q.x === p.x)) {}
fn fact(p: &Point, q: &Point) needs(@(p === q), @(p.tag === 4)) gives(@(q.tag + 1 === 5)) {}
fn linked(p: &Point, q: &Point, r: &Point) needs(@(p === q), @(q === r)) gives(@(p.x === r.x)) {}
```

- The equation is one in scope between two values of one struct. An enum's values
  are read by their constructors, as before.
- A field is used only where the goal or a fact in scope reads it, of `x`, of `y` or
  of a value that such equations link to them. In `linked`, the goal reads `x` of `p`
  and of `r`, and so `q.x` is of interest too.
- A field whose type depends on another field gives no equation, since the two sides
  could have different types.
- Nothing goes the other way: equal fields do not make `_` know that two structs are
  equal. `record-by-its-fields.reject.json` of RFC 0104 stays rejected.

The step meets both conditions of `logic.hole.principle`. There is nothing to tell
it, because the goal or a fact names the field. It proves nothing twice, because each
equation is one fact and leaves nothing to prove.

The number of new facts is at most the number of equations between structs times the
number of fields that are read. The step is among the last that a hole tries, so a
proof found without it costs the same as before.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus-packages/equal-structs/fields-that-are-read.accept.json`, `litmus-packages/equal-structs/another-field.reject.json`, `litmus-packages/equal-structs/one-equal-field.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | More contracts are proved by `_`. No proof that was found is lost |
| Ownership and permissions | None: the facts are about models |
| Erasure and runtime behavior | None: proofs are erased |
| Modules, compilation and caching | A hole that finds no proof looks at a few more facts. Checking std takes the same time with and without the step, about 72 s of CPU on four cores |
| C interoperability | Contracts about objects behind an `Own` need no written proof |
| Diagnostics | None |
| Trust model and Lean model | None: the kernel checks the proof, which goes along the equation |

## Alternatives

- **Leave it out.** `_` stays smaller by a step, and each contract about an object
  behind an `Own`, or behind any accessor whose contract gives an equation of structs,
  needs a written proof.
- **Give the equation of every field.** The rule is shorter, but a struct with many
  fields then adds many facts that nothing uses.
- **State the fields in the contract of each accessor.** An accessor of a generic
  type, as `Own<T>` is, cannot name the fields of `T`.

## Prior art

Congruence closure in SMT solvers treats a field as a function, so equal structs have
equal fields for each term that occurs. This step is that, for fields only. Lean
finds such a proof when `simp` rewrites with the equation, or with `congrArg`
written by hand.

## Unresolved questions

None. The step is built in the pull request that builds `Own` (#755), whose tests
include four contracts that it proves and four that it must not.
