# RFC 0081: Dependent tuples

- **Status:** accepted
- **Issue:** issues/dependent-pairs.md
- **Supersedes:** none

## Summary

A tuple type's later components may mention its earlier ones, anywhere a
type is written: `(r: u32, @(a <= r))` is a `u32` that carries a proof
about itself. Structs already allow this (`types.struct.dependent`), and so
do a function's results (`fn.result.logical`); a tuple is an anonymous
struct (`types.tuple`), so this RFC lets the anonymous form be written as a
type everywhere, with the struct rules unchanged. Accepting it authorizes
the surface syntax, type checking and elaboration; Core needs only the
dependent records the owner chose for M1-305. Nothing has been built or run.

## Motivation

A value computed on several paths cannot carry what each path proved past
the join (litmus 6a1c9e):

```
fn maximum(a: u32, b: u32) -> u32 {
    let m = if a < b { b } else { a };
    prove(a <= m);          // no fact reaches here
    m
}
```

The same gap appears for search results (`Option` of an index known to
hit), collection elements (indices known in bounds) and iterator items.

## Design

```
fn maximum(a: u32, b: u32) -> (r: u32) gives(@(a <= r), @(b <= r)) {
    let (m, left, right): (r: u32, @(a <= r), @(b <= r)) =
        if a < b { (b, _, _) } else { (a, _, _) };
    m
}

fn find(xs: &[u32], key: u32) -> Option<(i: usize, @(i < xs.len()), @(xs[i] === key))> { .. }
```

- **Spelling (P1).** A component may be named, `r: T`; the name scopes over
  the later components of the same type only. Two tuple types that differ
  only in names are the same type. A value is read by position (`p.0`) or by
  a pattern; names are not field names.
- **Construction.** A tuple expression checked against a dependent tuple
  type checks each component with the earlier components' values in place
  of their names. `_` in a proof component is a checked obligation, as in a
  struct literal (`types.struct.literal`).
- **Copy and move (P2).** As `values.open.dependent`: proof components are
  `Copy` and `Discard`; the tuple is `Copy` when its runtime components
  are; assigning a component that a later one mentions, or borrowing it
  `&mut`, opens the tuple and the later components are checked again when
  it closes.
- **Equality and model (P3).** The model, and so `==` derived from it, leave
  proof components out.
- **Outside names (P4).** A component's type may mention earlier components,
  logical names, parameters and immutable locals. Mentioning a `mut` local or
  a `&mut` parameter is rejected; bind a snapshot first.
- **Joins (P5).** Nothing is inferred at a join: each branch is checked
  against the expected tuple type.
- **`gives` (P6).** `-> (r: T) gives(@P(r))` means returning `(r: T, @(P(r)))`
  whose proof the call unpacks into scope. No behaviour changes.

## Rules

| Rule | Examples |
|---|---|
| `types.tuple.dependent` | `litmus-packages/types-tuple-dependent/max-join.accept.json`, `litmus-packages/types-tuple-dependent/wrong-branch.reject.json`, `litmus-packages/types-tuple-dependent/mut-local.reject.json`, `litmus-packages/types-tuple-dependent/in-option.accept.json` |
| `syntax.type.tuple.dependent` | `litmus-packages/types-tuple-dependent/max-join.accept.json`, `litmus-packages/types-tuple-dependent/in-option.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Tuple types may name components; types equal up to names |
| Contracts, logic and proofs | `gives` explained as a dependent result; proofs travel in values |
| Ownership and permissions | Struct open/close rules apply to tuples; a component may be a RFC 0080 permission |
| Erasure and runtime behavior | Proof components erase (`erase.phantom`); no runtime cost |
| Modules, compilation and caching | None |
| C interoperability | A tuple with proof components has the layout of its runtime components |
| Diagnostics | Uses existing codes (P0312, P0313) |
| Trust model and Lean model | Lean tuples gain the M1-305 dependent record form |

## Alternatives

- A `std` subtype struct `Sub<T, P>`: needs a logic closure as a type
  argument and gives up the name-based spelling.
- Facts across joins inferred by search: rejected by the owner in favour of
  this (2026-12-16 15:42Z).

## Prior art

Lean's `Subtype` and `PSigma`, Dafny's subset types, F*'s refinement types.
Unlike those, the proof is an ordinary component the program writes.

## Unresolved questions

None. P1-P6 in [dependent-pairs](../../issues/dependent-pairs.md) were decided
as recommended on 2026-12-16 15:45Z, and the owner accepted the RFC on
2026-12-18 07:55Z, to build as slice 6 of the RFC 0080 build (Lean model,
then Core, the parser, the typer and elaboration, in parallel).
