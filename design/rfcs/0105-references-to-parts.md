# RFC 0105: References to parts

- **Status:** draft
- **Issue:** issues/shared-ref-projection-api.md
- **Supersedes:** none

## Summary

Three functions of `std::lifetime`, `project_ref`, `project_mut` and
`split_mut`, turn a storable reference into a reference to a part of its
referent. The caller chooses the part with a selector, a value whose type
implements `Part`, `PartMut` or `Split`. They are trusted, and they have
checked bodies: the one thing assumed is that a part is valid for as long
as the whole is.

The owner decided this design on 2026-12-23, with two limits
([decision](../decisions/three-trusted-projections.md)): the exception is
for these three functions and no others, and a shared part may be a static.

## Motivation

A slice iterator stores a `RefMut<k, [T]>` and hands out one element at a
time, each a `RefMut<k, T>` that outlives the call:

```
let (head, tail) = split_first_ref_mut(rest)?;
```

`life.rules` has always listed *Project* and *Split*, but as rules with
no declaration to call. The slice library instead built `Ref` and `RefMut`
values by hand, and the elaborator accepted them when the function's body
had one of the shapes it knew. That check was part of the trust and was in
neither the specification nor the trust model. It covered slices alone: a
program could not turn a `Ref<k, Packet>` into a `Ref` to a field.

## Design

A selector's accessor yields the place:

```
#[derive(Copy)]
struct Second {}

impl PartMut<Pair> for Second {
    fn get_mut(self, whole: &mut Pair) -> &mut u32 needs(..) { &mut whole.b }
}

using p.lend_mut() as r {
    match project_mut(r, Second {}) { Ok(mut b) => .., Err(_) => .. }
}
```

The core requires that an accessor's result comes from what it was given by
`&` or `&mut`, or from a static where the result is shared, and that two
results of which one is exclusive are apart (`core.check.accessor-def`). So
a selector, which any package may write, cannot yield a dangling or
overlapping place. This design relies on that rule. The review of this RFC
found that the checker and the Lean model apply it too weakly: with
`let x = &mut p.a`, they accept `(x, p.a)` as two places. The defect is on
main and needs no lifetimes. `split_mut` is sound only once it is fixed.

What the core cannot see is
the lifetime: inside `project_ref` the whole is held for the length of a
call, and the result claims `k`. That step is the trusted one.

The bodies are checked like any other, so the contracts are proved. The
trusted mark lets the three build a `Ref` or a `RefMut` from its fields,
which no other function that runs may do, in `std::lifetime` or outside it.
Without that limit any trusted function there could give a dead local a live
lifetime. The type checker applies the limit and the core does not repeat it,
so that check joins the trusted components (`trusted.reference-check`).
Outside `std::lifetime` the fields are private, so it matters only for the
code of that module.

An exclusive selector consumes the whole and is given it back when the
part does not exist. Giving up the whole does not settle its final value,
because the part can still be written. The parts are not joined again: the
owner has its place when the lifetime ends, and lends for a shorter one to
have it sooner.

The slice operations of `lifetime-projections.md` keep their signatures
and are ordinary functions over four selectors.

## Rules

| Rule | Examples |
|---|---|
| `life.rules` | `litmus/life-project/shared-field.accept.prvb`, `litmus/life-project/reference-by-hand.reject.prvb` |
| `life.project` | `litmus/life-project/shared-field.accept.prvb`, `litmus/life-project/shared-static.accept.prvb`, `litmus/life-project/shared-known.accept.prvb`, `litmus/life-project/part-not-shown.reject.prvb`, `litmus/life-project/shared-local.reject.prvb`, `litmus/life-project/shared-other-lifetime.reject.prvb` |
| `life.project.exclusive` | `litmus/life-project/exclusive-field.accept.prvb`, `litmus/life-project/exclusive-absent.accept.prvb`, `litmus/life-project/exclusive-static.reject.prvb`, `litmus/life-project/part-outlives-lifetime.reject.prvb` |
| `life.split` | `litmus/life-project/split-fields.accept.prvb`, `litmus/life-project/split-same-field.reject.prvb` |
| `mod.std.trusted` | `litmus/life-project/shared-field.accept.prvb`, `litmus/life-project/reference-by-hand.reject.prvb` |
| `mod.std.trusted.checked` | `litmus/life-project/exclusive-field.accept.prvb`, `litmus/life-project/reference-by-hand.reject.prvb` |
| `core.check.accessor-def` | `litmus/life-project/shared-static.accept.prvb`, `litmus/life-project/shared-local.reject.prvb`, `litmus/life-project/split-same-field.reject.prvb` |

A fourth trusted function inside `std::lifetime` cannot be written in an
example, which is a program outside std: `reference-by-hand` is refused
because the fields are private. The type checker's own tests hold the case
inside the module.

## Reworded rules

| Rule |
|---|
| `fn.accessor.origin` |

`static.read` already lets a static be the root of an accessor's result. The
list in `fn.accessor.origin` now names it.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Three new traits and three functions in `std::lifetime`. No new types and no change to inference. |
| Contracts, logic and proofs | A shared part comes with the proof of the selector's `shows`. An exclusive part promises nothing about its value: a `RefMut` has no captured model. |
| Ownership and permissions | Exclusive forms consume the whole. All borrow `&Alive<k>`. No new permission. |
| Erasure and runtime behavior | A selector is an ordinary value. A projection is a direct call to small functions, which a backend can inline. |
| Modules, compilation and caching | The functions are ordinary dependencies. The elaborator no longer reads std's bodies to recognise a projection. |
| C interoperability | None. |
| Diagnostics | Building a reference by hand outside std is P0204, inside it P0115. A selector that yields a local is P0315, overlapping parts P0307, writing to a static P0228. |
| Trust model and Lean model | *Project* and *Split* stay two of the eleven lifetime rules, and their contracts are proved rather than assumed. One new trusted component, `trusted.reference-check`. The Lean model does not change for this RFC; the accessor defect above is fixed there first. |

## Alternatives

**A rule of the core.** It would add no trusted function, and it would
mostly repeat the accessor check for a reference that is stored. The core
has no rule about lifetimes today, and this would be the first.

**One trusted declaration for each slice operation.** Four functions with
assumed contracts, for slices alone.

**Keep recognising std's source.** It hides trust in the elaborator, and
breaks when a body is rewritten.

**A closure in place of a selector.** `r.project(|p| &p.b)` is shorter. A
closure cannot return a place today.

## Prior art

Rust's [`Ref::map`](https://doc.rust-lang.org/std/cell/struct.Ref.html#method.map)
and `RefMut::map_split` have the same shape. There the whole contract of
the closure is its type. Rust's slice iterators use `unsafe` for the same
step that is trusted here.

## Unresolved questions

- The rules are marked proposed until the owner accepts them. The owner asked
  for the implementation along with the text, so a build pull request exists.
- A `Split` for a struct with no type parameters is refused today as not yet
  supported (P0300). It is a gap in the elaborator and not in the rule
  ([issue](../../issues/shared-ref-projection-api.md)).
- `life.lend.several` splits a shared reference to a tuple with
  `r.split()`. Nothing provides that method yet. A `Ref` is `Copy`, so two
  calls of `project_ref` with selectors for the components would do it.
- A derive that writes field selectors. A program writes about twenty
  lines for one today. This blocks nothing.
- What a caller may conclude about the whole from a write through an
  exclusive part. It has no fact about it now, as for any `RefMut`.
