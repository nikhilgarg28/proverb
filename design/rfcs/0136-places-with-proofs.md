# RFC 0136: Tuples of places that carry proofs

- **Status:** accepted
- **Issue:** issues/facts-about-borrowed-captures.md
- **Supersedes:** none

## Summary

A tuple of borrowed places may carry proofs about those places: `(&xs, &i, h)`
may be passed where `&(xs: [u32], i: usize, @(i < xs.len()))` is taken. A
tuple built by value can do this already (RFC 0081). This adds one form of
argument to Core, checked by the rule that Core has for tuples by value, and
nothing trusted. The owner accepted it on 2026-12-25
([record](../decisions/tuples-of-places-carry-proofs.md)), which authorizes the
change to the Lean model, Core, the type checker and elaboration. No part of it is built, and none of
the examples has run with the outcome given here.

## Motivation

RFC 0123 lets a closure list a fact:

```proverb-loose
if i < xs.len() {
    total([i, &xs, @(i < xs.len())] |x| xs[i].wrapping_add(x))
}
```

A closure is compiled to a struct that holds what it owns, and a method that
takes what it borrows. All borrowed captures arrive as one argument, a tuple
of places. That way a function that takes a closure needs no code for them: it
passes the tuple on.

```proverb-loose
struct Closure { i: usize }
impl InvokeV<u32, u32> for Closure {
    type Shared = ([u32],);
    fn invoke(&mut self, shared: &([u32],), .., x: u32) -> u32 { .. }
}
```

The fact is about `xs`, and `xs` arrives in the tuple. So the proof has to
arrive in the tuple too, with a type that names the component beside it:

```proverb-loose
type Shared = (xs: [u32], i: usize, @(i < xs.len()));
```

The fact is about `i` too, which the closure owns. Its value stays in a local
beside the closure and travels as a place, so that the proof can name it.

A function can take a tuple of this type today, and `(&xs, &i)` can be passed
for a tuple without proofs. What does not work is the two together:

```proverb-loose
fn at(p: &(xs: [u32], i: usize, @(i < xs.len()))) -> u32 {
    let h: @(p.1 < p.0.len()) = p.2;
    p.0[p.1]
}

at((&xs, &i, h))        // P0202 today: `h` is passed by value
```

No local can hold a slice, so there is no other way to make such an argument.
Without this, a fact in a closure's list can be only about values that the
closure owns.

## Design

```proverb-loose
fn pick(xs: &[u32], i: usize) -> u32 {
    if i < xs.len() { at((&xs, &i, _)) } else { 0 }
}
```

- **What a proof is about.** The value each place has when the call is made. If
  a later argument changes `i`, a proof `h` made before is about the old value
  and is refused. The places stay borrowed for as long as the callee can use
  the proof, so it stays true.
- **How it is written.** By value: `h`, `lemma(x)` or `_`. This is how a proof
  is written in a tuple by value and in a closure's list. `&h` is an error.
- **Only shared tuples.** Through `&mut` the callee may write a component, and
  the proof may be about it. A whole place of the tuple's type handles this
  already, because its proofs must hold again when the borrow ends. A tuple of
  places that lie apart has no such type to restore, so it takes no proofs.
- **Nested tuples.** A component may itself be a tuple of places with proofs:
  `(&n, (&xs, &i, h))`. An iterator adapter that stores a closure passes the
  closure's borrowed captures as one part of its own (RFC 0133, being
  written), so this has to work. An inner proof may be about an outer
  component, as in `(&xs, (&i, h))`.
- **In Core.** The argument `&(p, ..)` gets a list of terms, `&(p, ..; t..)`,
  one list for each tuple in it. Core reads the places as before. It then
  checks the tuple against the parameter's type with the rule for tuples by
  value, from left to right and from the outside in, so that each proof is
  checked with the values of the places before it. The model has two forms of
  this argument, for flat and for nested tuples. Only the second gets the
  lists, because it can express every tuple that has a place.
- **Ghost components.** `(n: Nat, i: usize, @(i < n))` has a logical component
  that is not a proof. No closure needs one here, so such a type still takes
  one whole place.
- **At run time.** Nothing. A proof has no bytes.

## Rules

| Rule | Examples |
|---|---|
| `values.place.tuple.proofs` | `litmus-packages/place-tuples/proof.accept.json`, `litmus-packages/place-tuples/proof-through-trait.accept.json`, `litmus-packages/place-tuples/proof-in-a-pair.accept.json`, `litmus-packages/place-tuples/proof-unproved.reject.json`, `litmus-packages/place-tuples/proof-borrowed.reject.json`, `litmus-packages/place-tuples/proof-exclusive.reject.json`, `litmus-packages/place-tuples/proof-after-change.reject.json` |
| `core.check.place-tuple.proofs` | `litmus-packages/place-tuples/proof.accept.json`, `litmus-packages/place-tuples/proof-in-a-pair.accept.json`, `litmus-packages/place-tuples/proof-about-outer.accept.json`, `litmus-packages/place-tuples/proof-of-other-place.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | No new types. An associated type such as `type Shared = (xs: [u32], @(..))` has to be accepted (P0300 today); RFC 0081 allows it already. |
| Contracts, logic and proofs | Inside the callee nothing changes: it takes a tuple with proof components as today. |
| Ownership and permissions | The places are borrowed as now. A permission among them is a place, not a proof. |
| Erasure and runtime behavior | None: the proofs are left out, as in a tuple by value. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | A proof that is missing or false is reported at its component. |
| Trust model and Lean model | One argument form gets a list of terms. Its check is the existing one for tuples by value. Nothing is assumed. |

## Alternatives

- **Facts only about owned values.** No change to Core: such a fact is a field
  of the closure's struct. But most facts that a closure wants are about a
  slice that it borrows, such as `i < xs.len()`.
- **A condition on `invoke`.** The closure's trait gets a proposition about its
  borrowed captures, and each call has to prove it. Core stays as it is. Then
  every function that takes a closure by a written bound, `F: InvokeV<..>`,
  has to ask its own caller for that proof and pass it on, including those
  already written.
- **One form in Core.** The nested form could take over from the flat one, which
  would then go. It is worth doing, and it changes recorded programs, so it is
  left to a change of its own.
- **Borrowed fields in structs.** A struct that holds `&xs` could hold the
  proof beside it. That is a much larger change to the language.

## Prior art

Dafny, Verus and F* check a closure's body with the facts at the place where
it is written, by the logic they translate to, so no value carries the fact.
Proverb compiles a closure to ordinary code that Core checks again, so the
fact has to be an argument.

## Unresolved questions

None. The change to the Lean model comes first, then Core, then the type
checker and elaboration, then facts in closures' lists. It is done when this
RFC's examples and those of RFC 0123 about facts have the outcomes given.
