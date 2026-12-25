# RFC 0136: Tuples of places that carry proofs

- **Status:** proposed
- **Issue:** issues/facts-about-borrowed-captures.md
- **Supersedes:** none

## Summary

A tuple of borrowed places may carry proofs about those places: `(&xs, &i, h)`
may be passed where `&(xs: [u32], i: usize, @(i < xs.len()))` is taken. A
tuple built by value can do this already (RFC 0081). This adds one form of
argument to Core, checked by the rule that Core has for tuples by value, and
nothing trusted. Accepting it authorizes the change to the Lean model, Core,
the type checker and elaboration. No part of it is built, and none of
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
type Shared = (xs: [u32], @(n < xs.len()));      // `n` is the value of `i`
```

The type exists, and a function can take it. Passing a local of that type
works today. What does not is building it from places that lie apart:

```proverb-loose
fn at(p: &(xs: [u32; 4], i: usize, @(i < xs.len()))) -> u32 {
    let h: @(p.1 < p.0.len()) = p.2;
    p.0[p.1]
}

at((&xs, &i, h))        // P0202 today: `h` is passed by value
```

Without this, a fact in a closure's list can be only about values that the
closure owns.

## Design

```proverb-loose
fn pick(xs: &[u32; 4], i: usize) -> u32 {
    if i < xs.len() { at((&xs, &i, _)) } else { 0 }
}
```

- **What a proof is about.** The value each place has at the call. The places
  are borrowed until the call ends, so the proof stays true for as long as the
  callee can use it.
- **How it is written.** By value: `h`, `lemma(x)` or `_`. This is how a proof
  is written in a tuple by value and in a closure's list. `&h` is an error.
- **Only shared tuples.** Through `&mut` the callee may write a component, and
  the proof may be about it. A whole place of the tuple's type handles this
  already, because its proofs must hold again when the borrow ends. A tuple of
  places that lie apart has no such type to restore, so it takes no proofs.
- **Nested tuples.** A component may itself be a tuple of places with proofs:
  `(&n, (&xs, &i, h))`. An iterator adapter that stores a closure passes the
  closure's borrowed captures as one part of its own (RFC 0133, being
  written), so this has to work.
- **In Core.** The argument `&(p, ..)` gets a list of terms, `&(p, ..; t..)`.
  Core reads the places as before. It then checks the tuple of their values
  and the terms with the rule for tuples by value, from the inside out where
  tuples are nested. An empty list is the argument as it is now. The model has
  two forms of this argument, for flat and for nested tuples; only the second
  gets the list, because it can express every flat tuple that has a part.
- **At run time.** Nothing. A proof has no bytes.

## Rules

| Rule | Examples |
|---|---|
| `values.place.tuple.proofs` | `litmus-packages/place-tuples/proof.accept.json`, `litmus-packages/place-tuples/proof-through-trait.accept.json`, `litmus-packages/place-tuples/proof-in-a-pair.accept.json`, `litmus-packages/place-tuples/proof-unproved.reject.json`, `litmus-packages/place-tuples/proof-borrowed.reject.json`, `litmus-packages/place-tuples/proof-exclusive.reject.json` |
| `core.check.place-tuple.proofs` | `litmus-packages/place-tuples/proof.accept.json`, `litmus-packages/place-tuples/proof-in-a-pair.accept.json`, `litmus-packages/place-tuples/proof-of-other-place.reject.json` |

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
- **Borrowed fields in structs.** A struct that holds `&xs` could hold the
  proof beside it. That is a much larger change to the language.

## Prior art

Dafny, Verus and F* check a closure's body with the facts at the place where
it is written, by the logic they translate to, so no value carries the fact.
Proverb compiles a closure to ordinary code that Core checks again, so the
fact has to be an argument.

## Unresolved questions

- **Whether to accept it.** Recommended. The change to the Lean model comes
  first, then Core, then the type checker and elaboration, then facts in
  closures' lists. It is done when this RFC's examples and those of RFC 0123
  about facts have the outcomes given.
