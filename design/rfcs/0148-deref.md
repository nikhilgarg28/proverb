# RFC 0148: `Deref`, and `&x` for what `x` leads to

- **Status:** draft
- **Issue:** issues/deref.md
- **Supersedes:** none

## Summary

A type that leads to another value, such as `Box`, `Ref`, `Vec` or `Static`, says
so by implementing `std::ops::Deref`. `*x` and a dot follow it, as chapter 6 has
said from the start. New is that an argument follows it too: where a function
takes `&Point`, `&b` lends the `Point` in the box `b`.

The owner asked for this on 2026-12-25, when a text constant needed
`greet(&*NAME)` ([record](../decisions/marked-arguments-follow-deref.md)). It takes the place of a special rule for
`Static` that [RFC 0138](0138-constants.md) had proposed.

`Deref` is not built. `std` does not declare the trait, and `*x` and `b.x` on a box
are errors today. The trait has been written as an ordinary one, under another name, and
implemented for `Box`, `Ref` and a program's own type. Today's compiler takes
that. Of this RFC's examples only the one that uses `Ref::deref` alone runs as it is written.
[Unresolved questions](#unresolved-questions) says what ran.

## Motivation

```proverb-loose
fn width(p: &Point) -> u32 { p.x }

width(&b.get())        // b: Box<Point>
width(&r.deref())      // r: Ref<k, Point>
greet(&NAME.get())     // NAME: Static<str>, once it is built
```

Each type has its own word for the same step, and the step is in the way at every
call. Chapter 6 gives one word for all, `*`, and no `std` type has it yet. Even
with it, a call is `width(&*b)`. The `*` tells the reader nothing that the types do
not say, and the dot leaves it out already: `b.x` is `(*b).x`.

## Design

### The trait

It has the form of `Index`: the type of the value, the permission that reading it
takes, and a logic fn that says what is known of the value.

```proverb-loose
trait Deref {
    type Target: ?Discard;
    type Needs: ?Discard + Fungible;
    logic fn shows(p: Snap<Self>, v: Snap<Self::Target>) -> Prop;
    fn deref(&self) -> (r: &Self::Target)
        needs(&Self::Needs)
        gives(@(Self::shows(snap!(self), snap!(r))));
}
```

`shows` relates the two and does not compute the one from the other. For a `Box` it is
an equation, `v === Box::value(p)`. A `RefMut` has nothing to say, since the model it
keeps is from the time it was made. A function `target(p)` could not be written
for it.

It is about snapshots, because `Box::get` and `Vec::at` are. A `Ref` knows only the
model of its value and says that.

Any type may implement the trait. The compiler knows the trait and none of the types.

### The star and the dot

`*x` calls `deref`, or `deref_mut` where the place is written. Nothing in chapter 6
changes, but its rules are now precise: what `*x` holds, that nothing is moved out of
it, and that a value which is no place has to be named first.

`Box::get`, `Ref::deref` and `Static::get` stay. The last two hold only the lifetime
or nothing, so a function that takes the handle by value can return what they lend.
The trait takes `&self`, so `*r` cannot do that.

### The argument

If a parameter is `&T` and the argument is `&x`, the compiler looks at the type of `x`,
then at its `Target`, and so on, and takes the first type that can be `T`:

| Parameter | `&x` with `x: Box<Point>` lends |
|---|---|
| `&Box<Point>` | the box |
| `&Point` | the point in it |
| `&T`, with `T` still open | the box |
| `&Line` | nothing: an error that names `Box<Point>` and `Point` |

The third row is why a call of a generic function never depends on the bounds
of `T`. `kind(&b)` lends the box even if only `Point` implements `Kind`. The error
is then about the bound, and `kind(&*b)` is the way to say it.

`&mut x` does the same with `DerefMut`. So `reset(&mut b)` works for a box, and
`reset(&mut r)` for a `Ref` is an error.

The rule acts only where there is a type error today, so no program changes its
meaning, and an argument whose type fits is checked as before, with no search.

It is a rule about arguments that are written with `&`. A comparison, a `let`, a result and a
`Ref` that a method takes by value stay as they are. `s == *NAME` keeps its star,
because an operand has no mark that could do the work.

What it costs the reader: `&b` lends the box or its value, and the parameter's type
says which. The same is true of `b.len()`. A `Ref` that is followed needs its
`Alive<k>`, and the call does not show it, as no call shows what it finds by type.

## Rules

| Rule | Examples |
|---|---|
| `ops.deref.trait` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/own-type-other-contract.reject.json`, `litmus-packages/deref/generic.accept.json`, `litmus-packages/deref/argument-fact.accept.json` |
| `ops.deref.std` | `litmus-packages/deref/star-place.accept.json`, `litmus-packages/deref/star-shared-written.reject.json`, `litmus-packages/deref/argument-box.accept.json`, `litmus-packages/deref/argument-ref.accept.json`, `litmus-packages/deref/argument-slice.accept.json` |
| `ops.deref` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/star-place.accept.json`, `litmus-packages/deref/star-move.reject.json`, `litmus-packages/deref/star-value.reject.json`, `litmus-packages/deref/star-shared-written.reject.json`, `litmus-packages/deref/star-result.reject.json`, `litmus-packages/deref/own-deref-result.accept.json` |
| `ops.deref.logic` | `litmus-packages/deref/contract-star.reject.json`, `litmus-packages/deref/contract-value.accept.json` |
| `ops.deref.dot` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/dot.accept.json`, `litmus-packages/deref/dot-missing.reject.json` |
| `ops.deref.chain` | `litmus-packages/deref/argument-steps.accept.json`, `litmus-packages/deref/argument-first.accept.json`, `litmus-packages/deref/chain-endless.reject.json` |
| `ops.deref.argument` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/generic.accept.json`, `litmus-packages/deref/argument-box.accept.json`, `litmus-packages/deref/argument-ref.accept.json`, `litmus-packages/deref/argument-ref-dead.reject.json`, `litmus-packages/deref/argument-ref-exclusive.reject.json`, `litmus-packages/deref/argument-slice.accept.json`, `litmus-packages/deref/argument-steps.accept.json`, `litmus-packages/deref/argument-fact.accept.json`, `litmus-packages/deref/argument-first.accept.json`, `litmus-packages/deref/argument-type-parameter.reject.json`, `litmus-packages/deref/argument-every-call.accept.json`, `litmus-packages/deref/argument-unmarked.reject.json`, `litmus-packages/deref/argument-by-value.reject.json`, `litmus-packages/deref/argument-other-type.reject.json`, `litmus-packages/deref/argument-array.reject.json`, `litmus-packages/deref/argument-overlap.reject.json`, `litmus-packages/deref/operand.reject.json` |
| `values.modes.call-site` | `litmus-packages/deref/argument-box.accept.json`, `litmus-packages/deref/argument-unmarked.reject.json` |
| `life.rules` | `litmus-packages/deref/star-shared-written.reject.json`, `litmus-packages/deref/argument-ref.accept.json` |

`life.rules` changes in one row, *Open*, and no program can see that a function of
`std` is trusted. Its examples are those of `RefMut`.

## Accepted rules that change

| Rule | Change |
|---|---|
| `ops.deref` | It says which member is called and what the place holds |
| `ops.deref.dot` | "An argument or an operand is written `*r`" holds for an operand, and for an argument that is not marked. The chain has a limit |
| `values.modes.call-site` | A marked argument may lend what the place leads to |
| `life.rules` | *Open* also yields a read-only place, from a `RefMut` held by `&` |

`litmus/ops-deref/deref-argument.reject.prvb`, `add_one(r)` for a parameter `u32`, stays
rejected: the argument has no mark.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two traits, and one rule at an argument. Type inference meets it only where the argument's type cannot be the parameter's |
| Contracts, logic and proofs | The caller knows `shows` for each step, as after a call of `deref`. None of the three forms is written in logic |
| Ownership and permissions | `x` is held while the place is in use. `put(&mut b, b.y)` is rejected, as with `&mut *b`, though `put(&mut p, p.y)` is not. `Needs` is found as for any call |
| Erasure and runtime behavior | One call of a small function for each step, inlined as `get` is |
| Modules, compilation and caching | An implementation of `Deref` is part of a type's interface. Nothing is looked up for an argument whose type fits |
| C interoperability | None. `Ptr<T>` implements neither trait |
| Diagnostics | P0200 says what the argument leads to. P0220 names a `*` on a value that is no place. P0202 on `greet(NAME)` suggests `greet(&NAME)`. For an array it suggests `&a[..]` |
| Trust model and Lean model | One more trusted function in *Open*: a `RefMut` held by `&` lends a read-only place. It is held while the place is in use, and so is `Alive<k>`, so nobody writes through it or ends the lifetime meanwhile. The core does not change: every form becomes a call of an accessor. The Lean model of the type checker gains the chain first |

## Alternatives

- **Only `&*x`.** It is explicit, and it is what the dot was made to avoid.
- **A rule for `Static` alone**, `greet(NAME)`. `Static` would be the one type that is
  followed without a mark.
- **Follow an unmarked argument.** `width(b)` moves the box today, and the reader
  would no longer see that a call lends.
- **Follow in every place that expects a type**, as Rust does for a `let`, a field and a
  result. There `&` is a type, so all of them have a mark. Here only an argument does.
- **Arrays as well**, so that `&a` is a slice. An array does not lead to a slice, it is one with
  a known length. `&a[..]` says it, and RFC 0103 records that the owner chose explicit forms between
  arrays and slices. It could be added later in the same way.
- **`v[i]` on a type that leads to a slice.** `Vec` should implement `Index`
  itself, whose proof is about its own length.
- **A limit of 128 steps**, as for other chains. Real programs take two or three. A longer
  chain is a mistake, and 16 types are quick to print.

## Prior art

Rust has the same trait and calls the rule at an argument
[deref coercion](https://doc.rust-lang.org/reference/type-coercions.html). It takes the
first type that fits, and a generic parameter takes the type itself, as here. Rust's
`Deref` has no contract, so a caller knows nothing of the value. C++ follows
`operator->` for a member and not for an argument.

## Unresolved questions

None for the owner. The limit of 16 and the exact place of the messages are the
build's to change.

What ran, on the compiler of PR 739: the trait under another name with
implementations for `Box`, `Ref` and an own type, and a generic function over it. And
nine of the accepted examples with each step written as `get`, `get_mut`,
`deref` or `deref_mut`. A tenth stops at something else that the compiler does not
support yet. The rest need the trait, `Vec` as a slice or `Static`.

The build goes in these steps:

1. The two traits in `std::ops`, with implementations for `Box`, `Ref` and `RefMut`.
   `gen.trait.contract.restate` first has to take a contract that is written out over snapshots
   and one about `final!`, which it refuses today.
2. `*x` and the dot, in the Lean model of the type checker first.
3. The argument.
4. `Static` with RFC 0052, and `Vec` once it can lend its elements as one slice,
   which no function of `std` does yet.
