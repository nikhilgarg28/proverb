# RFC 0148: `Deref` and `x.*`

- **Status:** superseded
- **Superseded by:** RFC 0229
- **Issue:** issues/deref.md
- **Supersedes:** none

## Summary

A type that leads to another value, such as `Box`, `Ref`, `Vec` or `Static`, says
so by implementing `std::ops::Deref`. `x.*` is the value it leads to. It is written
after `x`, and takes the place of the prefix `*x` that chapter 6 has and
nobody has built.

The owner asked for exactly what Zig does ([record](../decisions/deref-as-in-zig.md)):

- `x.*` is the step, and there is no other way to write it.
- `&x` lends `x` itself. Nothing is followed because of the type of a parameter.
- A dot and an index follow one such type by themselves, and never two. `b.x` is `b.*.x`, and
  `b[1]` is `b.*[1]`.

So where a function takes `&Point` and `b` is a box, the call is
`width(&b.*)`, and a text constant is passed as `greet(&NAME.*)`. This takes the place of a special rule
for `Static` that [RFC 0138](0138-constants.md) had proposed.

`std` does not declare the trait today, and `*x`, `x.*` and `b.x` on a box are errors. The trait has been
written as an ordinary one, under another name, and implemented for `Box`, `Ref` and a program's own
type. Today's compiler takes that. [Unresolved questions](#unresolved-questions) says what ran.

## Motivation

```proverb-loose
fn width(p: &Point) -> u32 { p.x }

width(&b.get())        // b: Box<Point, Malloc>
width(&r.deref())      // r: Ref<k, Point>
greet(&NAME.get())     // NAME: Static<str>, once it is built
b.get_mut() = p;
```

Each type has its own word for the same step. Chapter 6 gives one word for all, a prefix `*`,
and no type of `std` has it yet.

A prefix reads badly in the middle of a path. The point behind the box in `node.next` is
`*node.next`, and one of its parts is `(*node.next).at`, read from the inside out. Lent, it is
`&*node.next`. As a postfix the step stands where it is made: `node.next.*`,
`node.next.*.at` and `&node.next.*`.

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

`deref_mut` belongs to a trait of its own, `DerefMut`, and its contract applies `shows`, which the
implementation of `Deref` defines. An implementation of `DerefMut` may write that out as well. Without this, a
program that writes `b.* = 7` would know `shows(b, 7)` and not what it means.

Any type may implement the trait. The compiler knows the trait and none of the types.

### The step

`x.*` calls `deref`, or `deref_mut` where the place is written. The rules of chapter 6 are now precise:
what `x.*` holds, that nothing is moved out of it, and that an index and the right side of an assignment are
evaluated before the step is made. So `v.*[v.len() - 1] = 0` is accepted. Without that order `v` would be
held exclusively already when its length is read.

`.*` binds as a dot does. `&b.*` lends what `b` leads to, `n.* + 1` adds to it, and `v.*[0]` is one of
its elements. It is a syntax error today, so no program changes its meaning. The prefix `*x` goes, and
writing it is an error with the fix. Two ways to write one step would help nobody.

`Box::get`, `Ref::deref` and `Static::get` stay. The last two hold only the lifetime
or nothing, so a function that takes the handle by value can return what they lend.
The trait takes `&self`, so `r.*` cannot do that.

### What stays explicit

`&b` lends `b`, whatever the parameter is. `width(&b)` for a box is an error that
suggests `width(&b.*)`. So the reader of a call sees which of the two is lent, and the type checker has
nothing to choose. The same is true of an operand, `s == NAME.*`, a `let` and a result.

### The dot and the index

These two follow one type without a `.*`. For a loop variable `p: Ref<k, Point>`, `p.x` is `p.*.x`, and for
`r: Ref<k, [u32; 4]>`, `r[1]` is `r.*[1]`. It is safe to leave the step out here: a member of the type itself
always comes first, and a name that is found in neither place is an error. It matters in every loop over
a collection, whose elements are such handles.

A handle here is a library type with members of its own, which a pointer in Zig is not. So two things are
added to Zig's rule. A private member of the handle is passed over: `Box` has a private field `cell`, and
`b.cell` for a `Box<Node, Malloc>` is the node's. And a type that implements `Index` is indexed itself.

One step is the limit, as in Zig. Chapter 6 lets a dot follow any number. Through a
`Ref<k, Box<Point, Malloc>>` the field is now `r.*.x`, so each extra type that is read through shows, and the
compiler looks at two types at most.

## Rules

| Rule | Examples |
|---|---|
| `ops.deref.trait` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/own-type-other-contract.reject.json`, `litmus-packages/deref/generic.accept.json`, `litmus-packages/deref/target-size.reject.json`, `litmus-packages/deref/own-type-written.accept.json`, `litmus-packages/deref/argument-fact.accept.json` |
| `gen.trait.contract.restate` | `litmus-packages/deref/own-type-written.accept.json`, `litmus-packages/deref/own-type-written-other.reject.json` |
| `ops.deref.std` | `litmus-packages/deref/step-place.accept.json`, `litmus-packages/deref/step-shared-written.reject.json`, `litmus-packages/deref/step-builtin.reject.json`, `litmus-packages/deref/argument-box.accept.json`, `litmus-packages/deref/argument-ref.accept.json`, `litmus-packages/deref/argument-slice.accept.json` |
| `ops.deref` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/generic.accept.json`, `litmus-packages/deref/step-place.accept.json`, `litmus-packages/deref/step-assign.accept.json`, `litmus-packages/deref/step-index.accept.json`, `litmus-packages/deref/step-computed-kept.reject.json`, `litmus-packages/deref/constant-written.reject.json`, `litmus-packages/deref/step-move.reject.json`, `litmus-packages/deref/step-computed.accept.json`, `litmus-packages/deref/step-shared-written.reject.json`, `litmus-packages/deref/step-result.reject.json`, `litmus-packages/deref/own-deref-result.accept.json`, `litmus-packages/deref/constant.accept.json`, `litmus-packages/deref/argument-ref-dead.reject.json`, `litmus-packages/deref/argument-fact.accept.json`, `litmus-packages/deref/argument-overlap.reject.json` |
| `ops.deref.logic` | `litmus-packages/deref/contract-step.reject.json`, `litmus-packages/deref/contract-value.accept.json` |
| `ops.deref.explicit` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/argument-box.accept.json`, `litmus-packages/deref/argument-unfollowed.reject.json`, `litmus-packages/deref/argument-ref.accept.json`, `litmus-packages/deref/argument-slice.accept.json`, `litmus-packages/deref/argument-steps.accept.json`, `litmus-packages/deref/argument-itself.accept.json`, `litmus-packages/deref/argument-by-value.reject.json`, `litmus-packages/deref/operand.reject.json` |
| `ops.deref.dot` | `litmus-packages/deref/own-type.accept.json`, `litmus-packages/deref/dot.accept.json`, `litmus-packages/deref/dot-private.accept.json`, `litmus-packages/deref/dot-two-steps.reject.json`, `litmus-packages/deref/dot-missing.reject.json`, `litmus-packages/deref/dot-computed.accept.json`, `litmus-packages/deref/dot-receiver.accept.json`, `litmus-packages/deref/dot-undetermined.reject.json`, `litmus-packages/deref/argument-steps.accept.json` |
| `ops.deref.index` | `litmus-packages/deref/step-index.accept.json`, `litmus-packages/deref/index.accept.json`, `litmus-packages/deref/index-two-steps.reject.json` |
| `ops.precedence` | `litmus-packages/deref/written.accept.json`, `litmus-packages/deref/written-prefix.reject.json` |
| `syntax.expr` | `litmus-packages/deref/written.accept.json`, `litmus-packages/deref/written-prefix.reject.json` |
| `syntax.lex.tokens` | `litmus-packages/deref/written.accept.json`, `litmus-packages/deref/written-star.reject.json` |
| `life.rules` | `litmus-packages/deref/step-shared-written.reject.json`, `litmus-packages/deref/argument-ref.accept.json` |

`life.rules` changes in one row, *Open*, and no program can see that a function of
`std` is trusted. Its examples are those of `RefMut`.

## Accepted rules that change

| Rule | Change |
|---|---|
| `ops.deref` | `x.*` in place of `*x`. It says which member is called and what the place holds |
| `ops.deref.dot` | The step is written `.*`, and one is left out at most, where any number was. It says where a method with a written receiver belongs, and what happens if a type is not known yet |
| `ops.index` | It names the postfix. An index follows one type, by `ops.deref.index` |
| `ops.precedence`, `syntax.expr`, `syntax.lex.tokens` | `.*` is a token and a postfix. The prefix `*` is gone |
| `gen.trait.contract.restate` | An implementation may write out the logic members of the implementations that meet its trait's supertraits, and not only its own |
| `life.rules` | *Open* also yields a read-only place, from a `RefMut` held by `&` |
| `types.param.type`, as [RFC 0052](0052-static-data.md) revises it | The `Target` of any implementation of `Deref` may be `str` or `[U]`, and generic code may lend one |

Two rows of [DECISIONS.md](../../DECISIONS.md) speak of this: "Prefix `*r`; `.` dereferences its left side and
nothing else does" and "`.` looks through `Deref` for fields and methods; arguments and operands do not".
The first changes: the step is a postfix, and an index follows it too. The second stays. So does the decision that
[borrowed bindings use place syntax](../decisions/borrowed-bindings-use-place-syntax.md) and a star is only for dereference, with the new spelling.

`ops.index` and `types.param.type` have no row of their own above. What a program sees of the two changes is tested by the
examples of `ops.deref.index` and `ops.deref.trait`.

About 30 decided examples and two programs in `examples/` write a prefix `*`. The build
rewrites them to `x.*` or, where the place is a borrow and the star means nothing, drops the star. What each example asks stays
as it is. `litmus/ops-deref/deref-argument.reject.prvb` stays rejected, and its message names `add_one(r.*)`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two traits. Type inference gains nothing at a call: `x.*` has the type `Target` of the type of `x` |
| Contracts, logic and proofs | The caller knows `shows` for each step, as after a call of `deref`. None of the forms is written in logic |
| Ownership and permissions | `x` is held while the place is in use. `put(&mut b.*, b.y)`, `b.push(b.len())` and `swap(&mut b.x, &mut b.y)` are rejected through a box, as they are through `get_mut`, though they are not for a plain place. A test and an index through a `RefMut` need `let s = &mut m.*;` first, since what one step finds is not known at the next |
| Erasure and runtime behavior | One call of a small function for each step, inlined as `get` is |
| Modules, compilation and caching | An implementation of `Deref` is part of a type's interface. No argument is looked at twice |
| C interoperability | None. `Ptr<T>` implements neither trait |
| Diagnostics | A prefix `*x` names `x.*`. P0200 on `width(&b)` names `&b.*`, and P0202 on `greet(NAME)` names `greet(&NAME.*)` |
| Trust model and Lean model | One more trusted function in *Open*: a `RefMut` held by `&` lends a read-only place. It is held while the place is in use, and so is `Alive<k>`, so nobody writes through it or ends the lifetime meanwhile. The core does not change: every step becomes a call of an accessor. The Lean model of the type checker gains the step, the dot and the index first |

A handle that keeps something besides its target loses it on a write: after `reset(&mut n.*)` for the `Named` of
`ops.deref.trait`, nothing says that `n.id` is what it was. `IndexMut` has clauses for that. Here a type can give a
method of its own that says more, as `Vec` does, and a clause with a default can be added later without
breaking an implementation.

## Alternatives

- **`&x` follows by itself where the parameter's type asks for it**, as in Rust. This RFC first proposed it, and
  was reviewed in that form. A call is three characters shorter. But `&b` then lends the box or its value, and only the
  parameter's type says which. It also makes the type checker choose, so the order of arguments matters: for `fn same<T>(x: &T, y: &T)`,
  `same(&p, &b)` is accepted and `same(&b, &p)` is not. Each case where a type is not known yet needs a rule of its own.
- **Keep the prefix `*x`.** It is what Rust and C have. It reads from the inside out and needs parentheses
  before a dot, an index or `?`. Since it was never built, the change costs little now and much later.
- **An explicit dot and index as well**, `b.*.x`. It is consistent, and lighter than `(*b).x`. Loops would pay for it in every line:
  `t += p.*.x + p.*.y`.
- **A dot that follows any number of types**, as chapter 6 has it. The reader then does not see how many permissions and holds a
  field takes. It also needs a limit, since a type can lead to itself.
- **A rule for `Static` alone**, `greet(NAME)`. `Static` would be the one type that is
  followed without a mark.
- **`x.get()` for every type.** It is a member like any other, so a type that has a `get` of its own hides it, and an
  assignment reads `x.get_mut() = e`.
- **No rule for the index.** `r.*[1]` is short enough. But a `Ref` to a slice is what Zig calls a slice, and Zig indexes it directly.

## Prior art

Zig has [`ptr.*`](https://ziglang.org/documentation/master/#Pointers) and no prefix, and `.**` is an error that asks
for a space. A comment in its compiler says
"Zig allows dereferencing a single pointer during field lookup"
([`fieldVal` in Sema.zig](https://github.com/ziglang/zig/blob/0.14.0/src/Sema.zig)), and a method call finds its function the same way. An
index and a range work on a pointer to an array and on a slice. An argument never follows a pointer. Zig does turn a pointer
to an array into a slice at a call, which is another matter: here that is written `&a[..]`.

Rust has the trait, writes `*x`, follows any number of types for a dot, and follows them at a call too
([deref coercion](https://doc.rust-lang.org/reference/type-coercions.html)). Its `Deref` has no contract, so a caller
knows nothing of the value.

## Unresolved questions

None for the owner. The exact words of the messages are the build's to change.

What ran, on the compiler of PR 739: the trait under another name, with
implementations for `Box`, `Ref` and an own type, and a generic function over it. And the examples, with
each step written as `get`, `get_mut`, `deref` or `deref_mut`. An index or a right side that reads the place it
writes was put in a `let` before the assignment. Of the 21 accepted examples 18 pass so. `argument-slice` needs
`Vec` as a slice, `constant` stops at something else that the compiler does not support yet, and `dot-receiver` asks for a lookup
that it does not have. Of the 20 rejected ones 15 pass once the one mistake they ask about is put right, and `step-result` and
`own-type-other-contract` give the error they expect. `target-size`, `constant-written` and `dot-undetermined` were only read.
`own-type-written` and `own-type-written-other` came later. Both behave as written, with the trait under another name,
on a trial build of the compiler that has the revised `gen.trait.contract.restate`.

Two things that the rules promise do not work today through `get_mut`, and are part of step 2 ([issue](../../issues/deref.md)):
`b.get_mut() = e` is rejected (P0307) if `e` or an index reads `b`, and assigning to an element of a place that an
accessor yields stops in the compiler's own checker (P0907).

The build goes in these steps:

1. The two traits in `std::ops`, with implementations for `Box`, `Ref` and `RefMut`.
   `gen.trait.contract.restate` first has to take a contract that is written out over snapshots
   and one about `final!`, which it refuses today.
2. `x.*`, the dot and the index, in the Lean model of the type checker first, with the examples that write `*x` changed.
3. `Static` with RFC 0052, and `Vec` once it can lend its elements as one slice,
   which no function of `std` does yet.
