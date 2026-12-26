# RFC 0161: `Static<T>` in the core, and the order of `x += e`

- **Status:** proposed
- **Issue:** issues/static-in-the-core.md
- **Supersedes:** none

## Summary

Two builds need rules that no accepted RFC writes down.

1. **`Static<T>` in the core.** RFC 0052 gives the core a type `static T` and says that a compiler trusts it. It
   doesn't say how the core forms a handle, how it reads one, or how one static holds the address of another. This
   RFC does. The core gets one operand, `&static p`, and one trusted function, `static_get`. One statement of
   RFC 0052 changes: a handle is formed from a place, and no longer together with a fact about its address.
2. **The order of `x += e`.** The right side of every assignment runs first. The owner chose this on a decision card
   on 2026-12-26. RFC 0148 already has it for `b.* += e`. The compiler on main reads `x` first.

The second changes what programs do: `x += f(&mut x)` adds to what `f` left in `x`, as in Rust. The first changes
nothing that a program writes.

The first relies on [RFC 0166](0166-cells-record-the-exact-type.md), by which a cell in memory records the exact type
of its value. `Static<T>` is on main only once that is built.

Both parts are built, the first in the Lean model before the compiler. What has run is under "Unresolved questions".

## Motivation

A table of a program's data holds text and the addresses of other tables:

```
static SMALL: u32 = 2;
static LARGE: u32 = 40;
static BOTH: [Static<u32>; 2] = [SMALL, LARGE];

fn main() -> u32 { BOTH[0].get() + BOTH[1].get() }
```

`BOTH` is two addresses in the program's data. The core checker has to accept that `BOTH[0].get()` is `2`, with no
permission and no borrow, and has to refuse a handle to something that is written or that ends.

To a proof, a handle is the value that it leads to (RFC 0052). So a proof that a cell holds the number 20 must not
serve as a proof that it holds a handle to 20, or a program could read address 20. Before RFC 0166 it did: the record
of a cell held the snapshot type of its value, which `u64` and `Static<u64>` share. A review of this RFC found that,
and it is why RFC 0166 was written.

For the order, take a function that uses up part of a budget and returns how much it gives back:

```
budget += spend(&mut budget);
```

Today this adds to the budget from before the call, so what `spend` wrote is lost. With `budget.* += ..` through a
`Box` it isn't, by RFC 0148. The same line should not mean two things.

## Design

**A handle.** `&static p` is the address of `p`, a place in a static. It is the only way a function's code makes a
handle. The place may be a part, such as a field or an element. A static that is a `static mut` has none, since its
storage is written, and neither has a shared static of RFC 0134, whose storage threads write. `static_get(h)` is the
place that `h` is the address of. Its content is the value that the logic has for `h`, so `get` gives that the snapshot
of its result is the handle's. RFC 0052 said it of the two models, which says less for a type with a model of its own.

**A handle in a proof.** RFC 0052 stands. The snapshot type of `Static<T>` is that of `T`, and the handle's snapshot is
the value's:

```
static LARGE: u32 = 40;
let h: Static<u32> = LARGE;
prove!(model!(h) === 40);                        // accept
prove!(snap!(h) === snap!(LARGE));               // accept
```

The address is in no snapshot. So two handles to equal values are equal in a proof, and `Static<T>` meets the law of
`Structural`, which text constants as const arguments need (RFC 0138). In memory the two are told apart, because the
exact types of `u32` and `Static<u32>` differ (`mach.type`).

**No fact about an address.** RFC 0052 formed a handle from an address constant with its
`StaticAt` fact. Here the rule for `&static p` checks the root of `p` and nothing else has to be proved or kept. The
fact comes only with `as_ptr`, where code asks for the address.

**A static that holds handles.** The part of a static's data that is a handle is `&static Y`. Statics may stand in any
order, but none may lead back to itself, because its value in proofs would then contain itself. The core checks that.
A circle in the source is the error that RFC 0138 has for a constant that needs its own value. A constant's value may
hold a handle too, by RFC 0138, which also says when a handle may lead to a constant of a type parameter, such as
`C::NAME`. A type may lead to itself through a handle, as a list's node does. Proofs about it follow RFC 0108, and RFC
0127 where several types lead to each other.

**A handle to a part.** The core forms a handle to a field or an element. No program can write one, since
`types.static.form` takes a whole static or constant.

**Sizes.** A handle is a pointer, and one to a slice or to text is a pointer and a length. A type parameter stands only
for sized types, except in `Static`'s own members. The core doesn't make that difference, so to it the size of a
`Static<T>` isn't known while `T` is a type parameter, an associated type of one or a type that a trait value hides.
`Option<Static<T>>` of a sized `T` is one pointer, as `Option<Ptr<T>>` is.

**The order.** `p = e` and `p += e` evaluate `e`. Then they evaluate the indices in `p` and the arguments of calls in
it from left to right, each one completely. Then they make those calls and the steps in `p`. A compound assignment
reads `p` last. A plain operator keeps its order, left operand first:

```
let mut x = 40u32;
x += { x = 100; 2 };        // 102
let y = x + { x = 0; 1 };   // 103
```

If `e` moves away what `p` is a part of, `s.v += eat(s)` is refused, as any use of `s` after the call is. `s.v = next(s.v)`
is accepted, since a plain assignment fills a field that was moved out. If `e` doesn't finish, as in `x += return 7`,
nothing on the left is evaluated.

The precise rules are in chapters [6](../../spec/06-operations.md), [13](../../spec/13-core.md) and
[14](../../spec/14-elaboration.md). [Chapter 52](../../spec/52-proposed-static-data.md) changes where it says how a
handle is formed and how `get` is trusted. [Chapter 82](../../spec/82-proposed-machine-model.md) gets the size of a
handle, [chapter 108](../../spec/108-proposed-recursive-types-in-proofs.md) the handle as a type that holds its
argument, and [chapter 166](../../spec/166-proposed-exact-types.md) the exact type of a handle.

## Rules

| Rule | Examples |
|---|---|
| `ops.assign.order` | `litmus/ops-assign-order/compound-right-side-first.accept.prvb`, `litmus/ops-assign-order/moved-field-filled.accept.prvb`, `litmus/ops-assign-order/argument-evaluated-whole.accept.prvb`, `litmus/ops-assign-order/indices-left-to-right.accept.prvb`, `litmus/ops-assign-order/whole-written-by-right-side.accept.prvb`, `litmus/ops-assign-order/through-a-mut-parameter.accept.prvb`, `litmus/ops-assign-order/operator-method.accept.prvb`, `litmus/ops-assign-order/call-on-the-left.accept.prvb`, `litmus/ops-assign-order/right-side-returns.accept.prvb`, `litmus/ops-assign-order/operands-left-to-right.accept.prvb`, `litmus/ops-assign-order/compound-right-side-first.reject.prvb`, `litmus/ops-assign-order/left-side-moved.reject.prvb` |
| `elab.element` | `litmus/ops-assign-order/index-after-right-side.accept.prvb`, `litmus/ops-assign-order/indices-left-to-right.accept.prvb`, `litmus/ops-assign-order/index-after-right-side.reject.prvb` |
| `elab.accessor-extent` | `litmus/ops-assign-order/call-on-the-left.accept.prvb`, `litmus/ops-assign-order/argument-evaluated-whole.accept.prvb` |
| `elab.table` | `litmus/ops-assign-order/compound-right-side-first.accept.prvb`, `litmus/types-static/value-in-logic.accept.prvb` |
| `core.check.static-addr` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/types-static/form-static-mut.reject.prvb` |
| `core.syntax.places` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/core-static/place-of-a-handle.accept.prvb`, `litmus/types-static/form-static-mut.reject.prvb` |
| `core.syntax.types` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/number-read-as-a-handle.reject.prvb` |
| `core.syntax.decls` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/list-of-handles.accept.prvb`, `litmus/core-static/handle-to-a-static-mut.reject.prvb`, `litmus-packages/core-static/handle-to-itself.reject.json` |
| `core.dyn.static` | `litmus/core-static/handle-in-a-static.accept.prvb` |
| `types.static` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/core-static/number-read-as-a-handle.reject.prvb` |
| `types.static.form` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/types-static/form-static-mut.reject.prvb` |
| `types.static.read` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/types-static/read-not-written.reject.prvb` |
| `core.check.static` | `litmus/core-static/place-of-a-handle.accept.prvb` |
| `core.check.accessor-def` | `litmus/core-static/place-of-a-handle.accept.prvb` |
| `core.ctx.own.cell` | `litmus/core-static/place-of-a-handle.accept.prvb` |
| `core.ctx.unsized` | `litmus/core-static/place-of-a-handle.accept.prvb` |
| `core.dyn.state` | `litmus/core-static/place-of-a-handle.accept.prvb` |
| `core.dyn.steps` | `litmus/core-static/place-of-a-handle.accept.prvb` |
| `mach.value` | `litmus/core-static/handle-in-memory.accept.prvb`, `litmus/core-static/size-of-a-handle.accept.prvb`, `litmus/core-static/size-of-a-handle-to-a-parameter.reject.prvb` |
| `mach.value.size` | `litmus/core-static/size-of-a-handle.accept.prvb`, `litmus/core-static/size-of-a-handle-to-a-parameter.reject.prvb` |
| `mach.type` | `litmus/core-static/handle-in-memory.accept.prvb`, `litmus/core-static/number-read-as-a-handle.reject.prvb` |
| `types.snapshot.recursive.held` | `litmus/core-static/list-of-handles.accept.prvb`, `litmus/core-static/tree-through-a-slice.reject.prvb` |

Seven of the core's rules and two of the elaborator's get one more case that they allow, and what they refuse stays as
it is. So they have only accepted examples here.

The core's rules also have programs of their own in `litmus-chapter13/`, exported from the Lean model. The names
begin with `statics-` and `size-a-handle-`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. `Static<T>` has the members that RFC 0052 gives it. |
| Contracts, logic and proofs | After `x += e`, the known value of `x` is the one that `e` left, plus `e`. An index on the left is proved in bounds with what is known after `e`. |
| Ownership and permissions | A borrow in `e` of the place on the left has ended before that place is read. So `x += f(&mut x)` is still accepted. |
| Erasure and runtime behavior | A handle is an address, with a length for a slice or text. The data of a static may hold the address of another, which the C, LLVM and Cranelift backends write as a relocation. |
| Modules, compilation and caching | For now, a development build that has such data compiles the program as one unit. |
| C interoperability | None. C sees an address only through `as_ptr`. |
| Diagnostics | None new. The refused programs get P0291, P0310 and P0312, P0200 where a `static mut` is given for a handle, and for a circle the error of RFC 0138. |
| Trust model and Lean model | The Lean model has the type, the operand and the function first. Trusted: that the compiler places each value so that the place `static_get` yields has the value that the handle has in proofs. RFC 0052 trusts the same with the fact `StaticAt`, which only `as_ptr` gives now. That a number in memory is never read as a handle rests on RFC 0166. The row `trusted.static-fact` of `design/TRUST.md` says both. |

## Alternatives

**An address constant with a `StaticAt` fact, as RFC 0052 has it.** Every handle would carry a fact that only `as_ptr`
uses, and `get` would need it as a proof. The checker would have to connect an address, a fact and a type that the
place `p` already names together.

**A type of its own for a handle in proofs.** An earlier draft had a snapshot type with one field for the value, so that
no number could pass for a handle in memory. Then `snap!(h) === snap!(LARGE)` is an error, and only this one type is
safe. RFC 0166 does it for every type, and a handle keeps the meaning that RFC 0052 gave it.

**A handle as a struct around a pointer.** The snapshot of a struct holds its fields, so the address would be in the
logic. RFC 0052 rules this out.

**`x` first in `x += e`.** This is what main does. It is the order of `x = x + e`. But then `b.* += e` and `x += e`
differ, or `b.*` is stepped to before `e` runs, and `e` could not use `b`.

**An error where `e` writes `x`.** No order would have to be known. It would refuse `x += f(&mut x)`, which Rust
accepts for integers, and needs a rule of its own.

## Prior art

Rust evaluates the right side of `x += e` first where both are of a primitive type, and the left side first
otherwise. Here the order is the same for every type. C++17 also evaluates the right side of every assignment first.
In C, a program whose right side writes what is on the left has no defined result, or one of two. In Rust a
`&'static T` may be in a static's data, and statics may even lead to each other in a circle. LLVM writes such data as
relocations.

## Unresolved questions

No choice is open. [The issue](../../issues/static-in-the-core.md) asks whether the text says what was meant.

What has run, on branches that are not on main:

- The first part, on the branch `claude/static-core`: the Lean model accepts and refuses its 45 programs as they are
  marked, and the compiler's checker agrees with it.
- The second, on the branch `claude/deref-steps-next`, with the examples in `litmus/ops-assign-order` as marked.
- The examples in `litmus/core-static`, with the source form of `Static<T>`, on the branch `claude/static-source`. All
  are as marked but two. `list-of-handles` runs without its `prove!`. The compiler doesn't yet know the value of a
  static in proofs if its type leads back to itself. `size-of-a-handle-to-a-parameter` is refused, but as something that
  the compiler does not support yet.

The build has three steps: the core and the backends, then the order of assignments with RFC 0148's `x.*`, then the
source form of `Static<T>` as RFC 0052 has it.
