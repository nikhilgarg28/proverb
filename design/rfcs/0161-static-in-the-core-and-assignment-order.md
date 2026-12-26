# RFC 0161: `Static<T>` in the core, and the order of `x += e`

- **Status:** draft
- **Issue:** issues/static-in-the-core.md
- **Supersedes:** none

## Summary

Two builds need rules that no accepted RFC writes down.

1. **`Static<T>` in the core.** RFC 0052 gives the core a type `static T` and says that a compiler trusts it. It
   doesn't say how the core forms a handle, how it reads one, or how one static holds the address of another. This
   RFC does. The core gets one operand, `&static p`, and one trusted function, `static_get`. Two statements of
   RFC 0052 change. A handle is formed from a place, and no longer together with a fact about its address. And a
   handle is no longer the same thing as its value in a proof, because that lets a program read a number as an
   address.
2. **The order of `x += e`.** The right side of every assignment runs first. The owner chose this on a decision card
   on 2026-12-26. RFC 0148 already has it for `b.* += e`. The compiler on main reads `x` first.

The second changes what programs do: `x += f(&mut x)` adds to what `f` left in `x`, as in Rust. The first
changes one thing that a program writes: `model!(h) === 42` where RFC 0052 allowed `h === 42`. No example of
RFC 0052 uses the second form.

Both are built, the first in the Lean model before the compiler. What has run is under "Unresolved questions".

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

A proof about a handle must not be a proof about a number either. RFC 0052 gave `Static<u64>` and `u64` one type
in proofs. The memory model of RFC 0082 records what a cell holds by that type. So a proof that a cell holds the
`u64` 20 was also a proof that it holds a `Static<u64>` whose value is 20, and this function passed the checker:

```
logic fn same(x: HeapStake, a: Loc, v: Snap<u64>, h: @(reads<Heap, u64>(x, a, v, copyable<u64>())))
    -> @(reads<Heap, Static<u64>>(x, a, v, copyable<Static<u64>>())) { h }
```

With it, a program without `trusted` read the number 20 as an address and crashed. A review of this RFC found it.
Nothing of `Static` was on main.

For the order, take a function that uses up part of a budget and returns how much it gives back:

```
budget += spend(&mut budget);
```

Today this adds to the budget from before the call, so what `spend` wrote is lost. With `budget.* += ..` through a
`Box` it isn't, by RFC 0148. The same line should not mean two things.

## Design

**A handle.** `&static p` is the address of `p`, a place in a static. It is the only way a function's code makes a
handle. The place may be a part, such as a field or an element. A static that is a `static mut` has none, since its
storage is written. `static_get(h)` is the place that `h` is the address of. Its content is the value that the
logic has for `h`.

**A handle in a proof.** The snapshot type of `Static<T>` is a type of its own, with the one field `value` of type
`Snap<T>`. It is what a struct with that field would have. Its model is the model of `T`, as RFC 0052 says. So:

```
static LARGE: u32 = 40;
let h: Static<u32> = LARGE;
prove!(model!(h) === 40);                        // accept
prove!(Static::value(h) === snap!(LARGE));       // accept: the snapshot of the value
prove!(snap!(h) === snap!(LARGE));               // reject: P0200, two types
```

The address is still in no snapshot. So two handles to equal values are equal in a proof, and `Static<T>` still
meets the law of `Structural`, which text constants as const arguments need (RFC 0138). `Static<str>` and
`Static<[u8]>` share a snapshot type in the core, as `str` and `[u8]` do. Both are an address and a length of the
same bytes, and the type checker still tells them apart.

The two together need no fact about an address. RFC 0052 formed a handle from an address constant with its
`StaticAt` fact. Here the rule for `&static p` checks the root of `p` and nothing else has to be proved or kept. The
fact comes only with `as_ptr`, where code asks for the address.

**A static that holds handles.** The part of a static's data that is a handle is `&static Y`. `Y` is declared before
the static, so no static leads back to itself. The compiler puts them in such an order, and reports a circle in the
source as P0330. A constant's value may hold one too, by RFC 0138. A type may lead to itself through a handle, as a
list's node does, and proofs about it follow RFC 0108.

**A handle to a part.** The core forms a handle to a field or an element. No program can write one, since
`types.static.form` takes a whole static or constant.

**Sizes.** A handle is a pointer, and one to a slice or to text is a pointer and a length. So the size of a
`Static<T>` isn't known while `T` is a type parameter. `Option<Static<T>>` of a sized `T` is one pointer, as
`Option<Ptr<T>>` is.

**The order.** `p = e` and `p += e` evaluate `e`, then the indices in `p` and the arguments of calls in it from left
to right, then those calls and the steps in `p`. A
compound assignment reads `p` last. A plain operator keeps its order, left operand first:

```
let mut x = 40u32;
x += { x = 100; 2 };        // 102
let y = x + { x = 0; 1 };   // 103
```

If `e` moves away what `p` is a part of, `s.v += eat(s)` is refused, as any use of `s` after the call is. If `e`
doesn't finish, as in `x += return 7`, nothing on the left is evaluated.

The precise rules are in chapters [6](../../spec/06-operations.md), [13](../../spec/13-core.md) and
[14](../../spec/14-elaboration.md). [Chapter 52](../../spec/52-proposed-static-data.md) changes where it says what
the snapshot of a handle is and how `get` is trusted. [Chapter 82](../../spec/82-proposed-machine-model.md) gets the
size of a handle, [chapter 108](../../spec/108-proposed-recursive-types-in-proofs.md) the handle as a type that
holds its argument, and [chapter 148](../../spec/148-proposed-deref.md) the value that `Static`'s `Deref` shows.

## Rules

| Rule | Examples |
|---|---|
| `ops.assign.order` | `litmus/ops-assign-order/compound-right-side-first.accept.prvb`, `litmus/ops-assign-order/whole-written-by-right-side.accept.prvb`, `litmus/ops-assign-order/through-a-mut-parameter.accept.prvb`, `litmus/ops-assign-order/call-on-the-left.accept.prvb`, `litmus/ops-assign-order/operands-left-to-right.accept.prvb`, `litmus/ops-assign-order/compound-right-side-first.reject.prvb`, `litmus/ops-assign-order/left-side-moved.reject.prvb` |
| `elab.element` | `litmus/ops-assign-order/index-after-right-side.accept.prvb`, `litmus/ops-assign-order/index-after-right-side.reject.prvb` |
| `core.check.static-addr` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-a-static-mut.reject.prvb` |
| `core.syntax.places` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-a-static-mut.reject.prvb` |
| `core.syntax.types` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/number-read-as-a-handle.reject.prvb` |
| `core.syntax.decls` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-itself.reject.prvb` |
| `core.dyn.static` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-itself.reject.prvb` |
| `types.static` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/types-static/handle-is-not-its-value.reject.prvb`, `litmus/core-static/number-read-as-a-handle.reject.prvb` |
| `types.static.read` | `litmus/types-static/value-in-logic.accept.prvb`, `litmus/types-static/read-not-written.reject.prvb` |
| `types.snapshot.recursive.held` | `litmus/core-static/list-of-handles.accept.prvb`, `litmus/core-static/handle-to-itself.reject.prvb` |

The core's rules also have programs of their own in `litmus-chapter13/`, exported from the Lean model. The names
begin with `statics-` and `size-a-handle-`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Static<T>` gets `logic fn value`, as `Box` has. |
| Contracts, logic and proofs | `get` states `snap!(r) === Static::value(self)`. After `x += e`, the known value of `x` is the one that `e` left, plus `e`. An index on the left is proved in bounds with what is known after `e`. |
| Ownership and permissions | A borrow in `e` of the place on the left has ended before that place is read. So `x += f(&mut x)` is still accepted. |
| Erasure and runtime behavior | A handle is an address, with a length for a slice or text. The data of a static may hold the address of another, which the C, LLVM and Cranelift backends write as a relocation. |
| Modules, compilation and caching | For now, a development build that has such data compiles the program as one unit. |
| C interoperability | None. C sees an address only through `as_ptr`. |
| Diagnostics | None new. P0200 and P0330 cover the refused programs. |
| Trust model and Lean model | The Lean model has the type, the operand and the function first. Trusted: that the compiler places each value so that the place `static_get` yields has the value in the handle's snapshot. RFC 0052 trusts the same with the fact `StaticAt`, which `as_ptr` still gives. The row `trusted.static-fact` of `design/TRUST.md` says both. |

## Alternatives

**An address constant with a `StaticAt` fact, as RFC 0052 has it.** Every handle would carry a fact that only `as_ptr`
uses, and `get` would need it as a proof. The checker would have to connect an address, a fact and a type that the
place `p` already names together.

**One type in proofs for a handle and its value, as RFC 0052 has it.** Then `h === 42` is a statement. To close the
hole above, a cell in memory would have to record the exact type it holds and not its snapshot type. That changes
what every proof about memory rests on, for one type.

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

- The first part, on the branch `claude/static-handles`: the Lean model accepts and refuses its programs as
  they are marked, and the compiler's checker agrees with it.
- The second, on the branch `claude/deref-steps`, with the examples in `litmus/ops-assign-order` as marked.
- The examples in `litmus/core-static` with the source form of `Static<T>`, on the branch `claude/static-type`.

The build has three steps: the core and the backends, then the order of assignments with RFC 0148's `x.*`, then the
source form of `Static<T>` as RFC 0052 has it.
