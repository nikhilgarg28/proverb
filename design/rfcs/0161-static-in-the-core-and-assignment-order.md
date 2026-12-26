# RFC 0161: `Static<T>` in the core, and the order of `x += e`

- **Status:** draft
- **Issue:** issues/static-in-the-core.md
- **Supersedes:** none

## Summary

Two builds need rules that no accepted RFC writes down.

1. **`Static<T>` in the core.** RFC 0052 gives the core a type `static T` and says that a compiler trusts it. It
   doesn't say how the core forms a handle, how it reads one, or how one static holds the address of another. This
   RFC does. The core gets one operand, `&static p`, and one trusted function, `static_get`. It replaces one
   sentence of RFC 0052, by which a handle was formed together with a fact about its address.
2. **The order of `x += e`.** The right side of every assignment runs first. The owner chose this on a decision card
   on 2026-12-26. RFC 0148 already has it for `b.* += e`. The compiler on main reads `x` first.

The second changes what programs do: `x += f(&mut x)` adds to what `f` left in `x`, as in Rust. The first
changes nothing that a program may write.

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

For the order, take a function that uses up part of a budget and returns how much it gives back:

```
budget += spend(&mut budget);
```

Today this adds to the budget from before the call, so what `spend` wrote is lost. With `budget.* += ..` through a
`Box` it isn't, by RFC 0148. The same line should not mean two things.

## Design

**A handle.** `&static p` is the address of `p`, a place in a static. It is the only way a function's code makes a
handle. The place may be a part, such as a field or an element. A static that is a `static mut` has none, since its
storage is written. `static_get(h)` is the place that `h` is the address of. Its content is what the logic already
knows of `h`, because the snapshot of a handle is the snapshot of the value.

The two together need no fact about an address. RFC 0052 formed a handle from an address constant with its
`StaticAt` fact. Here the rule for `&static p` checks the root of `p` and nothing else has to be proved or kept. The
fact comes only with `as_ptr`, where code asks for the address.

**A static that holds handles.** The part of a static's data that is a handle is `&static Y`. `Y` is declared before
the static, so no static leads back to itself. The compiler puts them in such an order, and reports a circle in the
source as P0330.

**Sizes.** The handle of a slice or of text has a length. So the size of a `Static<T>` isn't known while `T` is a
type parameter.

**The order.** `p = e` and `p += e` evaluate `e`, then the indices in `p` from left to right, then the steps in `p`. A
compound assignment reads `p` last. A plain operator keeps its order, left operand first:

```
let mut x = 40u32;
x += { x = 100; 2 };        // 102
let y = x + { x = 0; 1 };   // 103
```

The precise rules are in chapters [6](../../spec/06-operations.md), [13](../../spec/13-core.md) and
[14](../../spec/14-elaboration.md). In [chapter 52](../../spec/52-proposed-static-data.md) only the table after
`types.static.read` changes, in its row for `core.syntax.types`.

## Rules

| Rule | Examples |
|---|---|
| `ops.assign.order` | `litmus/ops-assign-order/compound-right-side-first.accept.prvb`, `litmus/ops-assign-order/operands-left-to-right.accept.prvb`, `litmus/ops-assign-order/compound-right-side-first.reject.prvb` |
| `elab.element` | `litmus/ops-assign-order/index-after-right-side.accept.prvb`, `litmus/ops-assign-order/index-after-right-side.reject.prvb` |
| `core.check.static-addr` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-a-static-mut.reject.prvb` |
| `core.syntax.places` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-a-static-mut.reject.prvb` |
| `core.syntax.types` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-itself.reject.prvb` |
| `core.syntax.decls` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-itself.reject.prvb` |
| `core.dyn.static` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-itself.reject.prvb` |
| `types.static.read` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/types-static/read-not-written.reject.prvb` |

The core's rules also have programs of their own in `litmus-chapter13/`, exported from the Lean model. The names
begin with `statics-` and `size-a-handle-`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond RFC 0052. |
| Contracts, logic and proofs | After `x += e`, the known value of `x` is the one that `e` left, plus `e`. An index on the left is proved in bounds with what is known after `e`. |
| Ownership and permissions | A borrow in `e` of the place on the left has ended before that place is read. So `x += f(&mut x)` is still accepted. |
| Erasure and runtime behavior | A handle is an address, with a length for a slice or text. The data of a static may hold the address of another, which the C, LLVM and Cranelift backends write as a relocation. |
| Modules, compilation and caching | For now, a development build that has such data compiles the program as one unit. |
| C interoperability | None. C sees an address only through `as_ptr`. |
| Diagnostics | None new. P0200 and P0330 cover the refused programs. |
| Trust model and Lean model | The Lean model has the type, the operand and the function first. Trusted as RFC 0052 says: that the compiler places each value so that the place read has the value stated. Nothing else is. |

## Alternatives

**An address constant with a `StaticAt` fact, as RFC 0052 has it.** Every handle would carry a fact that only `as_ptr`
uses, and `get` would need it as a proof. The checker would have to connect an address, a fact and a type that the
place `p` already names together.

**A handle as a struct around a pointer.** The snapshot of a struct holds its fields, so the address would be in the
logic. RFC 0052 rules this out.

**`x` first in `x += e`.** This is what main does. It is the order of `x = x + e`. But then `b.* += e` and `x += e`
differ, or `b.*` is stepped to before `e` runs, and `e` could not use `b`.

**An error where `e` writes `x`.** No order would have to be known. It would refuse `x += f(&mut x)`, which Rust
accepts for integers, and needs a rule of its own.

## Prior art

Rust evaluates the right side of `x += e` first where both are of a primitive type, and the left side first
otherwise. Here the order is the same for every type. C leaves it to the compiler. In Rust a `&'static T` may be in a
static's data and its initializer may name other statics. LLVM writes such data as relocations.

## Unresolved questions

No choice is open. [The issue](../../issues/static-in-the-core.md) asks whether the text says what was meant.

What has run, on branches that are not on main:

- The first part, on the branch `claude/static-handles`: the Lean model accepts and refuses its programs as
  they are marked, and the compiler's checker agrees with it.
- The second, on the branch `claude/deref-steps`, with the examples in `litmus/ops-assign-order` as marked.
- The examples in `litmus/core-static` with the source form of `Static<T>`, on the branch `claude/static-type`.

The build has three steps: the core and the backends, then the order of assignments with RFC 0148's `x.*`, then the
source form of `Static<T>` as RFC 0052 has it.
