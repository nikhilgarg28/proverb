# RFC 0092: Explicit lending and iterator loop heads

- **Status:** accepted
- **Issue:** issues/receiver-lending.md
- **Supersedes:** none

## Summary

Open a loan with a written `using` block. Pass an iterator to `for`.
Ordinary methods, including methods taking `&self`, still work directly.

```
let total = using xs.lend() as r {
    r.iter().map(|x| x.price).sum()
};

for x in xs.into_iter() { consume(x); }
```

These examples assume a collection with the corresponding handle method
and by-value conversion. A range already has an ordinary `iter` method.
Its `numbers.iter().map(|x| x).sum()` requires no special lookup.

## Motivation

The caller can see which place is held, whether entry requires exclusive
access and how long the capability lives. One block can cover several
operations. The price is an extra binding even for a single reduction.

## Design

### Method lookup and cleanup

Ordinary lookup, including dereferencing, finishes at the written
receiver. If a method belongs to the inside of a scope, call it there.
[Chapter 92](../../spec/92-proposed-receiver-lending.md) uses the existing
`Lend`, `LendMut` and `Scope` protocols and [using blocks](0030-using-blocks.md).

```
let a = pair(using x.lend() as r { r.get() }, bump(&mut x));
using x.lend_mut() as mut r {
    r.deref_mut() = 42u32;
    inspect(r.freeze());
}
```

In the first call cleanup precedes the second argument. Moving the block
around the whole call would hold `x` through the write and must fail.
In the second example the write is visible after exit. A result carrying
the fresh key cannot leave the block.

### Loop heads

| Written head | Behavior |
|---|---|
| `for x in it` | Step an iterator value directly. |
| `for x in xs.into_iter()` | Evaluate the written conversion once, then step its result. |
| `for x in &mut it` | Advance an existing writable iterator place. Its progress remains available after a break. |
| `for x in &xs` | Reject. No loan is opened. |
| `for x in &mut xs` for a collection without Iterator | Reject. No search for an exclusive lending accessor. |

To borrow a collection, put the loop inside the scope.

```
using xs.lend() as r {
    for x in r.iter() { visit(x); }
}
using xs.lend_mut() as mut r {
    for x in r.iter_mut() { update(x); }
}
```

The iterator is cleaned up before the surrounding block exits. The
in-place rule retains the identity of the cursor for `step`, `within`
and kept facts. It requires no fresh lending key. A type implementing
both Iterator and IntoIterator is stepped directly unless the caller
writes the conversion.

## Rules

| Rule | Examples |
|---|---|
| `ops.receiver.lend` | `litmus-packages/receiver-lending/shared.accept.json`, `litmus-packages/receiver-lending/exclusive.accept.json`, `litmus-packages/receiver-lending/immutable.reject.json`, `litmus-packages/receiver-lending/direct-wins.accept.json`, `litmus-packages/receiver-lending/no-retry.reject.json`, `litmus-packages/receiver-lending/implicit-shared.reject.json`, `litmus-packages/receiver-lending/implicit-exclusive.reject.json` |
| `ops.receiver.only` | `litmus-packages/receiver-lending/shared.accept.json`, `litmus-packages/receiver-lending/argument.reject.json`, `litmus-packages/receiver-lending/capture-free.accept.json` |
| `elab.receiver.order` | `litmus-packages/receiver-lending/siblings.accept.json`, `litmus-packages/receiver-lending/earlier.accept.json`, `litmus-packages/receiver-lending/later-conflict.reject.json` |
| `elab.receiver.extent` | `litmus-packages/receiver-lending/siblings.accept.json`, `litmus-packages/receiver-lending/chain.accept.json`, `litmus-packages/receiver-lending/escape.reject.json` |
| `elab.receiver.exit` | `litmus-packages/receiver-lending/chain.accept.json`, `litmus-packages/receiver-lending/escape.reject.json` |
| `ops.for.consume` | `litmus/ops-for/for-consume.accept.prvb`, `litmus-packages/receiver-lending/implicit-conversion.reject.json` |
| `ops.for.lend` | `litmus/ops-for/for-lend.accept.prvb`, `litmus/ops-for/for-lend-holds.reject.prvb`, `litmus-packages/receiver-lending/borrowed-head.reject.json`, `litmus-packages/receiver-lending/mutable-head.reject.json` |
| `core.check.enter.tuple` | `litmus-packages/ops-using/generic-scope-tuple.accept.json`, `litmus-packages/ops-using/component-token-ended.reject.json` |
| `ops.for.place` | `litmus-packages/loop-exits/for-place-kept.accept.json`, `litmus-packages/loop-exits/for-place-step-after-loop.reject.json` |
| `gen.std.iter.within` | `litmus-packages/range-loops/within-named.accept.json`, `litmus-packages/range-loops/within-after-loop.reject.json` |

The last three rows track the removal of shorthand from related chapters.
Their scope entry, cursor identity and proof rules remain in force.

## Interactions

The written scope provides the usual facts and permissions. Captures
and argument modes remain explicit. The compiler checks ordinary calls
and the existing scope operations, including cleanup on early exits.
The lifetime key and capability erase as usual. There is no additional
lookup dependency, runtime dispatch, C ABI change or new trusted function.
A missing method should identify the written receiver. A bad loop head
should explain the iterator requirement.

## Alternatives

The earlier draft tried a shared and then an exclusive scope on a
lookup miss. That shortened a single reduction but required reconstructing
evaluation order and inferring how far a fresh key must travel through
nested calls. In `make(&mut x).add(x.freeze())` opening a loan around the
call would incorrectly hold the owner during the earlier mutation.

Borrowed loop shorthand had an obvious lexical boundary but gave `&xs`
a special meaning only in loop heads. Explicit blocks also handle chains
and multiple operations. A future proposal can revisit shorthand with
evidence from real collection APIs.

## Prior art

[Rust for loops](https://doc.rust-lang.org/reference/expressions/loop-expr.html#iterator-loops)
insert an IntoIterator conversion. Proverb leaves that library call visible.

## Unresolved questions

None for this decision. A library replacement for in-place iteration
would need to preserve both progress and facts about the named cursor.
