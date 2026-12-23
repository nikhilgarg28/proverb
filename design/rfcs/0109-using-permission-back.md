# RFC 0109: A `using` block may use up the permission it holds, if it holds one again at every exit

- **Status:** proposed
- **Issue:** issues/using-permission-back.md
- **Supersedes:** none

## Summary

Inside a `using` block the program holds the permission `Held<k>` that the
scope's `enter` gave. Today the block may lend it with `&` or `&mut` and may
never pass it by value: only the scope's `exit` takes it. This RFC lets the
block use it as any permission it owns. What stays required is that the
block owns a permission of the type `Held<k>`, whichever one it is, wherever
the block is left.

It changes `ops.using.deed` and `core.check.enter.pinned`, and reverses the
verdict of one example that said the old rule was deliberate. RFC 0087 is
otherwise unchanged. The owner chose this on 2026-12-23
([record](../decisions/using-permission-may-be-used-up.md)). Nothing here
has been run: the compiler implements the old rule.

## Motivation

A block of stack memory can be lent to an allocator through `using`. The
scope's `Held<a>` is the permission to memory nobody has used yet:

```
using<a> block as p {           // the block's place holds Fresh<a, N, ALIGN, STACK>
    let arena = Arena::adopt(p);    // uses it up: the memory is the arena's
    let x = arena.alloc(7u32);
    ..
    arena.release();            // gives a Fresh<a, N, ALIGN, STACK> back
}                               // exit takes it
```

`adopt` must take `Fresh` by value, because while the arena owns the memory
nobody else may treat it as unused. Today that is an error, although the
block holds the same permission again when it ends. The only other way to
write it is a trusted function for each such pair, outside `using`.

The same rule rejects a helper that takes the permission and gives it back:

```
fn relay<k: Lifetime>() needs(a: Alive<k>) gives(Alive<k>) { }

using<k> set.lend() as r {
    relay<k>();                 // error today
    r.len()
}
```

RFC 0030 rejected this on purpose, so that the checker need not follow the
permission through calls. It turns out not to need to.

## Design

### In the source

The block keeps the permission `enter` gives in a place of its own, which
has no name. Passing the permission by value leaves the place empty. While
it is empty, a permission of the type `Held<k>` that a call in the block
gives, and that the source does not name, goes into it.

At every exit of the block (its end, and every `return`, `break`,
`continue` and `?` that leaves it), the inserted `exit` consumes what is in
the place. If the place is empty, it consumes a permission of that type
that a local of the block holds. If there is none, the program is rejected
at that exit, with the call that used the last one up:

```
using<k> set.lend() as r {
    if end<k>() { return 0; }   // error: the exit has no Alive<k>
    ..
}
```

So `relay<k>()` above empties the place and fills it again, and the
programmer writes nothing for it.

**Branches and loops need no rule of their own.** The place is an ordinary
owned place, so `values.open.join` applies: where paths meet, a permission
that is not `Discard` is there on every path or on none. `if again {
relay<k>(); }` is accepted, since the place is full on both paths, though
with different permissions. A permission used up on one path only is the
usual error where the paths meet.

This is more generous than what a function body allows for a permission
it names in `needs`: `try_it && check(own)` stays rejected
(`litmus/perm-record/short-circuit-permission-change.reject.prvb`), because
there the one that comes back has no place to go. Giving unnamed `needs`
entries such a place too is a separate question.

**Several places.** A head of several places has one place for each
component, filled and emptied on its own. When a call gives a permission
and several empty places have its type, which needs `Held` not to mention
the key, the innermost block's is filled first. An inner block can then end
up with the permission of the block around it, after a call that took it
from there. That is sound, since the outer block is rejected at its own
exit (`deed-same-type-outer.reject`). An `exit` itself never takes a
permission from outside its block.

A `ScopeMut` block follows the same rules.

### In the core

A hold records, when it is entered, the implementation's `exit` at the key
that `enter` returned. The hold no longer names a place that must not move:

- `exit(&x, o)`, with `o` an operand passed by value, is the only call of a
  function implementing `exit`. It must be the function, at the key, that
  the hold `x` recorded, and `x` must be entered and not yet exited. The
  type of `o` is then `Held<k>` by the ordinary rule for calls.
- After it, `x` counts as exited. `release x` still requires that.
- Everything else about the permission is what the rules say of any owned
  value of its type: it may be moved, stored, joined and passed on.

### Why it is sound

Three facts carried the old rule, and each still holds.

1. *`exit` runs once on every path.* `release x` requires that `x` was
   exited, `exit` requires that it was not, and no hold is in force at a
   `return`. What `G` records of a hold now says whether it was exited, and
   all of it must agree where paths meet (`core.check.hold.exit`). The
   Lean model and the compiler compare it already; the text did not say so,
   and relied on the pinned place never crossing a jump.
2. *`exit` gets what its contract asks for.* Its `needs(Held<k>)` is
   checked as for any call. `Held` is `Fungible`, so a contract cannot tell
   two permissions of one type apart, and `exit` can rely on nothing beyond
   its type. A scope that must rely on more states it in `Held`'s indices.
3. *The place stays held.* The hold is untouched by what happens to the
   permission: `exit` and `release` end it, and nothing else does.

The key need not be new for this. Two entries of a scope whose key is a
`Nat` may both give `Held<3>`, and each block may pass the other's to its
`exit`: each contract is met by either.

For a lending scope the key is new at each entry and only `enter` gives an
`Alive<k>`, so a block whose `Alive<k>` is gone for good cannot reach an
exit.

## Rules

| Rule | Examples |
|---|---|
| `ops.using.deed` | `litmus/ops-using/deed-through-helper.accept.prvb`, `litmus/ops-using/deed-back-on-each-path.accept.prvb`, `litmus/ops-using/deed-back-in-loop.accept.prvb`, `litmus/ops-using/deed-back-named.accept.prvb`, `litmus/ops-using/deed-back-exclusive.accept.prvb`, `litmus/ops-using/deed-of-one-component.accept.prvb`, `litmus/ops-using/deed-issued-again.accept.prvb`, `litmus/ops-using/deed-gone-at-return.reject.prvb`, `litmus/ops-using/deed-gone-at-break.reject.prvb`, `litmus/ops-using/deed-gone-at-try.reject.prvb`, `litmus/ops-using/deed-gone-on-one-path.reject.prvb`, `litmus/ops-using/deed-of-outer-block.reject.prvb`, `litmus/ops-using/deed-same-type-outer.reject.prvb`, `litmus/ops-using/using-deed-ended.reject.prvb` |
| `core.check.enter.pinned` | `litmus/ops-using/deed-through-helper.accept.prvb`, `litmus/ops-using/deed-in-struct-and-back.accept.prvb`, `litmus/ops-using/deed-hidden-in-struct.reject.prvb` |
| `core.check.enter.tuple` | `litmus/ops-using/deed-of-one-component.accept.prvb` |
| `perm.tuple` | `litmus/ops-using/deed-of-one-component.accept.prvb` |
| `core.ctx.content` | `litmus/ops-using/deed-gone-on-one-path.reject.prvb` |
| `core.check.hold.exit` | `litmus/ops-using/deed-gone-on-one-path.reject.prvb` |
| `core.check.release` | `litmus/ops-using/using-deed-ended.reject.prvb` |
| `core.sound.trusted` | `litmus/ops-using/deed-issued-again.accept.prvb` |
| `elab.hold` | `litmus/ops-using/deed-back-named.accept.prvb`, `litmus/ops-using/deed-gone-at-return.reject.prvb` |

*Rationale for the rows with examples on one side.* `perm.tuple` and
`core.check.enter.tuple` say that the components are separate, and
`core.sound.trusted` what `exit` may rely on: each permits something, and the
rejections are those of `ops.using.deed`. `core.ctx.content`,
`core.check.hold.exit` and `core.check.release` say what a hold records and
requires: each forbids something, and every accepted example meets them.

`core.check.enter.pinned` keeps its name, so that older records still
resolve, though nothing is pinned any more.

One verdict in the source corpus changes. `deed-to-helper.reject` becomes
`deed-through-helper.accept`: the helper gives the permission back.
`deed-hidden-in-struct` and `using-deed-ended` are still rejected, now at the
end of the block, where the `exit` has no permission. Both are rewritten:
they had other errors, which hid the one they are about.

In the core corpus four `scope-pins` cases are about the pinned place. "An
ordinary call moves the pinned place", "the pinned place is moved before the
exit" and "the exit moves another part of the result" are still rejected,
under other rules. "The pinned place is not a part of the result" loses its
meaning and goes. The build adds cases where `exit` is passed another
permission of the type, and where paths disagree on whether a hold was
exited.

## Reworded rules

Their text no longer says "pinned"; their meaning is unchanged.

| Rule |
|---|
| `elab.table` |
| `ops.try.join` |
| `elab.capture.environment` |
| `elab.receiver.exit` |
| `std.iter.needs` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. `Scope` and `ScopeMut` are as RFC 0087 declares them. |
| Contracts, logic and proofs | `exit`'s `needs` is checked as at any call. |
| Ownership and permissions | The block owns `Held<k>` as a function owns what it `needs`. |
| Erasure and runtime behavior | None: permissions are erased, and exits run where they did. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | P0316 is reported at the exit that lacks the permission, naming the use that took the last one. |
| Trust model and Lean model | The core rule loses the record of a pinned place. The model changes first. |

## Alternatives

**Keep the rule.** Each use that needs the permission by value then needs a
trusted function that hides it, which is more to trust than this rule.

**Require the same permission back.** Following one permission through
calls and values would need an identity that `Fungible` types do not have.

**Let the permission be used up and never returned, for scopes that say
so.** Such a scope has nothing to end, so it is not a scope.

## Prior art

RustBelt's lifetime logic gives `[k]_q` as an ordinary resource that a
function may split, pass on and collect again; the lifetime ends only when
the whole token is back. This RFC takes the same view of a block's
permission. Rust itself has no such permission in the surface language.

## Unresolved questions

None for the owner beyond acceptance. The questions settled while writing
are in [the issue](../../issues/using-permission-back.md).

Implementation order: the Lean core rule and its cases, the Rust core with
the differential comparison, then elaboration, which keeps the block's
place as a core local and reports an exit that finds nothing to take.

The examples with `Alive` need the general `using` of RFC 0087 (#307). Those
that implement `Scope` themselves, and name a key that is a `Nat`, need
RFC 0077 as well (#485). The build is stacked on both, and runs them all.
