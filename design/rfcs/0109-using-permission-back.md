# RFC 0109: A `using` block may use up the permission it holds, if it holds one again at every exit

- **Status:** draft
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
using block as p {              // owns Fresh<a, N, ALIGN, STACK>
    arena.adopt(p);             // uses Fresh up: the memory is the arena's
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
    relay();                    // error today
    r.len()
}
```

RFC 0030 rejected this on purpose, so that the checker need not follow the
permission through calls. It turns out not to need to.

## Design

### In the source

The permission `enter` gives is owned by the block, like a permission a
function receives through `needs`. The block may lend it, pass it by value,
put it in a value, or take it apart where its type allows.

At every exit of the block (its end, and every `return`, `break`,
`continue` and `?` that leaves it), the inserted `exit` takes one
permission of the type `Held<k>`, with this block's key `k`. It is one the
block itself holds: the one `enter` gave, or one received since in the
block's body. A permission held from outside the block is never taken for
it. If the block holds none there, the program is rejected at that exit,
with the call that used the last one up:

```
using<k> set.lend() as r {
    end<k>();                   // uses it up
    if set.is_empty() { return 0; }   // error: the exit has no Alive<k>
    ..
}
```

If the block holds several of the type, any may be taken, since they cannot
be told apart: `Held` is `Fungible` for every scope (`ops.using`).

At a place where paths meet, the usual rule for owned permissions applies:
the block holds a `Held<k>` afterwards if every path that arrives does,
whichever each of them holds. The same is true at the head of a loop. A path
that arrives without one is an error only if the block needs it later, which
it does, since every way out of the block passes an exit.

For a head of several places the permission is a tuple with one component
for each. The components are separate permissions: one may be used up and
received again while the others stay, and each component's `exit` takes one
of its own type.

A `ScopeMut` block follows the same rule.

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
   `return` (`core.check.hold.exit`). None of these mention where the
   permission is.
2. *`exit` gets what its contract asks for.* Its `needs(Held<k>)` is
   checked as for any call. `Held` is `Fungible`, so a contract cannot tell
   two permissions of one type apart, and `exit` can rely on nothing beyond
   its type. A scope that must rely on more states it in `Held`'s indices.
3. *The place stays held.* The hold is untouched by what happens to the
   permission: `exit` and `release` end it, and nothing else does.

The key need not be new for this. Two entries of a scope whose key is a
`Nat` may both give `Held<3>`, and each block may end up passing the other's
to its `exit`. Each contract is met by either, and as many permissions are
taken as were given.

A permission that leaves the block in a value takes nothing with it: the
block then cannot reach an exit, so the program is rejected. A lending
scope's `Alive<k>` in particular cannot outlive the hold it stands for.

## Rules

| Rule | Examples |
|---|---|
| `ops.using.deed` | `litmus/ops-using/deed-through-helper.accept.prvb`, `litmus/ops-using/deed-back-on-each-path.accept.prvb`, `litmus/ops-using/deed-back-in-loop.accept.prvb`, `litmus/ops-using/deed-of-one-component.accept.prvb`, `litmus/ops-using/deed-issued-again.accept.prvb`, `litmus/ops-using/deed-gone-at-return.reject.prvb`, `litmus/ops-using/deed-gone-at-try.reject.prvb`, `litmus/ops-using/deed-gone-on-one-path.reject.prvb`, `litmus/ops-using/deed-of-outer-block.reject.prvb`, `litmus/ops-using/using-deed-ended.reject.prvb` |
| `core.check.enter.pinned` | `litmus/ops-using/deed-through-helper.accept.prvb`, `litmus/ops-using/deed-in-struct-and-back.accept.prvb`, `litmus/ops-using/deed-hidden-in-struct.reject.prvb` |

`core.check.enter.pinned` keeps its name, so that older records still
resolve, though nothing is pinned any more.

One verdict changes. `deed-to-helper.reject` becomes
`deed-through-helper.accept`: the helper gives the permission back.
`deed-hidden-in-struct` and `using-deed-ended` are still rejected, now at the
end of the block, where the `exit` has no permission, and not at the
statement that moves it.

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
the differential comparison, then elaboration, which picks the permission at
each exit and reports a path that lacks one. The examples above are run then.
