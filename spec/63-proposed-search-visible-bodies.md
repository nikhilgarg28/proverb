# 63. Proposed: which logic bodies proof search sees (RFC 0063)

**Every rule in this chapter is from
[RFC 0063](../design/rfcs/0063-search-visible-bodies.md), which the owner accepted
on 2026-12-12. None is on main yet.** When they are, the new rules join chapters 5
and 6, and the amendments at the end are made.

r[logic.fn.recursive]
A logic fn is *recursive* when its body calls it, or when it declares
`#[decreases]`. In an implementation's member, a call of the trait's member at
the implementation's own type is a call of itself. A logic fn that calls a
recursive one is not recursive for that reason.

r[logic.fn.open]
`open` before `logic fn` is part of the fn's signature. It says that its callers
may rely on its body. The body may then be opened by `unfold!` and is seen by proof
search (`logic.search.bodies`) wherever the fn can be named, in other packages too.

- It may be written on a free logic fn, on a logic fn of an `impl` with no trait,
  and on a trait's logic member, with or without a default body.
- The trait decides it for its member: an implementation's member is `open`
  exactly when the trait's is. A difference either way is an error at the
  implementation's member (P0258).
- It is an error (P0283) on a recursive fn, and on one without a body, unless that
  is a trait's member.

An open member's body is one implementation's, so it is known only where the
implementation is (`logic.unfold.generic`). Through a type parameter the member
stays closed, and generic code uses the trait's contracts. That holds for the
member's default body too. An implementation that inherits an open default has it as its own body.

Changing the body of an open fn, or removing `open`, changes the interface of the fn for
every user, as changing its result type does.

```proverb
use std::logical::ModelOf;
trait Store { open logic fn spec(s: ModelOf<Self>) -> Nat; }
struct Cell { v: u32 }
impl Store for Cell { open logic fn spec(s: ModelOf<Self>) -> Nat { s.v } }
logic fn cell(c: ModelOf<Cell>) -> @(Cell::spec(c) === c.v) { _ }
```

r[logic.fn.open.privacy]
The body of an open fn names only declarations and fields that can be named
wherever the fn can (`mod.vis.signature`). Another name is an error at the fn
(P0257). Otherwise an error message or a proof elsewhere would show a name that its
reader cannot use.

r[logic.search.bodies]
Proof search sees the body of a logic fn that is open, and of no other: one that is
not open is closed to search in its own module as well, and only a written
`unfold!` opens it.

Where a goal or a fact calls an open fn, search reads the call as the body at the
call's arguments, and does so again for the open calls in that body. This ends,
since no open fn is recursive. It holds for each step of a hole, `linear`
included, and where a proof of `P` stands where `Q` is expected. At most 256
calls are opened for one goal. With more, search leaves all of them closed.

The kernel is not concerned: to it every definition is transparent, so it accepts
the proof found without a new step.

```proverb
open logic fn small(n: Nat) -> Prop { n < 100 }
open logic fn both(n: Nat, m: Nat) -> Prop { small(n) && small(m) }
fn first(n: u32, m: u32) needs(@(both(n, m))) { prove!(n < 100); }
```

r[ops.index.bound]
`Index::in_bounds` is open. For `v[i]`, `&v[i]`, `&mut v[i]` and `v[i] = e`, the
compiler looks for a proof of `in_bounds(v, i)` as for any `needs`. If there is none,
and `v` was last changed by a write through `IndexMut`, it uses what `index_mut`
promises about every other index: with `k` the index written and `before` what
`v` was before that write, `in_bounds(v, i)` holds when `i === k`, and otherwise when
`in_bounds(before, i)` does. That is asked in the same way, for up to 64
writes back. A write to an index therefore never makes the program prove
again that another index is in bounds, for every type with an `IndexMut`.

```proverb
use std::alloc::Allocator;
use std::logical::length;
use std::perm::Heap;
use std::vec::Vec;
fn write<A: ?Discard + Allocator>(v: &mut Vec<u32, A>, i: usize, j: usize)
    needs(&Heap, @(i < length(model!(v))), @(j < length(model!(v))))
{
    v[i] = 1;
    v[j] = 2;
}
```

## Amended rules

`logic.fn.opaque`: "A source logic fn is opaque at calls" becomes "A source logic fn
that is not `open` (`logic.fn.open`) is opaque at calls".

`logic.hole.fact`: "Reading a fact this way never opens a definition" becomes
"Reading a fact this way opens no definition but an open fn's
(`logic.search.bodies`)".

`logic.unfold.helpers` gains: "An open fn may be opened wherever it can be named."
"Publication exposes a function's signature, not permission to open its body" gains
", unless the function is open".

`logic.unfold.lookup` gains: "An open member may be opened wherever its implementation
is known and supplies it."

`logic.unfold.scope`: "a goal is proved through a body only where `unfold!` names it"
gains "or the fn is open (`logic.search.bodies`)".

`logic.unfold.open`: "opens or folds an application that no written `unfold!` names"
gains ", unless its fn is open".

`logic.unfold.dependencies` gains: "The body of an open fn is part of its interface
and fingerprint." "no opening authorizes importing an external compilation unit's
bodies for checking" gains ", except those of its open fns".

`gen.trait.default.contract`: "Inherited defaults stay opaque" gains ", unless the member
is open".

`mod.vis.signature`: "Publishing a logical function's declaration does not expose its
body" gains ", unless it is open".

`syntax.fn`: `logic` becomes `` `open`? `logic` ``.

`syntax.lex.contextual` gains `open`, a name except directly before `logic`.
