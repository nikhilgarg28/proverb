# 227. Proposed: references with lifetimes (RFC 0227)

**Every rule in this chapter is proposed by
[RFC 0227](../design/rfcs/0227-references-with-lifetimes.md), a draft. None binds until the
owner accepts it.** The choices still open are on
[references-with-lifetimes](../issues/references-with-lifetimes.md).

A **borrow** is one evaluation of `&p` or `&mut p`. A **direct** reference is a
parameter, a result or a name that stands for a place, as in chapters 3 and 4. A
**stored** reference is a value: it has a type, and can be kept where any value can.

## Types

r[refs.type]
`&'a T` and `&'a mut T` are types. `'a` is a logical variable of type `Lifetime`. The
type `&'a T` is `Copy`, and `&'a mut T` isn't. They take the place of `Ref<a, T>` and
`RefMut<a, T>` of chapter 10, with the same models, the same representation and the
same trusted rules. `r.*` is the referent ([ops.deref.explicit](148-proposed-deref.md)).

r[refs.lifetime]
A lifetime is written `'` and a name directly after it, with no `'` directly after
the name. A generic parameter list may declare lifetimes, before its other
parameters: `struct Parser<'a> { .. }`. In a signature,

- a reference written without a lifetime, and each `'_`, has a lifetime of its own in
  a parameter;
- in a result it has the lifetime of `self` if `self` is a parameter taken by
  reference, and otherwise the only lifetime in the parameters. If there isn't
  exactly one, it is an error;
- a type with lifetime parameters is never written without them. `Parser<'_>` is
  allowed, and `Parser` alone is an error.

A struct, enum or type alias names each of its lifetimes.

r[refs.direct]
In a signature, a parameter whose type is a reference is direct if its lifetime
occurs nowhere else in the signature, or only as that of one result `&T` or `&mut T`
and in no other parameter. That result is then direct too, and the function is an
accessor ([fn.accessor](04-functions.md)). Every other reference in a signature is
stored. `let x = &p;` and `let x = &mut p;` name a place, as
[values.alias](03-values-and-places.md) says.

Any other `&p` or `&mut p` whose value is wanted is stored: in a field, an element, a
tuple, the argument of a stored or by-value parameter, a returned value, or the value
of a `let mut` or of an assignment to a stored reference. A direct reference used in
such a position lends the place it stands for.

r[refs.write]
Through a direct `&mut`, `x = e` writes the place. Through a stored one, `r.* = e`
writes the referent, and `r = e` replaces the reference.

r[refs.alive]
A function that has a lifetime `'a` in its signature, or in the header of its
implementation, for a stored reference or for a type's parameter, borrows `&Alive<'a>`.
Its `needs` block doesn't list it. The same holds for a closure that captures a value
whose type names `'a`.

## Where a borrow ends

r[refs.end]
A stored reference's borrow lasts until the last use of its lifetime
([refs.use]), on each path through the function:

- if a branch of an `if` or `match` uses it and nothing after does, it ends in that branch
  after the last use there, and at the start of each branch without a use;
- if a loop uses it and the borrow was made outside, it ends after the loop, on every
  way out of it;
- `return`, `break`, `continue` and `?` that leave its extent end it.

A direct reference made by `let` ends in the same way. While a borrow lasts, the place
is protected as [values.alias.exclusive](03-values-and-places.md) says. A fact about the
place that holds when the borrow ends stays known afterwards.

r[refs.use]
A use of a lifetime is a use of a local whose type names it, in runtime code, in a
proof or in a contract, and a use of a name for a place reached through such a local. The
end of a local's scope is a use as well if its type names the lifetime and has a `Drop`
that may reach the borrow: a `Drop` implementation of a type with that lifetime
as a parameter, or a generic one instantiated with such a type. The types of `std` whose
`Drop` only drops their elements are exempt when their elements are.

r[refs.share]
Typing makes two lifetimes in a function's body one wherever two types must be equal:
at a call, an assignment, or the results of two branches. Borrows with one lifetime
form a group. The lifetime begins in the innermost block that has all of the group's
borrows and all locals whose types name it, before the first of them. Every borrow of the group
lasts until the group's last use.

A lifetime parameter of the function never forms a group with a borrow made in the
body. This is an error, which names the reference that [refs.shorter] could shorten.

r[refs.early]
If a borrow is made in a branch or in a loop, and its group's block is outside of that
branch or loop, and the lifetime is used after the branch or loop or on a later pass of
the loop, the borrow starts earlier: immediately before the outermost `if`, `match` or
loop for which this is so. What is borrowed there is the longest beginning of the place
that consists of a local and its fields. The reference to the rest of the place is made
where the program says, from that first one, as [refs.part] says.

The place is protected from the earlier start. It must be whole there.

r[refs.part]
Let `p` be a place reached through stored references, and `r` the last of them on the way. A
stored `&p` or `&mut p` has the lifetime of `r` and is made from `r`
([life.project](10-lifetimes.md)). It is not a new borrow. A `&mut p` needs `r` to be exclusive, and
moves `r`, which can't be used again. If `r` is exclusive, a stored `&p` moves it too. An exclusive `r`
that is itself behind a reference can't be moved, and needs [refs.shorter].

r[refs.shorter]
`&'_ p` and `&'_ mut p` are borrows with a new lifetime, also where `p` is reached through a
stored reference `r`. While such a borrow lasts, `r` is in use, and an exclusive `r` can't be
used otherwise. No other expression gives a stored reference a different lifetime.

## The core

r[core.check.join.release]
A hold in force at a `join` statement may be released on the paths to the join point. If
every jump to the join point released it, it isn't in force in what follows the join, and
the released place is as the jumps left it. If only some did, the program is refused.
The hold's scope must have been exited on each path that released it
([core.check.enter.pinned](13-core.md)). A loop is unchanged: a hold in force on entry is
in force at every `continue` and `break`.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `values.second-class`, `values.second-class.consequence` (chapter 3) | They describe direct references. A stored one is a value. |
| `values.alias.extent` (chapter 3) | An alias ends after its last use, not at the end of its block. |
| `overview` notation (chapter 1) | The three modes stay. A borrow can be stored. |
| `types.param.logical` (chapter 2) | A lifetime may also be written `'a`. |
| `life.types`, `life.alive-explicit` (chapter 10) | `Ref` and `RefMut` are the types of `refs.type`. `&Alive` is implied by `refs.alive`. |
| `life.block` (chapter 145) | A borrow makes a lifetime. `lend` and `lend_mut` go once `std` doesn't use them. `using` stays for every other scope. |
| `core.syntax.none` (chapter 13) | No change: the core has no references. |
| `core.check.hold.exit`, `core.check.join` (chapter 13) | Extended by `core.check.join.release`. |
| `values.exclusive.extent` as in RFC 0224 | A borrow made by an argument starts when the call is entered, for stored references too, unless `refs.early` starts it before. |
| `mixed.references` as in RFC 0226 | `Ref<k, T>` becomes `&'a T`, and a signature is written as in Rust. |
