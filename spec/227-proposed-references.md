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

- a reference in a parameter that is written without a lifetime, and each `'_` there, has
  a lifetime of its own;
- a reference inside another type of the result, or a `'_` there, has the lifetime of
  `self` if `self` is a parameter taken by reference, and otherwise the only lifetime in
  the parameters. If there isn't exactly one, it is an error. This doesn't concern a result
  that is itself `&T`, `&mut T` or a tuple of these, which needs no lifetime;
- a type with lifetime parameters is never written without them. `Parser<'_>` is
  allowed, and `Parser` alone is an error.

A struct, enum or type alias names each of its lifetimes. In a type written in a body, a lifetime that is
left out, or written `'_`, is the one that typing finds.

r[refs.direct]
A reference in a signature is direct if it is the whole type of a parameter, or a place in the
result ([fn.accessor.mixed](135-proposed-contracts-as-parameters.md) says which those are), and its
lifetime occurs only in such references. Every other occurrence makes all references with that
lifetime stored: as an argument of a type or of a trait, in `Self`, in a bound or a `where` clause, in a
contract, or behind another reference, as the `&'a u32` in `&mut &'a u32`. In an implementation of a
trait, the trait's declaration decides, so a parameter declared as `x: T` is stored where `T` is a
reference.

For a signature that comes from Rust, lifetimes that a bound such as `'a: 'b` relates count as
one here.

A function with a direct result is an accessor, as
[fn.accessor](04-functions.md) and [fn.accessor.origin](04-functions.md) say, whether or not its
lifetimes are written.

`let x = &p;` and `let x = &mut p;` name a place, as
[values.alias](03-values-and-places.md) says, and so do the names in a pattern under `match &p`
or `match &mut p`.

Any other `&p` or `&mut p` whose value is wanted is stored: in a field, an element, a
tuple, the argument of a stored or by-value parameter, a returned value, or the value
of a `let mut` or of an assignment to a stored reference. Where `x` is a direct reference, `&x`
is a borrow of the place it stands for, and `x` alone is the value there
([values.modes.bare](03-values-and-places.md)). Where `x` is a stored one, `x` is the reference.

A method call whose `self` is a stored reference takes `x` as if `&x` or `&mut x` had been
written. If `x` is itself a stored reference, it takes `&x.*` or `&mut x.*` ([refs.part]).

r[refs.write]
Through a direct `&mut`, `x = e` writes the place. Through a stored one, `r.* = e`
writes the referent, and `r = e` replaces the reference. Both need `r` to be declared `mut`, as a
`RefMut` does today.

r[refs.alive]
A function or an inherent method that has a lifetime `'a` in its signature, or in the
header of its implementation, for a stored reference or for a type's parameter, borrows
`&Alive<'a>`. Its `needs` block doesn't list it. It is part of the contract, so an interface shows
it and a caller must have it.

A method that a trait declares borrows it for the lifetimes in the signature there, by the same rule. That is
part of the trait's contract ([gen.trait.contract](07-generics.md)). An implementation adds nothing
for the lifetimes in its header. A trait whose methods may read through a reference in `Self` has an associated type
for what they need, and the implementation says `type Needs = Alive<'a>;`.

A closure with an entry for a value whose type names `'a` has `&Alive<'a>` in its `needs`
block ([fn.closure.needs](133-proposed-closure-needs.md)), without listing it. Whoever calls the closure lends
the permission. It isn't captured, so such a closure can be kept wherever the value could be.

## Where a borrow ends

r[refs.end]
A stored reference's borrow lasts until the last use of its lifetime
([refs.use]), on each path through the function:

- if a branch of an `if` or `match` uses it and nothing after does, it ends in that branch
  after the last use there, and at the start of each branch without a use;
- if a loop uses it and the borrow was made outside, it ends after the loop, on every
  way out of it;
- `return`, `break`, `continue` and `?` that leave its extent end it.

A direct reference made by `let` or by a pattern ends in the same way. While a borrow lasts, the place
is protected as [values.alias.exclusive](03-values-and-places.md) says. A fact about the
place that holds when the borrow ends stays known afterwards.

r[refs.use]
A use of a lifetime is a use of a local whose type names it, in runtime code, in a
proof or in a contract, and a use of a name for a place reached through such a local. The
end of a local or of a temporary is a use as well if letting the value go needs a permission of that lifetime:
if `Needs` or `NeedsMut` of its type's `Drop` names it
([values.drop.contract](49-proposed-drop-contracts.md)).

r[refs.share]
Typing makes two lifetimes in a function's body one wherever two types must be equal:
at a call, an assignment, or the results of two branches. Borrows with one lifetime
form a group. The lifetime begins in the innermost block that has all of the group's
borrows and all locals whose types name it, before the first of these borrows and locals. A
lifetime that only locals name, as for a `None` that is never replaced, begins in the same way. Every
borrow of the group lasts until the group's last use.

A lifetime parameter of the function never forms a group with a borrow made in the
body. This is an error, which names the reference that [refs.shorter] could shorten.

r[refs.early]
Suppose a borrow is made in a loop, and its group's lifetime begins outside of the loop. Or it is
made in a branch, the lifetime begins outside of the `if` or `match`, and it is used after it. Then the
borrow starts earlier, at the outermost such loop, `if` or `match`: immediately before a loop, and after the
condition of an `if` or the scrutinee of a `match` has been evaluated. The condition of a `while` belongs to its body, and what a
`for` goes over doesn't.

What is borrowed there is the longest beginning of the place that consists of a local and its
fields. For a place reached through a stored reference `r`, it is that of `r.*` and its fields. If two such borrows of one group start at the same point and their beginnings overlap, there is
one borrow for both, of the shorter beginning. It is exclusive if either is. The references
that the program asks for are made from it where the program says, as [refs.part] says. So two
exclusive ones can be made in two branches, and not one after the other or on two passes of a loop.
If the way to the place has an accessor call that [refs.part] doesn't allow, such as one that borrows two
places, the program is refused.

The place is protected from the earlier start. It must be whole there.

r[refs.part]
Let `p` be a place reached through stored references, and `r` the last of them on the way. A
stored `&p` or `&mut p` has the lifetime of `r` and is made from `r`
([life.project](10-lifetimes.md)). It is not a new borrow. A `&mut p` needs `r` to be exclusive, and
moves `r`, which can't be used again. If `r` is exclusive, a stored `&p` moves it too. An exclusive `r`
that is itself behind a reference can't be moved, and needs [refs.shorter].

An accessor call on the way from `r` to `p` must borrow only what is reached through `r`, and
need no permission. Otherwise the program is refused, and [refs.shorter] is the way to write it.
`split_mut` ([life.split](10-lifetimes.md)) stays the way to make two exclusive references with
the lifetime of `r`.

r[refs.shorter]
`&'_ p` and `&'_ mut p` are borrows with a new lifetime, also where `p` is reached through a
stored reference `r`. While such a borrow lasts, `r` is in use. If `r` is exclusive, only places apart from
`p` can be reached through it otherwise, and `r` can't be moved. No other expression gives a stored reference a different
lifetime.

## The core

r[core.check.join.release]
A hold in force at a `join` statement may be released on the paths to the join point. If there is at
least one jump to the join point and every one released the hold, it isn't in force in what
follows the join. If only some did, the program is refused. A join point without jumps is checked
as today.

The hold's scope must have been exited on each path that released it
([core.check.enter.pinned](13-core.md)). A hold of an accessor call is released as one, with every place that its
arguments borrowed. A place that such a hold protected, and whose content isn't the same at every
jump as at the `join` statement, is listed at the join. If it isn't, it is unavailable after the join where
[core.check.join](13-core.md) allows that, and otherwise the program is refused. Nothing that was
known of the old content is known of the new one.

A loop is unchanged: a hold in force on entry is in force at every `continue` and `break`.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `values.second-class`, `values.second-class.consequence`, `values.modes.syntax`, `values.alias.not-value` (chapter 3) | They describe direct references. A stored one is a value, and `&T` is also a type. |
| `values.alias`, `values.alias.meaning`, `values.alias.extent`, `values.alias.whole` (chapter 3) | An alias ends after its last use, not at the end of its block. Its place is whole there. |
| `values.match.modes` (chapter 3) | A binding under `&` or `&mut` ends after its last use, not at the end of the arm. |
| `values.match.assign` (chapter 3) | A named pattern borrow doesn't last for the whole arm. The scrutinee may be assigned after its last use. |
| `overview` notation (chapter 1) | The three modes stay. A borrow can be stored. |
| `types.param.logical` (chapter 2) | A lifetime may also be written `'a`. |
| `life.types`, `life.alive-explicit` (chapter 10) | `Ref` and `RefMut` are the types of `refs.type`. `&Alive` is implied by `refs.alive`, except for the lifetimes in the header of a trait's implementation. |
| `ops.receiver.only` (chapter 92) | Reversed for borrows: an argument, a field, a capture or a receiver may lend, by `&` or by a stored `self`. It stays for every other scope. |
| `fn.capture.all` (chapter 123), `fn.closure.needs` (chapter 133) | The `needs` block of a closure has `&Alive` for the lifetimes in the types of its entries, without listing it. |
| `ops.using.period.only`, `life.block` (chapter 145) | A borrow makes a lifetime too. `lend` and `lend_mut` go once `std` doesn't use them. `using` stays for every other scope. |
| `ops.deref.std` (chapter 148) | The rows of `Ref` and `RefMut` become those of `&'a T` and `&'a mut T`, which are built in. |
| `core.syntax.none` (chapter 13) | No change: the core has no references. |
| `core.check.alias` (chapter 13), `elab.accessor-extent` (chapter 14) | The hold of an alias ends where `refs.end` says. |
| `core.check.hold.exit`, `core.check.join` (chapter 13) | Extended by `core.check.join.release`. |
| `values.exclusive.extent` as in RFC 0224 | A borrow made by an argument starts when the call is entered, for stored references too, unless `refs.early` starts it before. |
| `mixed.references` as in RFC 0226 | `Ref<k, T>` becomes `&'a T`, and a signature is written as in Rust. `refs.direct` says which references are stored. |

These decided examples are refused today and would be accepted, because an alias or a pattern's name would end after
its last use. They keep their outcome until the owner decides. There may be others, since no compiler ends plain
aliases early yet:

- `litmus/type-numeric/match-replace.reject.prvb`
- `litmus/values-match/borrowed-binding-holds-place.reject.prvb`
- `litmus/values-match/indexed-match-borrows-variant-3.reject.prvb`
- `litmus/values-alias/alias-root-read-in-proof.reject.prvb`
- `litmus/values-hold/nested-alias-outer-used.reject.prvb`
- `litmus/fn-accessor/alias-lasts-at-an-overlapping-result.reject.prvb`
