# 227. Proposed: references with lifetimes (RFC 0227)

**Every rule in this chapter is proposed by
[RFC 0227](../design/rfcs/0227-references-with-lifetimes.md), a draft. None binds until the
owner accepts it.** The choices still open are on
[references-with-lifetimes](../issues/references-with-lifetimes.md).

A **borrow** is one evaluation of `&p` or `&mut p`. Its value is a **reference**.

## Types and values

r[refs.type]
`&'a T` and `&'a mut T` are types, and there is no other kind of reference. `'a` is a logical
variable of type `Lifetime`. `&'a T` is `Copy`, and `&'a mut T` isn't. They take the place of
`Ref<a, T>` and `RefMut<a, T>` of chapter 10, which are no longer public, and of the modes `&` and
`&mut` of a parameter or a result. A reference can stand wherever a value can: in a field, a tuple, a
type argument, a parameter or a result.

r[refs.value]
A name of type `&'a T` or `&'a mut T` is the reference, also where `let r = &p;`, a parameter or a pattern
under `match &p` made it. `r.*` is the referent ([ops.deref.explicit](148-proposed-deref.md)), and a dot or
an index goes through the reference by itself. Through a `&mut`, `r.* = e` writes the referent, and `r = e`
replaces the reference. Only the second needs `r` to be declared `mut`.

In a contract, a proof or other logical code, a reference stands for its model. That of a `&'a T` is its
referent's model. That of a `&'a mut T` is the model of what the referent holds at that point, so it changes with each
write through the reference. In a `gives` block, a parameter's name is its value at entry, as
[fn.contract.final](04-functions.md) says. So contracts are written as today:
`fn bump(n: &mut u32) gives(@(final!(n) === n + 1))`.

r[refs.lifetime]
A lifetime is written `'` and a name directly after it, with no `'` directly after
the name. A generic parameter list may declare lifetimes, before its other
parameters: `struct Parser<'a> { .. }`. In the signature of a function,

- a reference in a parameter that is written without a lifetime, and each `'_` there, has
  a lifetime of its own;
- a reference in the result that is written without one, and each `'_` there, has the lifetime of
  `self` if `self` is a parameter taken by reference, and otherwise the only lifetime in
  the parameters. If there isn't exactly one, it is an error;
- a type with lifetime parameters is never written without them. `Parser<'_>` is
  allowed, and `Parser` alone is an error.

A closure type, a function pointer type and the `Trait(A) -> R` form of a bound are signatures of their own by these rules.
`for<'a>` before such a type declares a lifetime that each call chooses.
A struct, enum or type alias names each of its lifetimes. In a type written in a body, a lifetime that is
left out, or written `'_`, is the one that typing finds.

## The permission to read

r[refs.alive]
A function or an inherent method borrows `&Alive<'a>` for each lifetime `'a` in its signature or in
the header of its implementation. Its `needs` block doesn't list it. It is part of the contract, so an interface shows
it and a caller must have it. In a program's own text `Alive` isn't written for a reference.

r[refs.alive.trait]
Each trait has one more associated type, which no program names: `Live`, a `Fungible` type.

- An implementation's `Live` is the tuple of `Alive<'a>` for each lifetime in its header, and of the `Live` of
  each bound on its type parameters. It is `()` if there are none.
- Each method of the trait borrows `&Live`. That is part of the trait's contract.
- A function or an implementation with a bound `T: Trait` borrows `&<T as Trait>::Live`, as it does `&Alive` for a lifetime.
- `T: Closed` says that every `Live` of `T` is `()`.
- The type of a trait value that holds a reference is `dyn Trait + 'a`, and its `Live` is `Alive<'a>`. A value can become
  one if every lifetime in its type is `'a`.

What a trait's methods need beyond this, such as a lock's permission, is still declared, as `type Needs`.

r[refs.closure]
`[&x]` and `[&mut x]` in a closure's list are borrows, and the closure owns the reference. The lifetime is part of
the closure's type. So a closure that borrows can be kept, returned and moved as any value of a type with that lifetime,
and [refs.end] says how long `x` is borrowed. The list is still written in full
([fn.capture.all](123-proposed-closure-lists.md)). Inside, `x` is the reference.

A lifetime in the type of a closure's parameter is chosen by each call and is no part of the closure's type, unless it
is one that is in scope where the closure is written.

A closure implements its trait with the `Live` of [refs.alive.trait], for the lifetimes in the types of its entries.
Its `needs` block doesn't list it. A parameter of a closure type `|A| -> R` may be given any
closure; the function that receives it borrows the closure's `Live`.

r[refs.fn-pointer]
A function pointer type may have references in its parameters and its result. A lifetime that is left out, or declared with
`for<'a>`, is chosen by each call. Any other is one that is in scope. A call borrows `&Alive` for
each lifetime in the type. A function gives its address for such a type if its own signature has
at least these lifetimes open. [fn.pointer.from](04-functions.md) stays as it is otherwise: a `needs` block that
lists something still rules a pointer out.

## Where a borrow ends

r[refs.end]
A borrow lasts until the last use of its lifetime ([refs.use]), on each path through the function:

- if a branch of an `if` or `match` uses it and nothing after does, it ends in that branch
  after the last use there, and at the start of each branch without a use;
- if a loop uses it and the borrow was made outside, it ends after the loop, on every
  way out of it;
- `return`, `break`, `continue` and `?` that leave its extent end it.

While a borrow lasts, the place
is protected as [values.alias.exclusive](03-values-and-places.md) says. A fact about the
place that holds when the borrow ends stays known afterwards.

r[refs.use]
A use of a lifetime is a use of a local whose type names it, in runtime code, in a
proof or in a contract, and a use of a name for a place reached through such a local. The
end of a local or of a temporary is a use as well if letting the value go runs a `Drop` whose implementation has that lifetime in its
header, since its `Live` has the permission ([refs.alive.trait]). A type without a `Drop` in any part keeps nothing going.

r[refs.share]
Typing makes two lifetimes in a function's body one wherever two types must be equal:
at a call, an assignment, or the results of two branches. Borrows with one lifetime
form a group. The lifetime begins in the innermost block that has all of the group's
borrows and all locals whose types name it, before the first of these borrows and locals. A
lifetime that only locals name, as for a `None` that is never replaced, begins in the same way. Every
borrow of the group lasts until the group's last use.

A lifetime parameter of the function never forms a group with a borrow made in the
body. Where typing would ask for that, [refs.shorter] applies, and otherwise it is an error.

r[refs.early]
Suppose a borrow is made in a loop, and its group's lifetime begins outside of the loop. Or it is
made in a branch, the lifetime begins outside of the `if` or `match`, and it is used after it. Then the
borrow starts earlier, at the outermost such loop, `if` or `match`: immediately before a loop, and after the
condition of an `if` or the scrutinee of a `match` has been evaluated. The condition of a `while` belongs to its body, and what a
`for` goes over doesn't.

What is borrowed there is the longest beginning of the place that consists of a local and its
fields. For a place reached through a reference `r`, it is that of `r.*` and its fields. If two such borrows of one group start at the same point and their beginnings overlap, there is
one borrow for both, of the shorter beginning. It is exclusive if either is. The references
that the program asks for are made from it where the program says, as [refs.part] says. So two
exclusive ones can be made in two branches, and not one after the other or on two passes of a loop.
If the way to the place has an accessor call that [refs.part] doesn't allow, such as one that borrows two
places, the program is refused.

The place is protected from the earlier start. It must be whole there.

r[refs.shorter]
The lifetime of a borrow `&p` or `&mut p` is a new one, also where `p` is reached through a reference `r`. While
such a borrow lasts, `r` is in use, and if `r` is exclusive, only places apart from `p` can be reached through it.

An exclusive reference that is given as an argument, a field or an element is borrowed again: `r` there stands for `&mut r.*`. A `let`, an assignment and
`return` move it.

Typing may make one lifetime of a parameter's `'a`, or one that is in scope for the whole body, and the lifetime of a borrow made in the body, because a
shared reference `r` with `'a` is used there. Then that use of `r` gets a new lifetime that ends before `'a` does. This is done after
typing has found which lifetimes are equal, so it doesn't depend on the order in which a body is checked.

Only the reference itself is shortened. A value that contains it, such as a `Vec<&'a T>`, keeps its type.

r[refs.part]
Suppose `p` is reached through `r`, the last reference on the way, and typing makes the lifetime of `&p` or `&mut p` one with
that of `r`, as where the borrow is returned. Then it is a part of `r` and no new borrow ([life.project](10-lifetimes.md)). If
`r` is exclusive, what was reached through it at `p` is used up. Other fields can still be reached, and be parts too, where the
fields' names show that they are apart ([life.split](10-lifetimes.md)).

An accessor call on the way from `r` to `p` must borrow only what is reached through `r`. If `r` is itself behind an exclusive reference, a part
of it can't be exclusive with the lifetime of `r`.

## What proofs know

r[refs.final]
`final!(r)` of an exclusive reference `r` is what its referent holds when the borrow ends. It is written only in a `gives`
block, for a parameter or for a reference in the result, and in a proof that the function returns.

- If the reference is given up before the function returns, `final!(r)` is known at the return, as today.
- If the result has references that are parts of `r`, the block may relate `final!(r)` to theirs. The caller learns
  what this says of `final!(r)` when it knows the others.

When a borrow of a place ends, the place holds what the reference had when it was given up, if the function can see
that: the reference was in a local, or in a field, a variant or a tuple that was taken apart by name. For a reference that went into a collection, or to a function
whose contract doesn't say, nothing is known of the place.

Before the borrow ends there is no term for its final value. A program can't bind, store or pass one, and no
proposition states it. In the core it is an index of a permission, which comes to exist when the reference is given up
(`refs.final.rules`).

r[refs.final.rules]
`std::lifetime` has these in place of the rule *Final value* ([life.rules](10-lifetimes.md)). A borrow has a logical
identity `b`, which its reference keeps when it is moved or written through.

| Rule | Statement |
|---|---|
| Give up | A `&'a mut T` of the borrow `b` is consumed and gives `Last<b, v>`, where `v` is what the referent holds then |
| Give back | The end of the block that holds the place gives `Left<b, w>`, where `w` is what the place holds then |
| Agree | `Last<b, v>` and `Left<b, w>` give `@(v === w)` |
| Take a part | A `&'a mut T` of the borrow `b` that becomes a part with the borrow `c` gives a permission that turns `Last<c, u>` into `Last<b, v>`, where `v` is the old value with the part replaced by `u` |
| Shorten | A `&'a T`, with `&'a`'s `Alive` lent for `'b`, gives a `&'b T` with the same model |

`Last` and `Left` are `Phantom` permissions that only these rules make. They aren't propositions, and no proposition says that
one exists.

## How a signature is compiled

r[refs.lower]
A parameter that is a reference as a whole may be compiled to a place that the call holds, as the mode `&` or `&mut` of
[core.check.call](13-core.md), and a result to an accessor's place. A signature decides this by itself. It is done for a lifetime that
occurs only as that of whole parameters, and of the result or of the parts of a tuple that is the result, and in no bound, contract entry other than a proposition, or other type. If a result has the
lifetime, all references in the parameters must have it. In an implementation of a trait, the trait's declaration decides.

This changes no program's meaning, which programs are accepted, or what a proof knows. An interface records it.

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

r[core.check.fn-address.lifetime]
A function pointer type may bind lifetimes: `fn<k1, .., km>(M1 T1, .., Mn Tn) -> R`. `fn g<..>` has such a type
if `g`'s only open parameters are those lifetimes, and its `needs` block consists of `&Alive<ki>`, one for each, and of `&Alive` of
lifetimes in scope, which the type lists. A call through the pointer gives a lifetime for each `ki` and borrows its `&Alive`. A result that
is a place holds what the arguments with its lifetime borrowed, as a call of the accessor would. Everything else is as
[core.check.fn-address](13-core.md) and [core.check.call-pointer](13-core.md) say.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `values.second-class`, `values.second-class.consequence`, `values.modes.syntax`, `values.alias.not-value` (chapter 3) | They go. A borrow is a value, and `&T` is a type. |
| `values.modes.bare` (chapter 3) | A bare name of a reference is the reference, not the value there. |
| `values.alias`, `values.alias.meaning`, `values.alias.extent`, `values.alias.whole` (chapter 3) | `let r = &p;` binds a reference, which ends after its last use. |
| `values.match.modes`, `values.match.assign` (chapter 3) | A binding under `&` or `&mut` is a reference, and ends after its last use. The scrutinee may be assigned then. |
| `overview` notation (chapter 1) | `&` and `&mut` are types, not modes. |
| `types.param.logical` (chapter 2) | A lifetime may also be written `'a`. |
| `fn.accessor`, `fn.accessor.origin`, `fn.accessor.final` (chapter 4), `fn.accessor.mixed` (chapter 135) | An accessor is a function whose result is a reference. It keeps the borrows that have the result's lifetime, not those of all arguments. |
| `fn.closure.second-class`, `fn.closure.type`, `fn.closure.generic` (chapter 4), `fn.capture.mode`, `fn.capture.storage` (chapter 91) | A closure that borrows can be kept (`refs.closure`). |
| `fn.capture.all` (chapter 123), `fn.closure.needs`, `fn.closure.needs.lent` (chapter 133) | `Live` is supplied without being listed. |
| `fn.pointer`, `fn.pointer.from` (chapter 4) | Extended by `refs.fn-pointer`. |
| `gen.trait.contract` (chapter 7), `values.drop.contract` (chapter 49) | A method also borrows `&Live`, that of `Drop` too. |
| `logic.final.pending` (chapter 5), `life.final`, `life.final.loops` (chapter 10) | Replaced by `refs.final`. Neither is built. |
| `life.types`, `life.alive-explicit`, `life.shared-model` (chapter 10) | `Ref` and `RefMut` are the types of `refs.type`, and aren't public. `&Alive` is implied. The model of a `&mut` follows its writes. |
| `ops.receiver.only` (chapter 92) | Reversed for borrows: an argument, a field, a capture or a receiver may lend. It stays for every other scope. |
| `ops.using.period.only`, `life.block` (chapter 145) | A borrow makes a lifetime too. `lend` and `lend_mut` go once `std` doesn't use them. `using` stays for every other scope. |
| `ops.deref.std` (chapter 148) | The rows of `Ref` and `RefMut` become those of `&'a T` and `&'a mut T`, which are built in. |
| `core.syntax.none` (chapter 13) | No change: the core has no references. |
| `core.check.alias` (chapter 13), `elab.accessor-extent` (chapter 14) | The hold of an alias ends where `refs.end` says. |
| `core.check.hold.exit`, `core.check.join` (chapter 13) | Extended by `core.check.join.release`. |
| `core.check.fn-address`, `core.check.call-pointer` (chapter 13) | Extended by `core.check.fn-address.lifetime`. |
| `values.exclusive.extent` as in RFC 0224 | A borrow made by an argument starts when the call is entered, unless `refs.early` starts it before. |
| `mixed.references` as in RFC 0226 | `Ref<k, T>` becomes `&'a T`, and a signature is written as in Rust. |

Existing code changes where a body uses the value behind a reference: `x` becomes `x.*`, and `x = e` becomes `x.* = e`. A
function that returns a reference to one of several parameters has to name the lifetime. Contracts stay as they are.

These decided examples are refused today and would be accepted, because an alias or a pattern's name would end after
its last use, once their bodies are written with `x.*`. They keep their outcome until the owner decides. There may be others, since no compiler ends plain
aliases early yet:

- `litmus/type-numeric/match-replace.reject.prvb`
- `litmus/values-match/borrowed-binding-holds-place.reject.prvb`
- `litmus/values-match/indexed-match-borrows-variant-3.reject.prvb`
- `litmus/values-alias/alias-root-read-in-proof.reject.prvb`
- `litmus/values-hold/nested-alias-outer-used.reject.prvb`
- `litmus/fn-accessor/alias-lasts-at-an-overlapping-result.reject.prvb`
