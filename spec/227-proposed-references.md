# 227. Proposed: references with lifetimes (RFC 0227)

**Every rule in this chapter is from
[RFC 0227](../design/rfcs/0227-references-with-lifetimes.md). which the
owner accepted on 2027-01-01. They are being built.** Until they are, the chapters that the table at the end names keep their text. The six choices behind it are on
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
made it. `*r` is the referent, and a dot or an index goes through the reference by itself
([RFC 0229](https://github.com/nikhilgarg28/proverb/pull/1201), a draft). Through a `&mut`, `*r = e` writes the referent, and `r = e`
replaces the reference. Only the second needs `r` to be declared `mut`. A pattern other than a name, `_` or `&q` that is
matched with a reference goes through it, and the names in it are references to the parts, as in Rust.

In a contract, a proof or other logical code, a reference stands for its model. That of a `&'a T` is its
referent's model. That of a `&'a mut T` is the model of what the referent holds at that point, so it changes with each
write through the reference. Such a write, and an exclusive borrow of what `r` leads to, count as a write of `r` and of every place that holds it: each has a new version ([logic.version](05-logic.md)), a loop that does
it writes them ([elab.loop.writes](132-proposed-loop-writes.md)), and it opens a struct or tuple in which the type of another part mentions the one with `r`. In the payload of a variant, where nothing can be opened ([values.open.enum](03-values-and-places.md)), such a write is an error if another part's type mentions the one with `r` ([values.open.dependent](03-values-and-places.md)). It leaves the origin of `r` as it was. A closure can't be opened, so there no fact may be about such an entry ([fn.capture.about](123-proposed-closure-lists.md)). No tuple type may mention a local that holds a `&mut`, as none may mention a local declared `mut` ([types.tuple.dependent](81-proposed-dependent-tuples.md)). The type of a proof may. For a name `r`, `snap!(r)` is the
snapshot of what `r` leads to, as today for a parameter, and has no origin. Which borrow a stored reference is, is a part of the snapshot of the value that holds it. In logical code, `&x` of a reference `x` is the same as `x`. `===` on two references compares these models, and never says that they are one borrow. In a `gives` block, a parameter's name is its value at entry, as
[fn.contract.final](04-functions.md) says. So contracts are written as today:
`fn bump(n: &mut u32) gives(@(final!(n) === n + 1))`.

`&T` and `&mut T` implement the traits of `std::cmp` and `std::hash` where `T` does, by the values that they lead to. So `a == b` and `a < b` work for two references of one type.

A borrow of a computed value, as in `&make()`, lends a temporary. It lasts to the end of the statement, or of the condition of an `if` or `while` or the guard of a `match` arm that it is in, and to the end of the block where Rust's rule for `let` extends it, as in `let r = &make();`.
A shared borrow of a static, or of a part of one that lies in no cell, may have any lifetime. For a `static mut`, that is a borrow of its `StaticMut`. So may a shared borrow of an expression that could form a `Static<T>` where one is expected ([types.static.form](52-proposed-static-data.md)), if `T` has no `Drop` in any part and can be discarded.
Every other expression is a computed value here: `&[x]` for a parameter `x`, one that mentions a type or constant parameter, also through `Self` or an alias, and every `&mut` of a literal.

A permission that a `needs` block names with `&` or `&mut` is no reference: its name is the permission, and is handed on as `# (&heap)`, as today.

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
Each `'_` in the header of an implementation is a lifetime parameter of its own. A borrowed permission in a `needs` block may have a lifetime, as in
`fn held<'a, T>() -> (t: &'a T) needs(value: &'a T)`, and then the result keeps it borrowed. A result with a lifetime that no parameter has, as in `fn zero<'a>() -> &'a u32`, has it named, and the caller chooses it.
A struct, enum or type alias names each of its lifetimes. In a type written in a body, a lifetime that is
left out, or written `'_`, is the one that typing finds.

## The permission to read

r[refs.alive]
A function of runtime code, a method of a trait among them, borrows `&Alive<'a>` for each lifetime `'a` that is that of a reference or an argument of a runtime type in its signature or in
the header of its implementation, and the `Live` of each type parameter ([refs.alive.trait]). It doesn't for a lifetime whose `Alive` or `Dead` its contract names, nor for one that is a result ([fn.result.logical](04-functions.md)).
A logic fn borrows nothing in this way, so it stays pure ([logic.fn.kinds](05-logic.md)). Its `needs` block doesn't list them. They are part of the contract, so an interface shows
them and a caller must have them. In a program's own text `Alive` isn't written for a reference.

A type `&'b X` or `&'b mut X` says that each lifetime in `X`, and each in what a type parameter or `Self` in `X` stands for, lasts at least as long as `'b`. This holds for
such a type in a signature, and in a field of a type that the signature names. The function borrows `Outlasts<'a, 'b>` for each such lifetime `'a`, and for a type parameter one that covers its `Live`.
`Outlasts` is a hidden permission like `Alive`: with `&Alive<'b>` it lends `&Alive<'a>`. The caller makes it by lending `Alive<'a>` for `'b`, or from nothing if `'a` and `'b` are the same.

r[refs.alive.trait]
Each type has a hidden companion that no program names: `Live`, a `Fungible` type. It is the tuple of `Alive<'a>` for each lifetime
that the type names, and of the `Live` of each of its type arguments. It is `()` if there are none.

- Each method of a trait that is runtime code borrows the `&Live` of `Self` and of the trait's arguments. The only exception is `Drop::drop`, which borrows their `Ends`. That is part of the trait's contract. A bound adds
  nothing, so a supertrait's method and a derived implementation need no more.
- The type that an implementation gives for an associated type names only lifetimes and type parameters of `Self`, of the trait's arguments and of the associated type itself.
  So each part of its `Live` can be had from theirs. The compiler writes that step for each implementation, one part at a time, and generic code uses it for `T::Item`.
- Letting a value go borrows less, a second companion `Ends`. It is `()` for a reference and for every type without a `Drop` in any part. It is `Live` for a type with a `Drop` of its own, and for a trait value. For any other type it
  is made of those of its parts, and that of a type parameter is unknown and can be had from its `Live`. A type that comes up again inside itself, as in a list, adds nothing the second time. A `Drop` implementation has the `Ends` of its type without listing it, which is its `Live` except with `OnlyDrops` ([refs.use]). So [values.drop.discard](49-drop.md) stays as it
  is: a type with a `Drop` that lists nothing is `Discard`, and generic code may let it go.
- `T: Closed` says that the `Live` of `T` is `()`.
- A binder of an `Any` type may have a lifetime among its bounds: `Any<|S: Show + 'a| -> Box<S>>`. That is how the type mentions `'a`, as [gen.any.keys](23-trait-values.md) asks if the hidden type does. The hidden type names no lifetime
  that isn't mentioned, and no type parameter that isn't `Closed`. The `Live` of the trait value is made of every lifetime and type parameter that the `Any` type mentions, `'a` among them. A `Some` type in a result needs none: its hidden type may name the lifetimes of the signature, and its `Live` is made of theirs.

What a trait's methods need beyond this, such as a lock's permission, is still declared, as `type Needs`.

r[refs.closure]
`[&x]` and `[&mut x]` in a closure's list are borrows, and the closure owns the reference. The lifetime is part of
the closure's type. So a closure that borrows can be kept, returned and moved as any value of a type with that lifetime,
and [refs.end] says how long `x` is borrowed. The list is still written in full
([fn.capture.all](123-proposed-closure-lists.md)). Inside, `x` is the reference.

A lifetime in the type of a closure's parameter is chosen by each call and is no part of the closure's type, unless it
is one that is in scope where the closure is written.

The `Live` of a closure is that of [refs.alive.trait], for the lifetimes and type parameters in scope that its entries, its parameters or its body mention.
Its `needs` block doesn't list it. A parameter of a closure type `|A| -> R` may be given any
closure; the function that receives it borrows the closure's `Live`.

r[refs.fn-pointer]
A function pointer type may have references in its parameters and its result. A lifetime that is left out, or declared with
`for<'a>`, is chosen by each call. Any other is one that is in scope. A call borrows `&Alive` for
each lifetime in the type, and `&Outlasts` where [refs.alive] has it. A function gives its address for such a type if its signature becomes that of the type once a lifetime of the type is
put for each of its own. Two of its own may get the same one. [fn.pointer.from](04-functions.md) stays as it is otherwise: a `needs` block that
lists something still rules a pointer out.

r[refs.fn-pointer.extern]
[refs.fn-pointer] holds for `extern fn` pointer types as well. Such a type may have a reference as its result, under the conditions that [foreign.borrow.result](115-proposed-foreign-boundary.md) has for the result of a declaration,
and a defined `extern fn` may have lifetimes, also if it is exported by name. C sees neither a lifetime nor a permission. The C type is that of `foreign.callback.type`, where a result that is a reference to one value or object is `void *`, or `const void *` for `&`.

Foreign code lends no `Alive`. A lifetime that a call chooses lasts for the call, and as long as a result with that lifetime is in use, as [foreign.borrow](115-proposed-foreign-boundary.md) says. For foreign code nobody checks this, so the text of the trusted declaration vouches for it. Any other lifetime has to last
whenever foreign code may call the pointer:

- In the declaration of an imported function, each lifetime in the parameters and the result of an `extern fn` pointer type is one that the pointer type binds. This goes for such a type at any depth, also in the field of a struct. Its `needs` block may still borrow a permission that names a lifetime of the import,
  as `&Alive<k>`, if the import's own block has that permission ([foreign.roots.import](115-proposed-foreign-boundary.md)).
- The argument for a type parameter of an imported function has a `Live` of `()`, unless the function lends a value of that parameter, as a `&C` or `&mut C` among its own parameters, and neither it nor one of its pointer types takes a `Box` of it. In generic code, a type parameter as the argument has to be `Closed` then.
  A context that is lent is lent for the call, and the `Live` of its type with it. One in a `Box` may be used after the call.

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
end of a local or of a temporary is a use as well if the `Ends` of its type names the lifetime ([refs.alive.trait]). In generic code the end of a value
of a type parameter is a use of its lifetimes. A value of a type without a `Drop` in any part keeps nothing going.

A use of `'b` is also a use of each `'a` whose `Alive` is lent for `'b` ([refs.alive]). So with `v: View<'a>` and `r = v.get()`, where `get` returns a `&u32` with the lifetime of `self`, what `v` borrows stays
borrowed while `r` is used.

A `Drop` implementation of a collection may name the type parameters whose values it uses only by letting them go: `#[attr(OnlyDrops(T))]`. For the others, as the allocator of a `Vec<T, A>`, it uses more. The `Ends` of its type is then made of the `Ends` of the named ones, the `Live` of the others, and the `Alive` of each lifetime that the type names itself. This is checked: such an implementation is given just those. A function or method may carry the attribute too. It then borrows `Ends` in place of the `Live` of each named parameter, and is checked in the same way, so such a `drop` may call it.
Where a function or a `Drop::drop` borrows only the `Ends` of a type, an `Outlasts` that it takes or lends covers only the lifetimes in that `Ends`. So `&mut self` of such a `drop` needs no `Alive` of what the elements borrowed. `std`'s
collections have the attribute, and so do the methods that their `drop` calls, as `Vec::clear`.

r[refs.share]
Typing makes two lifetimes in a function's body one wherever two types must be equal:
at a call, an assignment, or the results of two branches. Borrows with one lifetime
form a group. The lifetime begins in the innermost block that has all of the group's
borrows and all locals whose types name it, before the first of these borrows and locals. A
lifetime that only locals name, as for a `None` that is never replaced, begins in the same way. Every
borrow of the group lasts until the group's last use.

A lifetime parameter of the function never forms a group with a borrow made in the
body, or with another lifetime parameter. Where typing would ask for that, [refs.shorter] applies, and otherwise it is an error.

r[refs.early]
Suppose a borrow is made in a loop, and its group's lifetime begins outside of the loop. Or it is
made in a branch, the lifetime begins outside of the `if` or `match`, and it is used after it. Then the
borrow starts earlier, at the outermost such loop, `if` or `match`: immediately before a loop, and after the
condition of an `if` or the scrutinee of a `match` has been evaluated. The condition of a `while` belongs to its body, and what a
`for` goes over doesn't.

What is borrowed there is the longest beginning of the place that consists of a local and its
fields. For a place reached through a reference `r`, it is that of `*r` and its fields. If two such borrows of one group start at the same point and their beginnings overlap, there is
one borrow for both, of the shorter beginning. It is exclusive if either is. The references
that the program asks for are made from it where the program says, as [refs.part] says. So two
exclusive ones can be made in two branches, and not one after the other or on two passes of a loop.
If the place is reached through a reference that is itself a local of the loop or the branch, the borrow is no borrow of its own. It is a part of that reference
([refs.part]), whose lifetime joins the group. This is applied first, and again until no such borrow is left. So in
`let u = &us[i]; best = Some(&u.name);`, it is the borrow of `us` that starts before the loop.
If the way to the place has an accessor call that [refs.part] doesn't allow, such as one that borrows two
places, the program is refused.

The place is protected from the earlier start. It must be whole there.

r[refs.shorter]
The lifetime of a borrow `&p` or `&mut p` is a new one, also where `p` is reached through a reference `r`. While
such a borrow lasts, `r` is in use, and if `r` is exclusive, only places apart from `p` can be reached through it.

An exclusive reference `r` that is given as an argument, a field, an element or a result is borrowed again: `r` there stands for `&mut *r`. So it is in an assignment to a
local or field of a reference type, and in a `let` with a type. A `let` without a type moves it. Where a `&T` is wanted, an exclusive `r` stands for `&*r`, in each of these places.

Typing may make one lifetime of a parameter's `'a`, or one that is in scope for the whole body, and another such lifetime or that of a borrow made in the body, because a
reference `r` with `'a` is used there. Then that use of `r` gets a new lifetime, which ends before `'a` does: a shared one is
shortened, and an exclusive one is borrowed again. This is done after
typing has found which lifetimes are equal, so it doesn't depend on the order in which a body is checked.

Only the reference itself is shortened. A value that contains it, such as a `Vec<&'a T>`, keeps its type.

r[refs.part]
Suppose typing makes the lifetime of `&p` or `&mut p` one with a lifetime `'a` of the function's signature, as where the borrow is returned, or with that of a reference that `p` is reached through, as in
`cur = &cur.next` for a cursor. This is looked at before [refs.early]. `p` is reached through
the references `r1`, .., `rn`, with `rn` the last on the way. Go back from `rn` to the first shared one, or to `r1` if there is none. Each reference that this passes, the last one included,
has to have a lifetime that is `'a` or is known to last as long ([refs.alive]). If one doesn't, it is an error. Otherwise the borrow is a part of the
outermost of them and no new borrow ([life.project](10-lifetimes.md)). `&mut p` needs all of them to be exclusive, and then `r1` is among them.

If the outermost is exclusive, it has to be owned here, and what was reached through it at `p` is used up, also by a shared part. Other fields can still be reached, and be parts too, where the
fields' names show that they are apart ([life.split](10-lifetimes.md)). A field that the type of another field of the same struct mentions can't be an exclusive part, as in [core.check.call.part](13-core.md).

So with `s: &'b &'a mut u32`, `&**s` can have the lifetime `'b` and not `'a`. With `self: &'b mut Writer<'a>` and a field `buf: &'a mut T`,
`&mut *self.buf` can have the lifetime `'b`. An accessor call on the way to `p` must borrow only what is reached through these references.

## What proofs know

r[refs.final]
`final!(r)` of an exclusive reference `r` is what its referent holds when the borrow ends. It is written only in a `gives`
block, for a parameter that is a reference, for a reference in a field of a parameter taken by value, as in `final!(w.buf)`, and for a reference in the result, and in a proof or permission that the function returns. A name that a `match` in the block binds to a reference in the result or in a parameter taken by value may be used too, as in `match r { Some(q) => final!(q) === 1, None => true }`. A reference in a collection has no such name. For a `&mut` permission of a `needs` block, `final!` means what it means today.

`r` itself, or else each part of it that the function borrowed from it, is in one of three cases at the return:

- It was given up before. What it ended with is known at the return, as today.
- It is in the result. The block may relate `final!(r)` to its final value. The caller learns what this says of `final!(r)` when it knows that value. A proof or permission in the result list that mentions a `final!` is no part of the value, and comes to exist at the same time ([fn.accessor.mixed](135-proposed-contracts-as-parameters.md)).
- Otherwise it may still be used after the return, as where the function stored it in a place of the caller's.

The function has to prove what it says of `final!(r)` for every final value of the parts in the result, and from no others. So if one part is in the third case, nothing can be proved of `final!(r)`, also when another part is in the result. That what `r` leads to holds `v` at the return doesn't show that the borrow ends with `v`.

When a borrow of a place ends, the place holds what the reference had when it was given up, if the function can see
that it is the same reference: since the borrow it was in a local, or in a field, a variant or a tuple that was taken apart by name. That is lost if the place where the reference lies
is itself borrowed exclusively by a function that may change it, as in `swap(&mut a, &mut b)` for two references `a` and `b`, or if branches that meet leave different references there. For such a reference, for one that went into a collection, and for one that went to a function
whose contract doesn't say, nothing is known of the place. Equal values never show that two references are the same.

A reference that lies in a `&mut` parameter, in its fields, is the same one after the call if the body of the function, or of the method of a type, leaves it alone on every path: it doesn't assign the place where the
reference lies, and lends no place that holds it by `&mut`, unless to a function that leaves it alone too. The compiler adds this to the function's interface, and the core checks it. A call of a trait's method on a type that the caller knows goes by the implementation's method. For a call on a type parameter, for a function pointer and in a group of functions that call each other,
nothing is known in this way. There a `gives` block has to promise it, as `alias!(final!(self), self)`.

For `a` and `b` of one type, or snapshots of it, `alias!(a, b)` is the proposition that they hold `&mut` references in the same positions, and that the origins of each two are equal. So a reborrow is no alias of the reference that it was made from.
It says nothing of values, nor of `&` references, nor of references in a cell. A type *holds* a `&mut` if it is one, or if a field, an element or a payload is one, at any depth, also behind another reference or in a collection. For a type parameter and for a trait value that isn't known. There `alias!` is proved only for a value that the function leaves alone, or from other facts of this kind, such as what a callee promises. `alias!` is reflexive, symmetric and transitive, so two calls that each promise it give it for both. It is true for a type that is known to hold none, so that such a type can implement a trait whose method promises it.

`alias!` may be written wherever a proposition may: in the contract of any function, as an invariant, in the type of a local or a field. Like any other, it has to be proved there, and it is an error if it can't be. So a function that promises it has the error in its own body when a change breaks the promise, and not at its callers. Where it isn't written and the compiler doesn't find it, that is no error, and the interface says nothing.

Before the borrow ends there is no term for its final value. A program can't bind, store or pass one, and no
proposition states it. In the core it is an index of a permission, which comes to exist when the reference is given up
(`refs.final.rules`).

r[refs.final.rules]
`std::lifetime` has these in place of the rule *Final value* ([life.rules](10-lifetimes.md)). Each evaluation of `&mut p` makes a new
**origin** `b`. It is a part of the reference's snapshot and not of its model. So no equality of models gives an equality of origins, and a contract that
speaks of models, as that of `swap` does, says nothing of them.

| Rule | Statement |
|---|---|
| Borrow | `&mut p` gives a `&'a mut T` whose origin `b` is equal to no earlier one |
| Give up | With `&Alive<'a>`, a `&'a mut T` of the origin `b` is consumed and gives `Last<b, v>`, where `v` is the snapshot of what the referent holds then |
| Give back | The end of the block that holds the place gives `Left<b, w>`, where `w` is the snapshot of what the place holds then |
| Agree | `Last<b, v>` and `Left<b, w>` give `@(v === w)` |
| Split | With `&Alive<'a>`, a `&'a mut T` of the origin `b` is consumed and gives a reference to each field, each with a new origin `ci`, and a permission that turns all of `Last<ci, ui>` into `Last<b, v>`, where `v` is the struct of the `ui`. No field's type may mention another field. For an enum that is known to be a certain variant, it gives one to each field of that variant, and `v` is the variant of the `ui` |
| Freeze | With `&Alive<'a>`, a `&'a mut T` of the origin `b` is consumed and gives a `&'a T` and `Last<b, v>`, where `v` is the snapshot of what both lead to |
| Return | A call that is given a reference with the origin `b`, as an argument, or in a field or a payload of one, and whose block names its `final!`, gives a permission that turns the `Last<ci, ui>` of its parts in the result into `Last<b, v>`, for a `v` of which the callee's `gives` block holds. If the result has no part of it, that is `Last<b, v>` itself. The callee makes the permission from its own `Last` of all other parts, so it can't while one of them is still in use. That `v` comes to exist only when the last of them is handed in |
| Shorten | With `Outlasts<'a, 'b>`, a `&'a T` gives a `&'b T` with the same model |
| Through | With `Outlasts<'a, 'b>`, a `&'b mut` to a place that holds a `&'a mut T` of the origin `c` is consumed and gives a `&'b mut T` of a new origin `d`, and a permission that turns `Last<d, u>` into the `Last` of the first, where the place holds the reference of the origin `c`, leading to `u`. If the place is a field that another field's type mentions, that struct is open meanwhile, as [refs.value] says |

*Split* is only for fields, which the compiler names. A part that an accessor chose, such as `PartMut::get_mut`, goes by *Return*, since its body may write
elsewhere before it returns the place. If its contract says nothing of `final!` of the whole, nothing is known.

`Last` and `Left` are `Phantom` permissions that only these rules make. They aren't propositions, and no proposition says that
one exists.

## How a signature is compiled

r[refs.lower]
A parameter that is a reference as a whole may be compiled to a place that the call holds, as the mode `&` or `&mut` of
[core.check.call](13-core.md), and a result to an accessor's place. Otherwise the reference is a value, as `Ref` is today. The value form is always possible. The compiler takes the other where

- the lifetime occurs only as that of whole parameters, and of the result or of the parts of a tuple that is the result, and in no bound, contract entry other than a proposition, or other type;
- if a result has it, there is only one reference in the parameters, and that has it; and
- if a result has it, each `return` and the body's last expression write the place itself, or a call whose result is a place.

A result of a trait's method and of a function pointer always has the value form. A function with the other form is made to fit by a wrapper, which takes the place that it returns and makes the reference from
it.

This changes no program's meaning, which programs are accepted, or what a proof knows. An interface records the form of each function.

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
if `g`'s only open parameters are lifetimes, and there is one of the `ki` or a lifetime in scope for each, so that its signature becomes that of the type and its `needs` block has only `&Alive` of
those and `&Outlasts` between two of them. The type lists the ones in scope and the pairs. A call through the pointer gives a lifetime for each `ki` and borrows these permissions. Everything else is as
[core.check.fn-address](13-core.md) and [core.check.call-pointer](13-core.md) say. The names `ki` are the pointer type's own: none of them occurs in what the address gives for `g`'s other parameters, and
no type in `g`'s signature names one of `g`'s runtime parameters.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `values.second-class`, `values.second-class.consequence`, `values.modes.syntax`, `values.alias.not-value` (chapter 3) | They go. A borrow is a value, and `&T` is a type. |
| `values.modes.bare` (chapter 3) | A bare name of a reference is the reference, not the value there. |
| `values.alias`, `values.alias.meaning`, `values.alias.extent`, `values.alias.whole` (chapter 3) | `let r = &p;` binds a reference, which ends after its last use. |
| `values.match.modes`, `values.match.assign` (chapter 3), `ops.pat.modes` (chapter 31) | A binding under `&` or `&mut` is a reference, and ends after its last use. The scrutinee may be assigned then. `match x.field` with `x: &T` matches the field by value, as in Rust, and `match &x.field` borrows. |
| `values.place.tuple` (chapter 3) | `(&mut a, &mut b)` is a tuple of two references, a `(&mut A, &mut B)`, as in Rust. It isn't taken where a `&mut (A, B)` is wanted. This goes for `values.place.tuple.proofs` (chapter 136) as well. The compiler still makes tuples of places for what a closure borrows, and the core's rules stay. |
| `logic.capture` (chapter 5) | `snap!` of a name of a reference is the snapshot of what it leads to. |
| `values.open.enum` (chapter 3) | A write through a reference in a payload that another part's type mentions is an error. |
| `values.open.dependent` (chapter 3), `logic.version` (chapter 5), `elab.loop.writes` (chapter 132) | A write through a stored `&mut` counts as a write of the place that holds it (`refs.value`). |
| `overview` notation (chapter 1) | `&` and `&mut` are types, not modes. |
| `types.param.logical` (chapter 2) | A lifetime may also be written `'a`. |
| `fn.accessor`, `fn.accessor.origin`, `fn.accessor.final` (chapter 4), `fn.accessor.mixed` (chapter 135) | An accessor is a function whose result is a reference. It keeps the borrows that have the result's lifetime, not those of all arguments. A result from a constant, a static or a borrowed permission names its lifetime. `litmus/types-static/read-outlives-handle.accept.prvb` is then written `fn name_of<'a>(f: Field) -> &'a str`. |
| `fn.closure.second-class`, `fn.closure.type`, `fn.closure.generic` (chapter 4), `fn.capture.mode`, `fn.capture.storage` (chapter 91) | A closure that borrows can be kept (`refs.closure`). An entry may also be `&*x` or `&mut *x` for a reference `x`, and is then named `x`. |
| `fn.capture.about` (chapter 123) | A fact or a type may also not be about an entry whose type holds a `&mut`, since the closure may write through it. |
| `types.tuple.dependent` (chapter 81) | A local that holds a `&mut` counts as one that changes. |
| `values.alias.fixed`, `values.alias.tuple` (chapter 3) | `x = e` replaces the reference, and `*x = e` writes. `let (a, b) = v.split_at_mut(k);` takes a tuple of references apart. |
| `fn.capture.all` (chapter 123), `fn.closure.needs`, `fn.closure.needs.lent` (chapter 133) | `Live` is supplied without being listed. |
| `fn.pointer`, `fn.pointer.from` (chapter 4) | Extended by `refs.fn-pointer`. |
| `trust.abi.definition` (chapter 11), `foreign.borrow.result`, `foreign.callback`, `foreign.callback.type`, `foreign.roots` (chapter 115) | Extended by `refs.fn-pointer.extern`: lifetimes in a defined `extern fn`, a reference as the result of a pointer type, and which types a context may have. |
| `values.modes`, `values.modes.where` (chapter 3) | `&` and `&mut` are modes only of a permission in a `needs` block. Elsewhere they make types. |
| `fn.contract.final` (chapter 4) | `final!` also for a reference in the result (`refs.final`). For a reference it is the value that the borrow ends with, which is that at the return only if the reference is given up by then. |
| `life.one-lifetime` (chapter 10) | *Shorten* turns a shared reference at one lifetime into one at a shorter. |
| `life.lend.final`, `life.rules` (chapter 10) | The place after a borrow is known by `refs.final.rules`. |
| `life.project.exclusive`, `life.split` (chapter 10) | The whole's final value is known from those of the parts. |
| `values.drop.discard`, `values.drop.param` (chapter 49) | No change, but letting a value go borrows its type's `Ends`. |
| `gen.trait.contract` (chapter 7), `values.drop.contract` (chapter 49) | A method also borrows `&Live`, and that of `Drop` borrows `&Ends`. |
| `logic.final.pending` (chapter 5), `life.final`, `life.final.loops` (chapter 10) | Replaced by `refs.final`. Neither is built. |
| `life.types`, `life.alive-explicit`, `life.shared-model` (chapter 10) | `Ref` and `RefMut` are the types of `refs.type`, and aren't public. `&Alive` is implied. The model of a `&mut` follows its writes. This reverses [a decision of 2026-12-19](../design/decisions/refmut-keeps-its-starting-model.md). What was wrong with it then was a proof made before a write that was still believed after it. Now the write gives the reference a new version. |
| `ops.receiver.only` (chapter 92) | Reversed for borrows: an argument, a field, a capture or a receiver may lend. It stays for every other scope. |
| `ops.using.period.only`, `life.block` (chapter 145) | A borrow makes a lifetime too. `lend` and `lend_mut` go once `std` doesn't use them. `using` stays for every other scope. |
| `ops.deref.std` (chapter 148, or 229 if RFC 0229 is accepted) | The rows of `Ref` and `RefMut` become those of `&'a T` and `&'a mut T`, which are built in. What is known through a `&'a mut T` is what it leads to now. |
| `core.syntax.none` (chapter 13) | No change: the core has no references. |
| `core.check.alias` (chapter 13), `elab.accessor-extent` (chapter 14) | The hold of an alias ends where `refs.end` says. |
| `core.check.hold.exit`, `core.check.join` (chapter 13) | Extended by `core.check.join.release`. |
| `core.check.fn-address`, `core.check.call-pointer` (chapter 13) | Extended by `core.check.fn-address.lifetime`. |
| `thread.scoped` (chapter 134), `fiber::scoped_group` and `thread::scoped_group` (chapter 150) | `spawn_scoped(job)` gives a `ScopedThread<'a, R>`, which is linear, for a lifetime `'a` that is shorter than every lifetime in the job's `Live` and in that of `R`. The compiler makes that `'a`, and the call takes an `Outlasts` for each of them. So all that the job borrows stays borrowed until the thread is joined. The two groups do the same for the jobs that are given to them. |
| `values.exclusive.extent` as in [RFC 0224](https://github.com/nikhilgarg28/proverb/pull/1186), a draft that has to be accepted first | A borrow made by an argument starts when the call is entered, unless `refs.early` starts it before. |
| `mixed.references` as in RFC 0226 | `Ref<k, T>` becomes `&'a T`, and a signature is written as in Rust. |

Existing code changes where a body uses the value behind a reference: `x` becomes `*x`, and `x = e` becomes `*x = e`. A
function that returns a reference to one of several parameters has to name the lifetime. Contracts stay as they are.

These decided examples are refused today and would be accepted, because an alias or a pattern's name would end after
its last use, once their bodies are written with `*x`. They keep their outcome until the owner decides. There may be others, since no compiler ends plain
aliases early yet:

- `litmus/type-numeric/match-replace.reject.prvb`
- `litmus/values-match/borrowed-binding-holds-place.reject.prvb`
- `litmus/values-match/indexed-match-borrows-variant-3.reject.prvb`
- `litmus/values-alias/alias-root-read-in-proof.reject.prvb`
- `litmus/values-hold/nested-alias-outer-used.reject.prvb`
- `litmus/fn-accessor/alias-lasts-at-an-overlapping-result.reject.prvb`
