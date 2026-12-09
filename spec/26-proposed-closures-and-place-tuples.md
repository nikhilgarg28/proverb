# 26. Proposed: closures as generics, and tuples of places in the core (RFC 0024)

**Every rule in this chapter is from
[RFC 0024](../design/rfcs/0024-closures-and-place-tuples.md), which the
owner accepted on 2026-12-09. None is implemented yet.** The `elab.closure`
rules are to move to chapter 14, `core.check.place-tuple`,
`core.place-tuple.runtime` and `core.decls.closure-trait` move to chapter
13, and the existing rules listed at the end of this chapter are revised or
withdrawn as it says.

The core loses its closure value. A closure written without `move` becomes
a generic type argument, an implementation of a trait generated for its
closure type, and the places it captures, lent as two tuples of places. A
`move` closure is already a struct and an implementation
([elab.table](14-elaboration.md)); this chapter adds how one is passed
where a closure type is expected.

## Tuples of places

r[core.check.place-tuple]
A tuple of places `(p1, .., pn)`, `n >= 0`, stands only directly under `&`
or `&mut`: as an argument of a call, or as the place of a `hold`. No part is
itself a tuple of places. Every `pi` is checked as an argument or a hold of
that mode would be. For the overlap checks of
[core.check.call](13-core.md), [core.check.hold](13-core.md) and
[core.check.apart](13-core.md) each part counts as an argument of its own,
in order, so the call's or hold's `apart` list carries the proofs that parts
held by `&mut` are apart; a tuple of places overlaps a place when one of
its parts does. The tuple is one place of the non-dependent type
`(T1, .., Tn)`, where `Ti` is the type of `pi`, and its content is the
tuple term `(t1, .., tn)` of the parts' contents. A part that a sibling
field's type mentions is passed only after its struct is opened, as
[core.check.call.part](13-core.md) requires of any part. Where a call or a
release gives the tuple a fresh content `v`, each `pi` gets the content
`v.i`, by [core.check.call.part](13-core.md) where `pi` is a part, applied
in the order of the parts.

r[core.place-tuple.runtime]
Nothing is moved or copied to form a tuple of places. A place of tuple type
held by `&` or `&mut`, as a parameter, a hold or a component of an
accessor's result, is represented by one pointer to each component, whether
the components are one tuple's or a tuple of places; a whole read or write
of it reads or writes component by component. Where such a place is passed
to a parameter whose type is a type parameter, the pointers are stored in
an array in the caller's frame and its address is passed.

## Closure types

r[elab.closure.type]
Each closure type `|P1, .., Pn| -> R` has one trait,
`Closure[|P1, .., Pn| -> R]`. Its name is the closure type after resolution,
with every type, const and logical variable that is free in it replaced by
a parameter of the trait, numbered in order of first occurrence, and its
logical binders renamed in order. A closure type that mentions free
variables is the trait applied to them. Elaboration declares:

```
trait Closure[|P1, .., Pn| -> R]<a..> {
    type Shared;                     // the places the closure reads, as a tuple type
    type Excl;                       // the places the closure changes, as a tuple type
    type Ghost: Logical;             // logical values its facts mention
    logic fn holds(g: Ghost, s: Snap<Shared>) -> Prop;
    fn call(s: &Shared, x: &mut Excl, y.. ; g: Ghost, h: @(holds(g, s)), z..) -> R;
}
```

Each runtime parameter `Pi` of the closure type is a runtime parameter `y`
of `call`, with its mode. A parameter that is a permission or a proof is an
entry `z` of `call`'s `needs` block, with its mode, and a logical generic
parameter ([fn.closure.generic](04-functions.md)) is a logical generic
parameter of `call`. A result that depends on a parameter
([fn.closure.result](04-functions.md)) is `call`'s result as written.

r[core.decls.closure-trait]
A trait whose name is a closure type is identified by that name: the
declarations of it in a program, from any packages, must be equal, and are
one declaration. The core checks that they are equal and rejects the
program otherwise.

## Passing and calling a closure

r[elab.closure.param]
A parameter `f: |P..| -> R` of a function or trait member becomes four
things: a type parameter `F: Closure[|P..| -> R]<a..>`, two runtime
parameters `f.s: &F::Shared` and `f.x: &mut F::Excl`, and two entries of
the `needs` block, `f.g: F::Ghost` and `f.h: @(F::holds(f.g, f.s))`.
Because the function then has an open type parameter, its address cannot
be taken ([fn.pointer.from](04-functions.md)).

r[elab.closure.call]
A call `f(a..)` of a closure parameter is the call
`F::call(&f.s, &mut f.x, a..; f.g, f.h)`. Passing `f` on to a parameter of
the same closure type passes `F`, `&f.s`, `&mut f.x`, `f.g` and `f.h`. A
closure whose body mentions `f`, to call it or pass it on, captures `f.s`
by `&` and `f.x` by `&mut`, and its ghost includes `f.g` and `f.h`.

r[elab.closure.captures]
A closure written without `move` captures each place its body mentions
that is a local, a parameter, a name bound by a hold, or a field path from
one of these; an element or range of an array or slice captures the array
or slice. A static is not captured. Where a place the body reads overlaps
a place it changes, the shorter of the two paths is captured, as changed.
A permission of the logical context that the body uses is captured by the
same mode as a place: before the call, elaboration moves it into a fresh
local with `put`, lends that local with the other captures, and takes it
back after the call with `take`. A logical value of the context that the
body mentions is part of the ghost; the body cannot assign it, so a closure
that assigns a kept binding of the enclosing function is rejected.

r[elab.closure]
A closure written without `move`, passed where a closure type is expected,
becomes: a struct with no fields, `K`, private to the function where it is
written and generic over every type, const and logical variable that its
captures' types, its ghost's type and its closure type mention; an
implementation of the trait of the expected closure type for `K`, whose
`call` is the body; and, at the call it is passed to, the type argument
`K`, the arguments `&(p..)` of the captures the body reads and `&mut (q..)`
of those it changes, the ghost `(t..)` and a proof of `holds`. The captures
are lent, and `holds` is proved, at the call, after every other argument
has been evaluated. The body reads `pi` as the `i`th component of `s` and
`qj` as the `j`th component of `x`.

r[elab.closure.local]
A closure written without `move` and bound by `let f = |..| body;` holds
its captures, those it reads by `&` and those it changes by `&mut`, from
the binding to the end of the enclosing block, as an alias holds its place
([core.check.alias](13-core.md)), and `holds` is proved at the binding. A
call `f(a..)` is the call of `K`'s `call` with the held captures; passing
`f` to a parameter of a closure type passes them.

r[elab.closure.facts]
`holds(g, s)` is the conjunction of the facts known where the captures are
lent that mention the contents of the captures the body reads, closed
under the logical values those facts mention: the ghost holds every such
value that is not a read capture's content, and every fact that mentions
only ghost values and read captures' contents is included. The caller
proves it from facts it has; the body assumes it. Nothing is known in the
body about a capture it changes beyond its type: each call may find it
changed by the call before.

r[elab.closure.value]
A `move` closure, or a value of a struct that implements the trait of a
closure type, may be passed where that closure type is expected. Passed
unmarked, it is moved: elaboration moves it into a fresh local, lends that
local, and drops it after the call. Passed as `&g`, it is lent by `&`, and
passed as `&mut g`, by `&mut`. For a `move` closure the struct `S`
implements the trait with `Shared = S` and `Excl = ()` when the body only
reads its captures, and with `Shared = ()` and `Excl = S` otherwise;
`Ghost = ()` and `holds` is true. A body that consumes a capture cannot
implement it ([fn.closure.no-consume](04-functions.md)), and `&g` is
rejected where the body changes a capture.

## Existing rules this chapter would revise

The owner accepted RFC 0024 on 2026-12-09, so these revisions are in force.
Where a rule named below still shows its earlier text in its own chapter,
the revision here governs until that chapter is rewritten to match.

| Rule | Revision |
|---|---|
| `core.syntax.statements` | The rvalue `\|x: M T, ..; y: A, ..\| s`, a closure, is withdrawn |
| `core.check.closure` | Withdrawn. A closure is elaborated by the `elab.closure` rules and the core checks the result as any generic function, implementation and call |
| `core.syntax.places` | `(p, ..)` reads "a tuple of places, only under `&` or `&mut` ([core.check.place-tuple](#tuples-of-places))" |
| `elab.table`, row "A closure" | "A struct with no fields, an implementation of the trait of its closure type, and its captures lent as two tuples of places ([elab.closure](#passing-and-calling-a-closure))" |
| `elab.table`, row "A generic function with trait bounds" | Also a function with a closure parameter, by [elab.closure.param](#passing-and-calling-a-closure) |
| `fn.closure.forward` | A function that passes its closure parameter, wrapped in a new closure, to a recursive call of itself is rejected by [gen.recursion](17-generic-declarations.md) (issue C4) |
