# 26. Proposed: closures as generics, and tuples of places in the core (RFC 0024)

**Every rule in this chapter is proposed by
[RFC 0024](../design/rfcs/0024-closures-and-place-tuples.md). None is
accepted and none is implemented.** If the RFC is accepted, the `elab.closure`
rules move to chapter 14, `core.check.place-tuple` and
`core.decls.closure-trait` move to chapter 13, and the existing rules listed
at the end of this chapter are revised or withdrawn as it says.

The core loses its closure value. A closure written without `move` becomes
a generic type argument, an implementation of a trait generated for its
closure type, and the places it captures, lent as two tuples of places. A
`move` closure is already a struct and an implementation
([elab.table](14-elaboration.md)); this chapter only adds how one is passed
where a closure type is expected.

## Tuples of places

r[core.check.place-tuple]
A tuple of places `(p1, .., pn)` stands only directly under `&` or `&mut`:
as an argument of a call, or as the place of a `hold`. Every `pi` is checked
as an argument of that mode would be, and for `&mut` no two of them overlap
unless `apart` proves them apart ([core.check.apart](13-core.md)). The tuple
is one place of type `(T1, .., Tn)` whose content is the tuple term
`(t1, .., tn)` of the parts' contents. Where a call or a release gives the
tuple a fresh content `v`, each `pi` gets the content `v.i`, by
[core.check.call.part](13-core.md) where `pi` is a part. Nothing is moved
or copied: the parts keep their storage, and a parameter of tuple type held
by `&` or `&mut` reaches each part where it is.

## Closure types

r[elab.closure.type]
Each closure type `|P1, .., Pn| -> R`, after resolution and with its logical
binders renamed in order, has one trait, `Closure[|P1, .., Pn| -> R]`, which
elaboration declares:

```
trait Closure[|P1, .., Pn| -> R] {
    type Shared;                     // the places the closure reads, as a tuple type
    type Excl;                       // the places the closure changes, as a tuple type
    type Ghost: Logical;             // the logical values the body mentions
    logic fn holds(g: Ghost, s: Shared) -> Prop;
    fn call(s: &Shared, x: &mut Excl, y1: P1, .., yn: Pn; g: Ghost, h: holds(g, s)) -> R;
}
```

Each `Pi` keeps its mode, and a logical generic parameter of the closure
type (`fn.closure.generic`) is a logical generic parameter of `call`.

r[core.decls.closure-trait]
The core identifies a trait by its name, and two declarations of the trait
of one closure type, from any packages, are one declaration: they are equal
by construction, since each is generated from the closure type alone.

## Passing and calling a closure

r[elab.closure.param]
A parameter `f: |P..| -> R` of a function becomes four things: a type
parameter `F: Closure[|P..| -> R]`, two runtime parameters `f.s: &F::Shared`
and `f.x: &mut F::Excl`, and two logical parameters in the `needs` block,
`f.g: F::Ghost` and `f.h: F::holds(f.g, f.s)`.

r[elab.closure.call]
A call `f(a..)` of a closure parameter is the call
`F::call(&f.s, &mut f.x, a..; f.g, f.h)`. Passing `f` on to a parameter of
the same closure type passes `F`, `&f.s`, `&mut f.x`, `f.g` and `f.h`.
Mentioning `f` in a closure that is passed on captures `f.s` by `&` and `f.x`
by `&mut` when the body calls `f`, and adds `f.g` and `f.h` to its ghost.

r[elab.closure]
A closure written without `move`, passed where a closure type is expected,
becomes: a struct with no fields, `K`, private to the function where it is
written and generic over that function's type parameters; an implementation
of the trait of the expected closure type for `K` whose `call` is the body;
and, at the call it is passed to, the type argument `K`, the arguments
`&(p..)` of the places the body reads and `&mut (q..)` of the places it
changes, the ghost `(t..)` and a proof of `holds`. A place the body both
reads and changes is among the `q`. The body reads a captured place `pi` as
the `i`th component of `s` and `qj` as the `j`th component of `x`.

r[elab.closure.facts]
`holds(g, s)` is the conjunction of the facts known where the closure is
written that mention, besides constants and declarations, only the contents
of the places the body reads and the ghost values. The caller proves it
there, and the body assumes it. Nothing is known in the body about a place
it changes beyond its type: each call may find it changed by the call
before.

r[elab.closure.value]
A `move` closure, or a value of a type that implements the trait of a
closure type, passed where that closure type is expected, is lent: its
struct `S` implements the trait with `Shared = S` and `Excl = ()` when the
body only reads its captures, and with `Shared = ()` and `Excl = S`
otherwise; `Ghost = ()` and `holds` is true. The argument is `&s` or
`&mut s`.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `core.syntax.statements` | The rvalue `\|x: M T, ..; y: A, ..\| s`, a closure, is withdrawn |
| `core.check.closure` | Withdrawn. A closure is elaborated by the `elab.closure` rules and the core checks the result as any generic function, implementation and call |
| `core.syntax.places` | `(p, ..)` reads "a tuple of places, only under `&` or `&mut` ([core.check.place-tuple](#tuples-of-places))" |
| `elab.table`, row "A closure" | "A struct with no fields, an implementation of the trait of its closure type, and the places it captures lent as two tuples of places ([elab.closure](#passing-and-calling-a-closure))" |
| `elab.table`, row "A generic function with trait bounds" | Also a function with a closure parameter, by [elab.closure.param](#passing-and-calling-a-closure) |
