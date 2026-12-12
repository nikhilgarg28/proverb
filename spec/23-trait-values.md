# 23. Trait values

These rules and the revisions of `gen.no-dyn` and `core.syntax.none` were
accepted with [RFC 0012](../design/rfcs/0012-trait-values.md) and amended by
[RFC 0053](../design/rfcs/0053-trait-values-amendment.md); `gen.any.type` was narrowed by
[RFC 0022](../design/rfcs/0022-trait-values-in-core.md), and the type's spelling with `->` is from
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md). They are not
yet implemented. Open questions about them are in
[issues/trait-values.md](../issues/trait-values.md).

## The type

r[gen.any.type]
`Any<|S: B| -> Body>` is a trait value type. The binder list holds one or more
names. Each is a runtime type with a bound, written as on a type parameter
and naming at least one trait, or an opaque logical parameter (`a: AllocId`,
`k: Lifetime`). `Body` is a runtime type in which every bound type name
occurs at least once outside a projection. A value of the type is a value of
`Body` with each name replaced by a type or logical value that satisfies its
bound, together with those types' implementations of their bounds. Two trait
value types are equal when their binders have the same bounds, with the same
traits, associated-type equalities and `?Discard` in any order and no
supertraits added, and their bodies are equal up to renaming the binders.
`Any` is a name in the prelude, not a keyword. A trait is not a type:
`Box<dyn Show>` and `Box<Show>` are rejected. A binder's bound names each
trait at most once: `Any<|S: Into<A> + Into<B>| -> Box<S>>` is rejected; a
trait that has both as supertraits can be bounded instead.

r[gen.any.layout]
The body holds no bound type name inline, after each associated type that
the bound fixes by an equality is replaced by its definition. "Holds
inline" is the relation of the finite-types rule (`types.decl.finite`,
RFC 0045): a type holds itself inline; a tuple, an array and a slice hold
their parts inline; a struct, enum or union `S<A..>` holds inline the
arguments for the parameters that the declaration `S` holds inline, which
are computed to a fixed point over the declarations; `Ptr<T>`, function
types and logical fields hold nothing inline; an associated type holds
every part of its arguments inline. A trait value type holds inline what
its body holds inline. The size, alignment and drop of a type depend only
on the types it holds inline; a change to the language that made them
depend on anything else would have to revise this rule. Proofs,
permissions and logical values never count. A hidden type is sized. A
trait value type whose body does not meet this is rejected.

r[gen.any.class]
A trait value type has exactly the classes its body has when each bound
type name is a type parameter so bounded. A bound type name is `Discard`
unless its bound includes `?Discard`.

r[gen.any.model]
The snapshot and the model of a trait value are values of opaque logical
types that depend only on the trait value type. Equal snapshots have equal
models. Nothing else is known about them. After a construction, and
after an exclusive or owning destructure ends, the content of the trait
value is a new term about which no fact is known. As after any write, facts
about the earlier content, and snapshots captured before the destructure,
remain true of that earlier content.

r[gen.any.held]
The `Held` of a trait value type `Any<|S: B| -> Body>` is the logical trait
value type `Any<|S: B| -> Held<Body>>`, with the same binders and bounds. The
`Held` of a trait value built as `Any(e)` is `Any(held!(e))`, with the same
witnesses. In erased code the constructor and the destructuring pattern
apply to it as to a trait value, with `gen.any.construct`, `gen.any.keys`,
`gen.any.destructure`, `gen.any.destructure.fresh` and `gen.any.scope`.
`gen.any.layout` and `gen.any.compile` do not apply: it has no runtime
representation. `gen.any.closed` applies: what a logical trait value
may hide is what a trait value may hide. Its classes follow `gen.any.class`. So
`abandon` of a cell holding a trait value returns a value that erased code
can take apart, and the `Held` of each hidden type is then discarded if its
bound makes it `Discard`, or ended through its bound, for example by
`Dissolve`.

```
type Node<a: AllocId> = Any<|S: Show| -> BoxIn<a, S>>;

logic fn dissolve_node<a: AllocId>(h: Held<Node<a>>, book: &mut Book<a>)
    gives(@(final!(book).outstanding() + 1 === book.outstanding()))
{
    let Any::<S>(b) = h;                       // Held<BoxIn<a, S>>
    let inner = abandon(b.ptr) # (b.cell);     // Held<S>: S is Discard, so it may be dropped
    book.free(b.block, as_bytes(..));          // accept
}
```

## Construction

r[gen.any.construct]
`Any` and every alias of a trait value type are the constructor of that type,
called with one argument as a tuple struct's constructor is: `AnyShow(e)`. `Any`
written with its type argument, `Any<|S: Show| -> Box<S>>(e)`, is the
constructor of that type and needs no expected type.
Bare `Any(e)` requires an expected trait value type, from a type annotation,
a declaration, the type of a parameter at a call or the result type of the
enclosing function. The type of `e` must be the body with each binder
replaced by a witness: a type `C` for a type binder, or a logical value for a
logical binder, each found by matching occurrences outside projections. Each
type witness must satisfy its bound where the constructor is written: its
implementations, its associated-type equalities, and `Discard` unless the
bound includes `?Discard`. A witness that is exactly a type introduced by a destructure satisfies a trait of the bound only when that trait is a trait of the bound it was destructured with, or a supertrait of one. The constructor takes `e` by value. It is the
type's only constructor.

r[gen.any.closed]
An *open name* is a type variable, a const parameter or a logical
variable, other than a parameter whose bound includes `Closed` and a
logical result that its function declares `Closed`. So a `using` key, a
type or logical value introduced by a destructure, a parameter of a
closure, a named logical result of a call, a name bound by a pattern or
by matching a proof, a parameter of an enclosing function, implementation
or trait, and the `Self` of a trait are open names. `Self` in an
implementation stands for the implementing type. A named constant is not
a variable.

A type or a logical term *mentions* a name that occurs in it after type
aliases are expanded and each associated type whose definition is known
is replaced by it; no rewrite is applied first. A logical variable bound
to a term mentions what the term mentions. A closure type mentions what
its captures' types and its body mention. A type or logical value is
*closed* when it mentions no open name.

`Closed` is the class of closed types and closed values. The bound of a
type parameter, a const parameter or a logical parameter may include it,
and it is checked where the declaration is instantiated: the argument is
closed. A function may declare a named logical result `Closed`; each
value it returns for that result is then closed, and a trusted declaration
that says so is trusted for it. The own parameters of a trait's method
are not bounded `Closed`.

Each type witness `C` given to a constructor is exactly a type introduced
by a destructure, or mentions no open name that is a type variable or a
const parameter. `Pair<T>` for a destructured `T` is not a witness, and
neither is a `move` closure that captures a value of such a type.

r[gen.any.keys]
Every open logical name (`gen.any.closed`) that a type witness mentions
must be mentioned by the trait value type being constructed, for example
through an associated-type equality such as `Needs = Alive(k)`. When a
type witness is exactly a type introduced by a destructure, the open
names it stands for are instead those of the trait value type it came
from, so hiding it again is allowed while the names it may carry stay
visible. The witness of a logical binder is exactly a logical value
introduced by a destructure, which likewise stands for the open names of
the trait value type it came from, or a closed logical value.

## Destructuring

r[gen.any.destructure]
The pattern `Any(p)`, or `Alias(p)` for an alias, matches every value of a
trait value type and is irrefutable. It may appear in `let`, in `match` and
nested in other patterns. `Any::<T>(p)`, with one name for each binder in
order, or `Alias::<T>(p)` after an alias and its own type arguments
([syntax.any.pattern](57-proposed-trait-value-syntax.md)), also names the hidden types and logical values; `_` leaves one
unnamed. The mode of the scrutinee applies. By value, the trait value is
consumed and `p` binds the body. Under `&` or `&mut`, `p` binds aliases of the body by the alias rules
([values.alias](03-values-and-places.md)). In the scope of the binding,
each named or unnamed hidden type satisfies its bound, with the members,
contracts, laws and associated types the bound gives a type parameter, and
each hidden logical value is a logical variable of its declared type.

r[gen.any.destructure.fresh]
A type a destructure introduces is a new type: it is not known to equal any
other type, including the type introduced by another destructure of the same
trait value, and no fact that it differs from one is known either. A
logical value it introduces is a new logical variable, of which nothing is
known beyond its type. A name in `Any::<..>` always introduces a new name. A
name already in scope as a type or logical value is rejected there.

r[gen.any.scope]
A type or logical value introduced by a destructure is in scope only until
the end of the block that contains the `let`, or of the `match` arm. After
that, no type, term, fact, capture or inferred type mentions it. A term mentions it if its
type does or if it uses one of its members. A `move` closure mentions it if a
capture's type or its body does. The facts known after the scope are those
known before it, those established in it that mention neither the type nor
a name local to the scope, and the propositions of proofs that leave it. No
other consequence of a fact that mentions it is kept. Every linear value and
permission whose type mentions it is consumed in its scope. A `return`, or
the tail of a function body, inside the scope discharges the function's
`gives` before the scope ends.

r[gen.any.fn-address]
A function address whose type or generic arguments mention a type introduced
by a destructure is rejected.

r[gen.any.fn-type]
A trait value's body holds no bound type name at a call boundary, after
each associated type that the bound fixes by an equality is replaced by its
definition. A function pointer type, `extern fn` type included, holds at a
call boundary its call boundary (`fn.pointer.generic`). A struct, enum or
union `S<A..>` holds at a call boundary what each of its arguments holds at
a call boundary, and every name held inline by an argument for a parameter
that a field type of the declaration `S` holds at a call boundary, computed
to a fixed point over the declarations. `Ptr<T>`, a tuple, an array and a
slice hold at a call boundary what their parts hold there; a trait value
type holds what its body holds; an associated type holds every name its
arguments mention. Logical fields, proofs and permissions never count. A
trait value type whose body does not meet this is rejected.

```
type Maker = Any<|S: Show| -> fn() -> S>;               // rejected
type Maybe = Any<|S: Show| -> Option<fn() -> S>>;       // rejected
struct Visit<T> { at: Ptr<T>, f: fn(&T) -> u32 }
type Visitor = Any<|S: Show| -> Visit<S>>;              // accepted: by address
```

r[gen.any.no-impl]
A trait value type implements no trait except `Model`, with the model of
`gen.any.model`, and a derived trait through its one blanket implementation
([gen.impl.no-blanket](07-generics.md)). No implementation may name a trait
value type. Its bound's methods are reached only by destructuring.

## Compilation

r[gen.any.compile]
A trait value is represented by the erased value of its body and, for
each type binder and each trait of its bound, the address of the witness's
member table for that trait. From a member table the tables of the
trait's supertraits and of the bounds on its associated types are
reachable, and from the trait value the type record of each witness is
reachable. The layout is otherwise implementation-defined. A destructure
is compiled once: in its scope a hidden type is compiled as a type
parameter of a shared body is
([elab.dictionary](17-generic-declarations.md)), with its tables and record
read from the trait value. Drop glue for a trait value passes them to the
drop glue of its body. Every table and record a trait value refers to is
a static. A generic declaration is compiled once for each list of
arguments of its parameters whose bound includes `Closed`, in every
build profile; those arguments are closed. Code whose type arguments
mention a type introduced by a destructure is shared in those arguments,
in every build profile.
