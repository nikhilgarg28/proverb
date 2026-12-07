# 23. Trait values (proposed)

These rules and the marked revisions of `gen.no-dyn` and `core.syntax.none`
are proposed by [RFC 0012](../design/rfcs/0012-trait-values.md). They are not
accepted or implemented. Open questions about them are in
[issues/trait-values.md](../issues/trait-values.md).

## The type

r[gen.any.type]
`Any<|S: B| Body>` is a trait value type. The binder list holds one or more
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
`Box<dyn Show>` and `Box<Show>` are rejected.

r[gen.any.layout]
The body's runtime layout does not depend on any bound type name `S`. That
holds when every occurrence of `S` in the body's runtime part is an argument
in a position its type declares `LayoutIndependent`
(`gen.any.layout.marker`). Proofs, permissions and logical values never
count. A hidden type is sized. A trait value type whose body does not meet
this is rejected.

r[gen.any.layout.marker]
A struct or enum declares that its runtime layout does not depend on a type
parameter `P` with `#[derive(LayoutIndependent(P))]`. The declaration is
checked against the type's own runtime fields: each field's type mentions `P`
only where that type is itself `LayoutIndependent`. The built-in `Ptr` is
`LayoutIndependent` in its parameter. The standard `Box`, `BoxIn`, `Ref`,
`RefMut`, `Vec` and `VecIn` declare it for their element parameter. A
parameter that occurs only in erased fields may be declared.

```
#[derive(LayoutIndependent(T))]
struct Handle<a: AllocId, T> { at: Addr, tok: PointsTo<T>(at) }    // accept: one address at run time

#[derive(LayoutIndependent(T))]
struct Inline<T> { x: T }                                          // reject: gen.any.layout.marker
```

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
The `Held` of a trait value type `Any<|S: B| Body>` is the logical trait
value type `Any<|S: B| Held<Body>>`, with the same binders and bounds. The
`Held` of a trait value built as `Any(e)` is `Any(held(e))`, with the same
witnesses. In erased code the constructor and the destructuring pattern
apply to it as to a trait value, with `gen.any.construct`, `gen.any.keys`,
`gen.any.destructure`, `gen.any.destructure.fresh` and `gen.any.scope`.
`gen.any.layout`, `gen.any.prebuilt` and `gen.any.compile` do not apply: it
has no runtime representation. Its classes follow `gen.any.class`. So
`abandon` of a cell holding a trait value returns a value that erased code
can take apart, and the `Held` of each hidden type is then discarded if its
bound makes it `Discard`, or ended through its bound, for example by
`Dissolve`.

```
type Node<a: AllocId> = Any<|S: Show| BoxIn<a, S>>;

logic fn dissolve_node<a: AllocId>(h: Held<Node<a>>, book: &mut Book<a>)
    gives(@(final(book).outstanding() + 1 === book.outstanding()))
{
    let Any::<S>(b) = h;                       // Held<BoxIn<a, S>>
    let inner = abandon(b.ptr) # (b.cell);     // Held<S>: S is Discard, so it may be dropped
    book.free(b.block, as_bytes(..));          // accept
}
```

## Construction

r[gen.any.construct]
`Any` and every alias of a trait value type are the constructor of that type,
called with one argument as a tuple struct's constructor is: `AnyShow(e)`.
Bare `Any(e)` requires an expected trait value type, from a type annotation,
a declaration, the type of a parameter at a call or the result type of the
enclosing function. The type of `e` must be the body with each binder
replaced by a witness: a type `C` for a type binder, or a logical value for a
logical binder, each found by matching occurrences outside projections. Each
type witness must satisfy its bound where the constructor is written: its
implementations, its associated-type equalities, and `Discard` unless the
bound includes `?Discard`. The constructor takes `e` by value. It is the
type's only constructor.

r[gen.any.prebuilt]
Each type witness `C` given to a constructor is one of: exactly a type
introduced by a destructure; or a type that mentions no type introduced by a
destructure and no type parameter except parameters whose bound includes
`Prebuilt`. `Prebuilt` is a class: a type has it when it mentions no type
introduced by a destructure, no `using` key and no type parameter whose
bound does not include `Prebuilt`. It is checked where a generic declaration
is instantiated. `Pair<T>` for a destructured `T` is not a witness, and
neither is a `move` closure that captures a value of such a type. `Keep<k>`
for a `using` key `k` is not `Prebuilt`.

r[gen.any.keys]
Every dependency of a witness must be mentioned by the trait value type
being constructed, for example through an associated-type equality such as
`Needs = Alive(k)`. The dependencies of a type are the `using` keys and the
types introduced by a destructure that it mentions. When the witness is
exactly a type introduced by a destructure, its dependencies are instead
those of the trait value type it came from, so hiding it again is allowed
while the keys it may carry stay visible. A `using` key cannot be the
witness of a logical binder.

## Destructuring

r[gen.any.destructure]
The pattern `Any(p)`, or `Alias(p)` for an alias, matches every value of a
trait value type and is irrefutable. It may appear in `let`, in `match` and
nested in other patterns. `Any::<T>(p)`, with one name for each binder in
order, also names the hidden types and logical values; `_` leaves one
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

r[gen.any.no-impl]
A trait value type implements no trait except `Model`, with the model of
`gen.any.model`, and a derived trait through its one blanket implementation
([gen.impl.no-blanket](07-generics.md)). No implementation may name a trait
value type. Its bound's methods are reached only by destructuring.

## Compilation

r[gen.any.compile]
A trait value is represented by the erased value of its body and one
dictionary address for each trait of each binder's bound. A dictionary holds
the members of its trait, with every generic method compiled with
dictionaries, the addresses of its supertraits' dictionaries, the
dictionaries that the trait's associated-type bounds require, the layout and
drop of the hidden type, and the layout and drop of each associated type the
bound does not fix. Every dictionary a trait value refers to is a constant
or a dictionary another trait value already refers to. The layout of a
dictionary is implementation-defined. Code checked with a
type introduced by a destructure, and every generic function reached from it
with that type among its arguments, directly or through other generic
functions, is compiled with dictionaries in every build profile. A
dictionary passed for a parameter bounded by `Prebuilt` is a constant. A
generic function that constructs a trait value whose witness mentions a type
parameter is specialized in every build profile, so the witness's dictionary
is a constant.
