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
The snapshot, the model and the `Held` of a trait value are values of opaque
logical types that depend only on the trait value type. Equal snapshots have
equal models. Nothing else is known about them. After a construction, and
after an exclusive or owning destructure ends, the content of the trait
value is a new term about which no fact is known.

## Construction

r[gen.any.construct]
`Any` and every alias of a trait value type are the constructor of that type,
called with one argument as a tuple struct's constructor is: `AnyShow(e)`.
Bare `Any(e)` requires an expected trait value type, from a type annotation,
a declaration, the type of a parameter at a call or the result type of the
enclosing function. The type of `e` must be the body with each bound type
name replaced by a type `C`, found by matching occurrences outside
projections. Each `C` must satisfy its bound where the constructor is
written: its implementations, its associated-type equalities, and `Discard`
unless the bound includes `?Discard`. The constructor takes `e` by value. It
is the type's only constructor.

r[gen.any.prebuilt]
Each hidden type `C` given to a constructor is prebuilt. A type is prebuilt
when it mentions no type introduced by a destructure, or when it is exactly
such a type. A type parameter is prebuilt only when its bound includes
`Prebuilt`. `Pair<T>` for a destructured `T` is not prebuilt, and neither is a
`move` closure that captures a value of such a type.

r[gen.any.keys]
Every `using` key and every type introduced by a destructure that a hidden
type `C` mentions must be mentioned by the trait value type itself, for
example through an associated-type equality such as `Needs = Alive(k)`.

## Destructuring

r[gen.any.destructure]
The pattern `Any(p)`, or `Alias(p)` for an alias, matches every value of a
trait value type and is irrefutable. It may appear in `let`, in `match` and
nested in other patterns. `Any::<T>(p)`, with one name for each binder in
order, also names the hidden types and logical values. The mode of the
scrutinee applies. By value, the trait value is consumed and `p` binds the
body. Under `&` or `&mut`, `p` binds aliases of the body by the alias rules
([values.alias](03-values-and-places.md)). In the scope of the binding,
each named or unnamed hidden type satisfies its bound, with the members,
contracts, laws and associated types the bound gives a type parameter.

r[gen.any.destructure.fresh]
A type a destructure introduces is distinct from every other type, including
the type introduced by another destructure of the same trait value. A name
in `Any::<..>` always introduces a new name. A name already in scope as a
type is rejected there.

r[gen.any.scope]
A type introduced by a destructure is in scope only until the end of the
block that contains the `let`, or of the `match` arm. After that, no type,
term, fact, capture or inferred type mentions it. A term mentions it if its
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
or a dictionary another trait value already refers to. Code checked with a
type introduced by a destructure, and every generic function reached from it
with that type among its arguments, directly or through other generic
functions, is compiled with dictionaries in every build profile. A
dictionary passed for a parameter bounded by `Prebuilt` is a constant or one
a trait value already refers to.
