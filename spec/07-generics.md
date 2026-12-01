# 7. Generics and interfaces

## Interfaces

r[gen.interface]
An interface declares members: runtime functions, logic functions, and
associated types. A type parameter may be bounded by interfaces:
`fn max<T: Ord>(..)`.

r[gen.param.scope]
Every generic parameter is in scope throughout its generic parameter
list, including bounds before that parameter's declaration. Mutually
referring bounds still have to satisfy type well-formedness checks.
Ordinary value parameters and dependent fields retain their earlier-only
scope; a generic name is resolved in the namespace required by its use.

r[gen.interface.members]
An interface implementation supplies only members declared by that
interface. Helpers belong in ordinary implementations or declarations
outside the interface member list. Required, default and logical members
and associated types inherit the interface's visibility under
`mod.vis.interface`.

r[gen.interface.super]
An interface may build on others: `interface Eq: PartialEq`. A type that
implements it must implement those, and a bound by it gives their members.
A bound may name several interfaces: `I: Net + Sleep`.

r[gen.interface.assoc-bound]
An interface that builds on another may bound that interface's associated
type: `interface PartialEq: Model where ModelOf<Self>: PartialEquiv`.

r[gen.interface.laws]
An interface may declare laws. A law is a member that is a logic fn
returning a proof. An implementation must define it, which means proving it.
Generic code uses a law by calling it: `T::trans(a, b, c, ab, bc)`.

```
interface TotalOrder: Equiv {                        // implemented by logical types
    logic fn le(a: Self, b: Self) -> Prop;
    logic fn le_refl(a: Self) -> @(le(a, a));
    logic fn le_trans(a: Self, b: Self, c: Self, ab: @(le(a, b)), bc: @(le(b, c))) -> @(le(a, c));
    logic fn le_total(a: Self, b: Self) -> @(le(a, b) || le(b, a));
    logic fn le_antisym(a: Self, b: Self, ab: @(le(a, b)), ba: @(le(b, a))) -> @(a == b);
}

interface Ord: Eq where ModelOf<Self>: TotalOrder {  // implemented by runtime types
    fn cmp(&self, other: &Self) -> (o: Ordering)
        gives(@(o !== Greater <==> self <= other), @(o === Equal <==> self == other));
}

impl Ord for u32 {
    fn cmp(&self, other: &u32) -> Ordering { .. }    // no law to prove here: the laws are Nat's
}
```

r[gen.interface.contract]
A runtime member's contract in the interface is the contract generic code
relies on. An implementation's member must satisfy it.

r[gen.interface.logical]
An interface may take a logical parameter of an opaque type, as a struct
may. `interface Allocator<by: AllocId>` is implemented by an allocator for
its own identity, and a bound `A: Allocator<a>` asks for an allocator of
identity `a`.

r[gen.interface.default]
An interface method may have a body. An implementation may leave such a
method out, and then has the body with `Self` as its type. The body is
checked once, with `Self` abstract, against the method's declared contract,
using the interface's methods, contracts and laws.

r[gen.interface.default.override]
An implementation may define a method that has a default. Its definition is
checked against the declared contract, as for any method.

r[gen.interface.default.contract]
A caller knows the declared contract of an interface method and never its
body, whether or not the type is known and whether or not it defines the
method itself.

```
interface Iterator {
    type Item;
    type Needs;
    fn next(&mut self) -> Option<Item> needs(&Needs);

    fn filter<F: Pred<Item>>(self, f: F) -> Filter<Self, F> { Filter { it: self, f } }
}
```

r[gen.interface.perm]
An associated type may be a permission type, and a method may need it. An
implementation says which permissions its method borrows.

```
interface Iterator {
    type Item;
    type Needs;
    fn next(&mut self) -> Option<Item> needs(&Needs);
}
```

A function generic in such an interface states the need:
`fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs)`.

## Implementations

r[gen.impl]
Implementations are nominal and explicit: `impl Ord for u32 { .. }`.
Nothing implements an interface by having the right members.

r[gen.impl.conditional]
An implementation may be conditional on bounds:
`impl<T: Eq> Eq for Vec<T> { .. }`.

r[gen.impl.no-blanket]
There are no general blanket implementations (`impl<T: A> B for T`). The one
exception is a *derived interface*: an interface declared with exactly one
blanket implementation, which no other implementation may add to.

r[gen.impl.coherence]
An implementation lives in the module of the interface or the module of the
type. At most one implementation of an interface exists for a type.

r[gen.impl.no-specialization]
There is no specialization: no implementation overrides another.

## Associated types

r[gen.assoc]
An associated type is sugar for an implicit type parameter of the interface
that the implementation determines. It may take logical parameters
(`type Inside<k: Key>`) and takes no type parameters. It is never
used to select an implementation. It may be constrained equal to an ordinary
type, or bounded as [gen.interface.assoc-bound](#interfaces) allows.

## Not in the first version

r[gen.no-dyn]
There are no interface values: no dynamic dispatch through an interface.

## Compilation of generics

r[gen.compile]
A generic function has one meaning under two strategies. A development
build passes interface dictionaries; a release build specializes. The ABI is
the same. Code is checked against the signatures of what it uses
([mod.check](16-modules.md)), so a change to a function's body does not
recheck its callers.

## Standard interfaces

r[gen.std.logical]
Relations on logical types are interfaces whose members are logic fns.

| Interface | Members and laws |
|---|---|
| `PartialEquiv` | `equiv(a, b) -> Prop`; symmetric and transitive. It is what `==` means on the type |
| `Equiv: PartialEquiv` | Reflexive as well |
| `TotalOrder: Equiv` | `le(a, b) -> Prop`; a total order whose two-way case is `equiv` |

The laws hold of every value of the logical type, not only of models that
some runtime value has. `Int`, `Nat`, `Bool` and the bounded integers
implement them with `equiv` as `===`. A compound logical type lifts its
components' relations where it implements them: two `Seq`s are equivalent
when they have one length and equivalent elements.

r[gen.std]
The standard interfaces for runtime types state their laws against the
model, so that library code relies on them by proof and not by convention.
A runtime interface holds a method and its contract; the laws are those of
the model's relation and are proved once, on the model type.

| Interface | Builds on | Contract |
|---|---|---|
| `PartialEq` | `Model`, with `ModelOf<Self>: PartialEquiv` | `eq(&self, other)` returns whether the models are equivalent: `r <==> self == other` |
| `Eq` | `PartialEq`, with `ModelOf<Self>: Equiv` | Nothing more to run |
| `Ord` | `Eq`, with `ModelOf<Self>: TotalOrder` | `cmp` agrees with the model's order, and is `Equal` exactly when the models are equivalent |
| `PartialOrd` | `PartialEq` | `partial_cmp` agrees with a partial order on the model |
| `Clone` | `Model` | The clone's model is the same as the original's: `r === self` |
| `Hash` | `Model` | A logic fn `trace` gives the sequence of events a model feeds to a hasher. `hash` feeds exactly that, and equivalent models have the same trace |

`a == b` in runtime code calls `PartialEq::eq`. `Clone` promises the model,
not the snapshot: a cloned vector may have another capacity. Unequal models
may have equal traces. Floats implement `PartialEq` and `PartialOrd` and
neither `Eq` nor `Ord`; their model is opaque in the logic.

r[gen.std.iter]
The interfaces of iteration, which `for` uses
([ops.for.iter](06-operations.md)):

```
interface Iterator {
    type Item;
    type Needs;
    fn next(&mut self) -> Option<Item> needs(&Needs);
}

interface Iterate {                                // by shared reference
    type Iter<k: Lifetime>: Iterator;
    fn iter<k: Lifetime>(self: Ref<k, Self>) -> Iter<k> needs(&Alive(k));
}

interface IterateMut {                             // by exclusive reference
    type IterMut<k: Lifetime>: Iterator;
    fn iter_mut<k: Lifetime>(self: RefMut<k, Self>) -> IterMut<k> needs(&Alive(k));
}

interface Consume {                                // by value
    type IntoIter: Iterator;
    fn into_iter(self) -> IntoIter;
}
```

*(informative)* For `Vec<T>`, `Iter<k>` yields `Ref<k, T>`, `IterMut<k>`
yields `RefMut<k, T>` and `IntoIter` yields `T`. An adapter is a struct
that holds an iterator and a `move` closure, and its `Needs` is the tuple
of theirs. Adapters and reductions are default methods of `Iterator`.

r[gen.std.map]
A runtime map or set keyed by `K` has a logical map as its model whose keys
are compared by the equivalence of `ModelOf<K>`.

## Deriving

r[gen.derive]
`#[derive(A, B)]` on a struct or enum asks for implementations of the
interfaces named. It is not a macro and runs no code when the program is
compiled. A derivable interface is one whose library declares how an
implementation follows from a type's shape.

r[gen.derive.shape]
The compiler gives each struct and enum a *shape*: a type built from `Unit`,
`Pair<A, B>` for one field and then the rest, `Either<A, B>` for one variant
or the others, and wrappers `Field<name, A>` and `Variant<name, A>` that
carry names as constants. It gives a view of a value as its shape, by
value and by `&`, with a proof that nothing is lost either way.

r[gen.derive.shape.borrowed]
A shape's layout is not the layout of the type it describes, so a shape by
`&` is not a place of the shape type. It is used only through projections
the compiler supplies, each an accessor into the original place: the first
field and the rest of a `Pair`, the content of a `Field` or a `Variant`,
and a test with the two contents of an `Either`. No copy is made.

r[gen.derive.shape.no-mut]
There is no shape by `&mut`. An interface whose method takes `&mut self` is
not derived.

```
struct Point { x: i32, y: i32 }
// shape: Pair<Field<"x", i32>, Pair<Field<"y", i32>, Unit>>
```

r[gen.derive.impl]
An interface is made derivable by implementing it for the shape types and
writing one `derive impl`, which says how the implementation for a type
follows from the one for its shape. A `derive impl` applies only to a type
that names the interface in `#[derive]`, so coherence is unaffected.

```
impl<A: Clone, B: Clone> Clone for Pair<A, B> { .. }           // with its contract proved, once

derive impl<T: Shaped> Clone for T where ShapeOf<T>: Clone {
    fn clone(&self) -> T { T::from_shape(self.shape().clone()) }
}
```

r[gen.derive.model]
`#[derive(Model)]` states that a type's model is its structural model
([types.logical.model.structural](02-types.md)). It changes nothing: a type
without it and without an implementation of `Model` has the same model. It
is written to make the choice visible, and before `#[model(derive(..))]`.

r[gen.derive.model.relations]
`#[model(derive(PartialEquiv, Equiv))]` asks for those implementations on
the structural model. Without it the structural model has no `==`. A type with a hand-written model uses the implementations its
model type already has.

```
#[derive(Model, PartialEq, Eq, Clone)]
#[model(derive(PartialEquiv, Equiv))]
struct Point { x: u32, y: u32 }
// ModelOf<Point> is a logical struct { x: Nat, y: Nat } with field-wise ==.
// Point's derived eq compares field by field, and is checked to agree with it.
```

r[gen.derive.checked]
A derived implementation is checked like a written one. A derived
`PartialEq` must meet `PartialEq`'s contract against the type's model. It
does when the model and its relation are derived too, since all three
follow the same shape. With a hand-written model it may not, and the
derive is then rejected: a derived `==` on a vector's fields would compare
capacity, which its model does not have.
