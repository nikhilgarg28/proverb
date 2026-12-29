# 7. Generics and traits

## Traits

r[gen.trait]
A trait is declared with the keyword `trait`: `trait Ord: Eq { .. }`. It
declares members: runtime functions, logic functions, and associated
types. A type parameter may be bounded by traits:
`fn max<T: Ord>(..)`.

r[gen.param.scope]
Every generic parameter is in scope throughout its generic parameter
list, including bounds before that parameter's declaration. Mutually
referring bounds still have to satisfy type well-formedness checks.
Ordinary value parameters and dependent fields retain their earlier-only
scope; a generic name is resolved in the namespace required by its use.

r[gen.trait.members]
A trait implementation supplies only members declared by that
trait. Helpers belong in ordinary implementations or declarations
outside the trait member list. Required, default and logical members
and associated types inherit the trait's visibility under
`mod.vis.trait`.

r[gen.trait.super]
A trait may build on others: `trait Eq: PartialEq`. A type that
implements it must implement those, and a bound by it gives their members.
A bound may name several traits: `I: Net + Sleep`. A supertrait may
also be a positive compiler-checked bound on types, such as `Copy`.
Check it at every implementation, even an unused one. A bound by the
trait supplies that requirement transitively, with all the restrictions
of the same bound written directly.

r[gen.trait.assoc-bound]
A trait that builds on another may bound that trait's associated
type: `trait PartialEq: Model where ModelOf<Self>: PartialEquiv`.

r[gen.trait.laws]
A trait may declare laws. A law is a member that is a logic fn
returning a proof. An implementation must prove it for every instance
covered by the
member's conditions, subject to `gen.trait.default` and `gen.trait.omission`.
Generic code uses a law by calling it: `T::trans(a, b, c, ab, bc)`.

```
trait PartialOrder: PartialEquiv {
    logic fn le(a: Self, b: Self) -> Prop;
    logic fn le_trans(a: Self, b: Self, c: Self, ab: @(Self::le(a, b)), bc: @(Self::le(b, c))) -> @(Self::le(a, c));
    logic fn le_antisym(a: Self, b: Self, ab: @(Self::le(a, b)), ba: @(Self::le(b, a))) -> @(a == b);
    logic fn le_of_equiv(a: Self, b: Self, eq: @(a == b)) -> @(Self::le(a, b) && Self::le(b, a));
}
```

See [the order signatures](logical.md) for the total extension and
the runtime members that establish the correspondence on each call.

r[gen.trait.contract]
A trait member's signature is the signature every caller sees, including
concrete calls. An implementation matches its parameter/result types,
modes, generic bounds, `needs` and `gives` exactly after Self/associated
substitution and consistent parameter renaming, and its body is checked
against that contract. Each supplied method repeats its declared
method conditions after substitution, even if the implementation
already implies them. Omission, addition and strengthening of conditions
are errors. A stronger public guarantee or weaker public
requirement belongs to a separate ordinary method. Elaboration does not
adapt a differing source contract into the trait contract.

r[gen.trait.logical]
A trait may take a logical parameter of an opaque type, as a struct
may. `trait Allocator<by: AllocId>` is implemented by an allocator for
its own identity, and a bound `A: Allocator<a>` asks for an allocator of
identity `a`.

r[gen.trait.default]
A trait method may have a body. An implementation may leave such a
method out, and then has the body with `Self` as its type. The body is
checked once, with `Self` abstract, against the method's declared contract,
using the trait's methods, contracts and laws.

r[gen.trait.default.override]
An implementation may define a method that has a default. Its definition is
checked against the declared contract, as for any method.

r[gen.trait.default.contract]
A caller knows a trait method by its declared contract. Its logical body is
available only through an explicit opening authorized by chapter 22; a
concrete receiver alone grants no opening. Inherited defaults stay opaque.
This is a proposed revision under RFC 0008.

```
trait Iterator {
    type Item;
    type Needs;
    fn next(&mut self) -> Option<Item> needs(&Needs);

    fn filter<F: Pred<Item>>(self, f: F) -> Filter<Self, F> { Filter { it: self, f } }
}
```

r[gen.trait.perm]
An associated type may be a permission type, and a method may need it. An
implementation says which permissions its method borrows.

```
trait Iterator {
    type Item;
    type Needs;
    fn next(&mut self) -> Option<Item> needs(&Needs);
}
```

A function generic in such a trait states the need:
`fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs)`.

## Implementations

r[gen.impl]
Implementations are nominal and explicit: `impl Ord for u32 { .. }`.
Nothing implements a trait by having the right members.

r[gen.impl.conditional]
An implementation may be conditional on bounds:
`impl<T: Eq> Eq for Vec<T> { .. }`.

r[gen.impl.no-blanket]
There are no general blanket implementations (`impl<T: A> B for T`). The one
exception is a *derived trait*: a trait declared with exactly one
blanket implementation, which no other implementation may add to.

*(informative)* Every type has a derived trait's members, from its one
implementation, so a call of one has nothing to select: it calls that implementation's
function at the receiver's type (`p.lend()`, [life.lend](10-lifetimes.md)).
The implementation reaches the core as an inherent one would, and the
core has no blanket implementation to check.

r[gen.impl.coherence]
Proposed ownership revision by RFC 0006: an implementation satisfies the ordered
local-type test in mod.coherence.orphan. Implementations of one trait may not have
overlapping receiver and ordinary trait-argument patterns, ignoring logical
indices. Different bounds, associated outputs or logical inequality proofs do not
separate overlapping heads. The frontend diagnoses overlap across the selected
build graph before bodies are checked, and the core checks it independently even
without a use. Applying the unique candidate still requires all bounds and logical-
index constraints. Ownership does not waive trait laws, no-blanket restrictions or
the ban on specialization. Associated item definitions do not select an impl.

r[gen.impl.no-specialization]
There is no specialization: no implementation overrides another.

## Associated types

r[gen.assoc]
An associated type is sugar for an implicit type parameter of the trait
that the implementation determines. It may take logical parameters
(`type Inside<k: Key>`) and takes no type parameters. Its logical
arguments are part of the type: `<S as Scope>::Inside<{k}>` and
`<S as Scope>::Inside<{j}>` are one type only when `k` and `j` are the same
term, as for the logical arguments of a struct. It is never
used to select an implementation. It may be constrained equal to an ordinary
type, or bounded as [gen.trait.assoc-bound](#traits) allows.

r[gen.assoc.discard]
An associated type is Discard unless declared `type N: ?Discard`. The
marker permits linear instantiations and requires generic uses to consume,
return or lawfully transfer such values, never abandon or overwrite them.
An unmarked associated type cannot be implemented by a linear type. This
rule introduces neither type-parameterized associated types nor Try semantics.

## Not in the first version

r[gen.no-dyn]
A trait is not a type. The trait values are the values of the types
`Any<|S: B| -> Body>` ([gen.any.type](23-trait-values.md)).

## Compilation of generics

r[gen.compile]
A generic function has one meaning under two strategies. A development
build passes trait dictionaries; a release build specializes. The ABI is
the same. Code is checked against the signatures of what it uses
([mod.check](16-modules.md)), except for explicit proof-body dependencies
under chapter 22 (proposed by RFC 0008). Calls alone remain signature-only
in both profiles; specialization grants no additional proof visibility.

## Standard traits

r[gen.std.logical]
Relations on logical types are traits whose members are logic fns.

| Trait | Members and laws |
|---|---|
| `PartialEquiv` | `equiv(a, b) -> Prop`; symmetric and transitive. It is what `==` means on the type |
| `Equiv: PartialEquiv` | Reflexive as well |
| `PartialOrder: PartialEquiv` | `le(a, b) -> Prop` is transitive. Both directions hold together exactly when `a == b`. |
| `TotalOrder: Equiv + PartialOrder` | The inherited relation is total. It is reflexive by equivalence. |

The laws hold of every value of the logical type, not only of models that
some runtime value has. `Int`, `Nat`, `Bool` and the bounded integers
implement them with `equiv` as `===`. A compound logical type lifts its
components' relations where it implements them: two `Seq`s are equivalent
when they have one length and equivalent elements.

r[gen.std]
Runtime traits state contracts on methods. Comparison laws are proved
on the model type. A law that constrains representation can also relate
snapshots, as in `Clone::copy_exact`.

| Trait | Builds on | Contract |
|---|---|---|
| `PartialEq` | `Model`, with `ModelOf<Self>: PartialEquiv` | `eq(&self, other)` returns whether the models are equivalent: `r <==> self == other` |
| `Eq` | `PartialEq`, with `ModelOf<Self>: Equiv` | Nothing more to run |
| `Ord` | `Eq + PartialOrd`, with `ModelOf<Self>: TotalOrder` | `cmp` agrees with the model's order, and is `Equal` exactly when the models are equivalent |
| `PartialOrd` | `PartialEq`, with `ModelOf<Self>: PartialOrder` | `partial_cmp` and the four comparisons agree with the model relation (`gen.std.compare`) |
| `Clone` | `Model` | The clone preserves the model (`r === self`). Under `Self: Copy` it also preserves the snapshot (`snap!(r) === snap!(self)`). |
| `Hash` | `Model` | A logic fn `trace` gives the sequence of events a model feeds to a hasher. `hash` feeds exactly that, and equivalent models have the same trace |

`a == b` in runtime code calls `PartialEq::eq`. **Amendment
in [RFC 0177](../design/rfcs/0177-clone-copy-snapshots.md).** The
extra guarantee belongs to the result of `Clone::clone` itself. It applies
equally to handwritten and generated implementations, even for a custom
model that omits a field. A caller knowing only `T: Clone` can rely on
model identity. A caller also knowing `T: Copy` can prove snapshot identity
of that same result. A cloned vector may still have another capacity.
Unequal models may have equal traces. Floats implement `PartialEq` and `PartialOrd` and
neither `Eq` nor `Ord`; their model is opaque in the logic.

r[gen.std.compare]
For operands with models `a` and `b`, let `p` mean `le(a,b)` and `q`
mean `le(b,a)` from the model's single `PartialOrder`. Each result of
`partial_cmp` establishes the corresponding row, including the equality
fact. Each implementation proves the contract for every return.

| Result | p | q | a == b |
|---|---|---|---|
| `Some(Less)` | true | false | false |
| `Some(Equal)` | true | true | true |
| `Some(Greater)` | false | true | false |
| `None` | false | false | false |

The Boolean results of `lt`, `le`, `gt` and `ge` are respectively
equivalent to `p && !(a == b)`, `p`, `q && !(a == b)` and `q`.
An incomparable pair makes all four false. For `Ord`, `cmp` establishes
the same facts as the row for its result wrapped in `Some`. Totality
excludes `None`. The two returned orderings must agree for the same
operand models. This follows from the two contracts and requires no
further implementation member. Equivalence need not be model identity.

r[gen.std.equality]
Tuples of up to 12 components ([gen.std.tuple-impl](#gen.std.tuple-impl)),
arrays, slices, `Option` and `Result` implement `PartialEq` when
every component type does, and `Eq` when every component does. The bounds
apply even to empty aggregates and payload-free variants. Equality compares
corresponding components and, for slices, length; enum variants must match
before their payloads are compared. It compares models through their
relations, not padding, storage identity or raw bytes. Comparisons are
same-type and borrow both operands. User types need an explicit or checked
derived implementation.

r[gen.std.ordering]
Those same aggregates, tuples again only up to 12 components, conditionally
implement `PartialOrd` and `Ord` under
their components' respective bounds. Tuple/sequence comparisons inspect
components left to right and stop at the first less, greater or unordered
result. Only if the common prefix is equal does slice length decide, with
the shorter first. `None < Some(_)` and `Ok(_) < Err(_)` independently of
variant declaration order; matching variants compare payloads. An unordered
component not reached does not invalidate an earlier decisive result.
This gives no implicit order to a user-declared enum.

r[gen.std.bool]
`bool` implements `PartialEq`, `Eq`, `PartialOrd` and `Ord`, with
`false < true` and equality consistent with the logical `Bool` model.

r[gen.std.pointer]
`Ptr<T>` implements `PartialEq`, `Eq`, `PartialOrd` and `Ord` for same-type
pointers by their runtime addresses, including unrelated allocations.
It requires neither a bound on `T` nor permission to read it. The model's
relation is address equivalence/order, retaining distinct erased cell
identities. Equal addresses do not prove logical sameness, a shared
allocation, bounds or access authority. The order belongs to that
execution, not a promised order across runs. This admits neither
function-pointer comparisons nor pointer/integer casts.

r[gen.std.tuple-impl]
The standard library implements `PartialEq`, `Eq`, `PartialOrd` and `Ord`
for `()` and for tuples of 1 to 12 components, each under the same bound on
every component: equality component-wise, order lexicographic. It also
implements `PartialEquiv`, `Equiv` and `TotalOrder` for the models of those
tuples, component-wise, which the comparison traits require of the model.
They are ordinary library implementations, checked with the rest of the
library; nothing is generated when a program is built. A tuple of more than
12 components has none of these: comparing two of them is an error, as for
any type without the implementation, a `T: PartialEq` bound is not met at
it, and logical `==` is not defined on its model (`===` still is). There is no trusted comparison shortcut or general blanket
implementation. Arrays, slices, `Option` and `Result` use ordinary
conditional library implementations. All use
[gen.compile](#compilation-of-generics).

r[gen.scope.tuple]
A tuple `(A1, .., An)`, `n` two or more, each of whose components
implements `Scope`, implements `Scope`; the compiler provides the
implementation, at any depth of nesting. Its `Key` is
`(A1::Key, .., An::Key)`; its `Inside<k>` is
`(A1::Inside<k.0>, .., An::Inside<k.(n-1)>)`; its `Held<k>` is the tuple of
what the components hold at those keys, a tuple of permissions under
[perm.tuple](08-permissions.md), which is `Fungible` as its components
are; its `entered(s, x)` holds when each component's `entered` holds at
the matching parts of `s` and `x`. Its `enter` enters each component in order
and gives what each holds and states; its `exit` exits each in reverse order with
what it holds. A program does not declare this implementation and cannot declare
another. It may be used wherever a `Scope` bound is required, including by
a generic function whose body enters a scope of its type parameter. No
tuple implements `ScopeMut`; a `using` head of several places enters each
by its own trait ([ops.using.head](06-operations.md)).

r[gen.std.iter]
The traits of iteration, which `for` uses
([ops.for.iter](06-operations.md)):

```
trait Iterator {
    type Item;
    type Needs;
    fn next(&mut self) -> Option<Item> needs(&Needs);
}

trait Iterate {                                // by shared reference
    type Iter<k: Lifetime>: Iterator;
    fn iter<k: Lifetime>(self: Ref<k, Self>) -> Iter<k> needs(&Alive(k));
}

trait IterateMut {                             // by exclusive reference
    type IterMut<k: Lifetime>: Iterator;
    fn iter_mut<k: Lifetime>(self: RefMut<k, Self>) -> IterMut<k> needs(&Alive(k));
}

trait Consume {                                // by value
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
traits named. It is not a macro and runs no code when the program is
compiled. A derivable trait is one whose library declares how an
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
There is no shape by `&mut`. A trait whose method takes `&mut self` is
not derived.

```
struct Point { x: i32, y: i32 }
// shape: Pair<Field<"x", i32>, Pair<Field<"y", i32>, Unit>>
```

r[gen.derive.impl]
A trait is made derivable by implementing it for the shape types and
writing one `derive impl`, which says how the implementation for a type
follows from the one for its shape. A `derive impl` applies only to a type
that names the trait in `#[derive]`, so coherence is unaffected.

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
