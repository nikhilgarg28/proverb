# 7. Generics and interfaces

## Interfaces

r[gen.interface]
An interface declares members: runtime functions, logic functions, and
associated types. A type parameter may be bounded by interfaces:
`fn max<T: Ord>(..)`.

r[gen.interface.laws]
An interface may declare laws. A law is a member that is a logic fn
returning a proof. An implementation must define it, which means proving it.
Generic code uses a law by calling it: `T::trans(a, b, c, ab, bc)`.

```
interface Ord: Model {
    logic fn le(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop;
    fn le_rt(&self, other: &Self) -> (r: bool)
        gives(@(r <==> le(self, other)));

    logic fn refl(a: ModelOf<Self>) -> @(le(a, a));
    logic fn trans(a: ModelOf<Self>, b: ModelOf<Self>, c: ModelOf<Self>,
                   ab: @(le(a, b)), bc: @(le(b, c))) -> @(le(a, c));
    logic fn total(a: ModelOf<Self>, b: ModelOf<Self>) -> @(le(a, b) || le(b, a));
}

impl Ord for u32 {
    logic fn le(a: Nat, b: Nat) -> Prop { a <= b }
    fn le_rt(&self, other: &u32) -> bool { self <= other }
    logic fn refl(a) { _ }
    logic fn trans(a, b, c, ab, bc) { _ }
    logic fn total(a, b) { _ }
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

r[gen.interface.perm]
An interface may take a type parameter that names a permission its methods
need.

```
interface Iterator<P = ()> {
    type Item;
    fn next(&mut self) -> Option<Item> needs(&P);
}
```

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
that the implementation determines. It takes no parameters. It is never
used to select an implementation. It may be constrained equal only to an
ordinary type.

## Not in the first version

r[gen.no-dyn]
There are no interface values: no dynamic dispatch through an interface.

## Compilation of generics

r[gen.compile]
A generic function has one meaning under two strategies. A development
build passes interface dictionaries; a release build specializes. The ABI is
the same. A module is checked against the signatures of what it imports, so
a change to a function's body does not recheck its callers.

## Standard interfaces

r[gen.std]
The standard interfaces carry their laws, so that library code relies on
them by proof and not by convention.

| Interface | Laws |
|---|---|
| `Eq` | Reflexive, symmetric, transitive |
| `PartialEq` | Symmetric, transitive |
| `Ord` | A total order, consistent with `Eq` |
| `PartialOrd` | A partial order, consistent with `PartialEq` |
| `Hash` | Equal values hash equally |
| `Clone` | The clone's model equals the original's |

Each pairs a logic member with a runtime member whose contract ties it to
the logic member, as `le` and `le_rt` above. Floats implement only the
lawless forms, since they are opaque in the logic.
