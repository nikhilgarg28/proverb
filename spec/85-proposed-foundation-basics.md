# 85. Proposed: the basics in `foundation`, and one value type for memory (RFC 0085)

**Every rule in this chapter is from
[RFC 0085](../design/rfcs/0085-foundation-basics.md), a proposal the owner
has not decided. None is implemented.** Until it is accepted and built,
`mod.std.builtin` and chapter 5 stay in force, and the rules RFC 0085 lists
as revised keep their current text.

r[mod.foundation.basics]
Every package may name the crate `foundation`, as it may name `std`
(`mod.std`), and no other package is named `foundation`. The basic
declarations that `foundation` needs are declared in `foundation` and
re-exported by `std` at the paths they have today, variants included:

- the marker classes `Copy`, `Discard`, `Logical`, `Closed` and `Phantom`
  and the trait `Drop` (`foundation::marker`);
- the logical types `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`,
  `List` and `False`, the trait `Model` with `ModelOf`, and `PartialEquiv`
  and `Equiv` (`foundation::logical`);
- `Option` (`foundation::option`);
- the equality traits `PartialEq` and `Eq` (`foundation::cmp`);
- the permission types `Fungible`, `Charter`, `Asset` and `Share`
  (`foundation::perm`);
- `Ptr`, `size_of` and `align_of` (`foundation::mem`).

Every implementation of a moved trait for a moved type moves with them,
including those for `()` and tuples, and so does each language item
declared in a moved module. The implementations of `PartialEq` and `Eq`
for `bool`, `char` and the integer types move to `foundation`, which owns
those traits (`mod.coherence.orphan`). The orders, the operator traits,
the lifetime module, the primitive types and their inherent methods stay
in `std`, with `std`'s implementations of its own traits for moved types. A basic's `foundation` path and its `std` path name one
declaration. For `mod.coherence`, `mod.method.own` and
`gen.impl.coherence`, that declaration is in `foundation`, so two `impl`
blocks written for it through its two paths overlap. Language items and
trusted declarations may be written in `foundation` as they are in `std`.
`foundation` names nothing of `std`. In `foundation`'s own files the
prelude is the prelude's names that `foundation` declares; elsewhere the
prelude is unchanged.

r[logic.val]
`foundation::logical::Val` is an opaque type constant of the kernel's
prelude, not an inductive type. It is `Logical` and `Copy`, and it has no
operations of its own. For any logical `T` with `T: Store`
(`logic.store`), `Val::of(v)` encodes `v: T` as a `Val`, and
`Val::decode(d, w)` reads a `T` back from `w: Val`, given a default `d: T`,
and `Val::decode_of(d, x) -> @(Val::decode(d, Val::of(x)) === x)` holds.
So `Val::of` is injective at each type; `foundation` proves this as
`Val::of_inj(a, b, h: @(Val::of(a) === Val::of(b))) -> @(a === b)`.
Nothing relates the encodings of values of two different types.
`Val::of` takes logical values only: a permission is encoded by its
snapshot, and `Val::decode` gives back a snapshot. `Val`, `Val::of`,
`Val::decode` and `Val::decode_of` are declarations of the kernel's
prelude, which `foundation` binds by language item (`core.check.bound`).
They and `Val::of_inj` are `pub(crate)` in `foundation`: no other package
names them (P0102), and no diagnostic names `Val`. `Val::decode` and
`Val::decode_of` are assumed, not proved: they are part of the trusted
rule `trusted.val-encoding` of `design/TRUST.md`, which gives the model
that justifies them. A value comes back out of a `Val` only through
`Val::decode` at a logical type the code already names, so it never gives
back a permission.

r[logic.store]
`foundation::marker::Plain` and `foundation::marker::Store` are marker
classes, re-exported by `std::marker`. No `impl` and no `derive` may name
them (P0291). They are decided on a type after its aliases are expanded,
its associated types normalized and `Snap`, `Held` and `ModelOf`
computed, and the decision sees through private fields.

- A type is plain when it does not mention `Val`: `Val` is none of its
  fields, components, generic arguments, or function arguments or
  results, and none of those mentions `Val`.
- A type is storable when every function type in it, at any depth, has a
  plain argument type, and every `Set<A>` in it has a plain `A`.
- Every plain type is storable. `Prop`, every proposition and every proof
  type `@P` are plain, whatever they mention.
- A type parameter, or an associated type that does not normalize, is
  plain only when it is bounded by `Plain`, and storable only when it is
  bounded by `Plain` or `Store`.
- For a generic declaration, each parameter is summarized once: a
  parameter that occurs in a function's argument or in a `Set`, directly
  or through a field's type, must be plain for the declaration's type to
  be storable, and every other parameter must be storable. A type is plain
  when every argument is plain and its declaration mentions `Val` only
  through its parameters.
- A trait value type is not plain. It is storable when every type it may
  hide is a runtime type (issue Q5).

`Plain` and `Store` are also predicates of the kernel's prelude over the
first universe. A bound `T: Store` is a hypothesis `Store(T)`, and the
class check builds the proof that a type is in a class from the prelude's
closure facts, which the kernel checks. Those facts are: `Val` is
storable; `Prop` is plain; plain implies storable; a function or dependent
function type is plain when its argument and result are plain, and
storable when its argument is plain and its result storable; `Set<A>` is
plain when `A` is; and, for each inductive declaration the kernel admits,
the facts the kernel computes from its constructors' argument types by the
rules above. They are part of `trusted.val-encoding`.

Every model is plain. The type `M` of every `Model` implementation must
be plain, and an implementation whose `M` is not is rejected there
(P0291), and a type whose structural model is not plain must implement
`Model`. A structural model is plain when its fields' models are, so this
reaches only types with a logical field that mentions `Val`: Corp stakes
and `foundation`'s own types. `Grant`'s model is its contents'. So
`ModelOf<T>` is plain for every `T`, and a ghost set or function over
models (`Set<ModelOf<T>>`) is storable with no bound.

Every runtime type is storable by construction. Where a runtime struct or
enum is declared, each of its logical, snapshot, proof and `Phantom`
fields must have a storable type, given that each of the declaration's
type parameters is storable. A field that fails for every argument is
rejected there (P0291). A field that needs a parameter to be plain, such
as `Snap<Set<Snap<T>>>`, gives the declaration an inferred requirement
that the parameter be plain. Nobody writes it. It is checked wherever the
type is used with an argument, and a function whose signature names the
type with a parameter inherits it, as an implied bound. The kernel gives
every type parameter of a runtime declaration the hypothesis `Store(T)`,
together with its inferred requirements, and the class check discharges
them at each instantiation by a runtime type.

Where `Store` is needed and the type is not storable, including at a call
that instantiates a parameter bounded by `Store`, the program is rejected
at the type (P0291). So `Val`, `Option<Val>` and `Nat -> Val` are storable
and not plain, and `Val -> Prop`, `Set<Val>`, `Set<Option<Val>>` and
`(Nat -> Val) -> bool` are not storable. A runtime type `T` is `Store` when
`Snap<T>` is, and every runtime type is. Typed memory's operations
(`mach.model`) take any runtime `T`, with its implicit `Store(T)`, so a
value whose logical part is a predicate over a type that mentions `Val` is
never stored.
