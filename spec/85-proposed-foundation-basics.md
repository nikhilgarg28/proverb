# 85. Proposed: the basics in `foundation`, and large logical types (RFC 0085)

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
- the comparison traits and `Ordering` (`foundation::cmp`);
- `Lifetime`, the reference types and the lifetime rules
  (`foundation::lifetime`);
- `Asset` (`foundation::perm`), beside `Charter` and `Share`, which RFC 0082
  already places there;
- `Ptr`, `size_of` and `align_of` (`foundation::mem`).

Every implementation of a moved trait for a moved type moves with them,
including those for `()` and tuples. So does each language item that
elaboration inserts into code that uses a moved declaration: `unreachable`,
the list items `list.len` and `list.get`, `int.to_nat`, `logic.pow`, and
the operator traits with `Widen`. The primitive types and their
implementations stay in `std`, which owns the primitive types, so
`mod.coherence.orphan` allows those implementations of `foundation`'s
traits. A basic's `foundation` path and its `std` path name one
declaration. For `mod.coherence`, `mod.method.own` and
`gen.impl.coherence`, that declaration is in `foundation`, so two `impl`
blocks written for it through its two paths overlap. Language items and
trusted declarations may be written in `foundation` as they are in `std`.
`foundation` names nothing of `std`. In `foundation`'s own files the
prelude is the prelude's names that `foundation` declares; elsewhere the
prelude is unchanged.

r[logic.large]
Every logical type is small or large. Size is structural:

- `Dyn` is large.
- A struct, enum or tuple is large when the type of one of its fields or
  components is large. The types of its generic and logical parameters do
  not count.
- A function type is large when its result is large, or when an argument
  is large and its result is not a proposition.
- `Prop`, every proposition and every proof type `@P` are small, whatever
  they mention, because propositions are impredicative.
- Every other type is small.

A small type is a value of the first universe, and a large type sits one
universe above it. Only a type that derives `Logical` may be large. A
runtime type with a large logical field is rejected at the field (P0291).

r[logic.dyn]
A value of `foundation::logical::Dyn` pairs a small type with a value of
that type. `Dyn` is `Logical` and `Copy`. `Dyn::of(v)` makes one from `v: T`
for any small `T`. `Dyn::of_inj(a, b, h: @(Dyn::of(a) === Dyn::of(b))) ->
@(a === b)` holds for `a` and `b` of one type. `Dyn`, `Dyn::of` and
`Dyn::of_inj` are declarations of the kernel's prelude: `Dyn` is the
kernel's dependent pair over the first universe, and the proof of
`of_inj`, a term of the kernel, is checked when the prelude is admitted. It
is not assumed. `foundation` binds them by language item
(`core.check.bound`). `Dyn` has no operation that compares or recovers a
type. A value comes back out of a `Dyn` only by `choose`
(`logic.choice`) from a proof that the `Dyn` is `Dyn::of(v)` for some `v` of
a type the code already names.

r[logic.large.generic]
A large type is never a generic argument, explicit or inferred, of a type,
a function or a trait. The program is rejected at the argument (P0291).
This covers:

- the `Self` of an `impl` or of a bound;
- the value of an associated type;
- a type argument that hole search or an inferred call would choose;
- the generic forms of the logic: `exists`, `choose`, and the equality
  lemmas of `logic.eq.use`;
- a type mentioned by a trait value's body.

A logical parameter whose type is large (`d: Dyn`) is not a generic
argument, and is allowed. Nor is membership in a marker class: a large
type may derive `Logical` and `Copy`, which are classes of the
specification and not implementations (`mod.std.builtin`). `===` at a large type is allowed: it is the
kernel's equality one universe up. Because the operations of typed memory
(`mach.model`) are generic over the value's type, and a runtime type is
never large (`logic.large`), no large value is stored in memory. Memory
itself and its ghost records are large, and `foundation` declares the
non-generic types it needs for them.
