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

r[logic.val]
`foundation::logical::Val` is a small logical type. It is `Logical` and
`Copy`, and it has no constructors and no operations of its own. For any
`T: Logical + Store` (`logic.store`), `Val::of(v)` encodes `v: T` as a
`Val`, and `Val::of_inj(a, b, h: @(Val::of(a) === Val::of(b))) ->
@(a === b)` holds for `a` and `b` of one type. Nothing relates the
encodings of values of two different types. `Val`, `Val::of` and
`Val::of_inj` are declarations of the kernel's prelude, which `foundation`
binds by language item (`core.check.bound`). `Val::of_inj` is assumed, not
proved: it is the trusted rule `trusted.val-encoding` of `design/TRUST.md`,
which gives the model that justifies it. A value comes back out of a `Val`
only by `choose` (`logic.choice`) from a proof that the `Val` is
`Val::of(v)` for some `v` of a type the code already names.

r[logic.store]
`foundation::marker::Plain` and `foundation::marker::Store` are marker
classes decided by a type's structure. No `impl` and no `derive` may name
them (P0291). `Plain` implies `Store`.

- A type is plain when it does not mention `Val`. A type mentions `Val`
  when `Val` is one of its fields, components, generic arguments, values
  of associated types, or function arguments or results, or when one of
  those mentions `Val`.
- A type is storable when every function type in it, at any depth, has a
  plain argument type, and every `Set<A>` in it has a plain `A`.
- A proposition and a proof type `@P` are plain whatever they mention.
- A type parameter is plain only when it is bounded by `Plain`, and
  storable only when it is bounded by `Plain` or `Store`.
- A trait value type is neither plain nor storable.

Where `Store` is needed and the type is not storable, the program is
rejected at the type (P0291). So `Val`, `Option<Val>` and `Nat -> Val` are
storable and not plain, and `Val -> Prop` and `Set<Val>` are not storable.
Typed memory's operations (`mach.model`) are generic over `T: Store`, so a
value whose logical part is a predicate over a type that mentions `Val` is
never stored.
