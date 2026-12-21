# 85. Proposed: the basics in `foundation` (RFC 0085)

**Every rule in this chapter is from
[RFC 0085](../design/rfcs/0085-foundation-basics.md), a proposal the owner
has not decided. None is implemented.** Until it is accepted and built,
`mod.std.builtin` and chapter 5 stay in force, and the rules RFC 0085 lists
as revised keep their current text.

r[mod.foundation.basics]
Every other package, including `std`, may name the crate `foundation`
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
- `unreachable` (`foundation::ops`), used by `List.get` and `Option`;
- `Ptr`, `size_of` and `align_of` (`foundation::mem`).

Every implementation of a moved trait for a moved type moves with them,
including those for `()` and tuples, and so do the implementations of
`PartialEquiv` and `Equiv` for `bool`. The language items that move are
`asset`, `charter`, `cmp.eq`, `cmp.partial_eq`, `drop`, `fungible`,
`int.to_bits`, `int.to_nat`, `list`, `list.get`, `list.len`, `logic.equiv`,
`logic.partial_equiv`, `logic.pow`, `model`, `option` and `unreachable`. The implementations of `PartialEq` and `Eq`
for `bool`, `char` and the integer types move to `foundation`, which owns
those traits (`mod.coherence.orphan`). The orders, the operator traits,
`Widen`, the root permissions, the lifetime module, the primitive types and their inherent methods stay
in `std`, with `std`'s implementations of its own traits for moved types. A basic's `foundation` path and its `std` path name one
declaration. For `mod.coherence`, `mod.method.own` and
`gen.impl.coherence`, that declaration is in `foundation`, so two `impl`
blocks written for it through its two paths overlap. Language items and
trusted declarations may be written in `foundation` as they are in `std`.
`foundation` names nothing of `std`. In `foundation`'s own files the
prelude is the prelude's names that `foundation` declares; elsewhere the
prelude is unchanged.
