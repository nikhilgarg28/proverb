# 85. Proposed: the basics in `foundation`, and large logical types (RFC 0085)

**Every rule in this chapter is from
[RFC 0085](../design/rfcs/0085-foundation-basics.md), a proposal the owner
has not decided. None is implemented.** Until it is accepted and built,
`mod.std.builtin` and chapter 5 stay in force.

r[mod.foundation.basics]
The basic declarations that `foundation` needs are declared in
`foundation` and re-exported by `std` at the paths `mod.std.builtin` gives
them. These are the marker classes `Copy`, `Discard`, `Logical`, `Closed`,
`Phantom` and the trait `Drop` (`foundation::marker`); the logical types
`Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held` and `List`, with
`ModelOf`, `PartialEquiv` and `Equiv` (`foundation::logical`); `Option`
(`foundation::option`); the comparison traits and `Ordering`
(`foundation::cmp`); and `Charter`, `Asset` and `Share`
(`foundation::perm`). A basic's `foundation` path and its `std` path name
one declaration: for `mod.coherence`, `mod.method.own` and
`gen.impl.coherence` it is declared in `foundation`, so two `impl` blocks
written for it through its two paths overlap. Language items may be declared
in `foundation` as in `std`, and its trusted declarations (the share rules)
are trusted rules of the trust model as `std`'s are. The prelude is
unchanged. `foundation` imports nothing from `std`.

r[logic.large]
Every logical type is small or large. `foundation::logical::Dyn` is large,
and a type is large when it names a large type: a struct, enum, tuple or
function type with a large field, component, argument or result. Every
other type is small. A small type's values may be anything the logic of
chapter 5 allows; a large type sits one universe above the small types, so
it may hold small types as values but never a large one.

r[logic.dyn]
`Dyn` is a small type paired with a value of it. `Dyn::of(v)` makes one
from `v: T` for any small `T`, and
`Dyn::of_inj(a, b, h: @(Dyn::of(a) === Dyn::of(b))) -> @(a === b)` holds
for `a` and `b` of one type, proved in `foundation` from the kernel's
pair types and not assumed. `Dyn` has no operation that compares or
recovers a type; a value comes back out of a `Dyn` only through a proof
that it is `Dyn::of(v)` for a `v` of a type already known.

r[logic.large.generic]
A large type is never a generic argument, explicit or inferred, of a type,
a function or a trait; the program is rejected at the argument (P0291).
Because the operations of typed memory (`mach.model`) are generic over the
type of the value, no value of a large type is ever stored in memory.
Memory itself, its ghost records and a Corp's books are large, and the
containers they need are declared, not instantiated, in `foundation`.
