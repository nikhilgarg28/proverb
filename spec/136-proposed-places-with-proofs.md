# 136. Proposed: tuples of places that carry proofs (RFC 0136)

**This chapter is from [RFC 0136](../design/rfcs/0136-places-with-proofs.md),
proposed 2026-12-25.** It adds to `values.place.tuple` of
[chapter 3](03-values-and-places.md) and to the arguments of `core.check.call`
in [chapter 13](13-core.md).

r[values.place.tuple.proofs]
Where a parameter is taken by `&` and its type is a tuple type with proof
components (`types.tuple.dependent`), a tuple of places may be passed for it.
Each run-time component is a place, `&x`, or again such a tuple of places. Each proof component is a proof,
written by value: a name, any other proof term, or `_`. The component's
proposition is about the values that the places before it have at the call,
which stand in place of the components' names. `&` before a proof is an error.
A tuple of places passed by `&mut` has no proof components: where the
parameter's type has one, the argument is one place of that whole type.

r[core.check.place-tuple.proofs]
An argument `&(p, ..; t..)` gives, beside its places, one term for each
logical component of the parameter's type `T`, a tuple type. The places are
read as those of `&(p, ..)`. The components are then checked as those of a
tuple built by value at the type `T` (`types.tuple.dependent`), with the term
of each place as the component's value. The parameter's value is that tuple.
The proofs have no value at run time, so the argument compiles as
`&(p, ..)` does.
