# 136. Proposed: tuples of places that carry proofs (RFC 0136)

**This chapter is from [RFC 0136](../design/rfcs/0136-places-with-proofs.md),
accepted 2026-12-25 and not yet built.** It adds to `values.place.tuple` of
[chapter 3](03-values-and-places.md) and to the arguments of `core.check.call`
in [chapter 13](13-core.md).

r[values.place.tuple.proofs]
Where a parameter is taken by `&` and its type is a tuple type with proof
components (`types.tuple.dependent`), a tuple of places may be passed for it.
Each proof component is written by value: a name, any other proof term, or
`_`. `&` before a proof is an error. Each other component is a place, `&x`, or
again such a tuple of places; a permission is a place. A component's
proposition is about the values that the places have when the call is made,
after its arguments are evaluated. They stand in place of the names of the
components, also of those of an enclosing tuple. Every tuple of places,
nested or not, has at least one place.

A tuple type with a logical component that is not a proof, and a tuple type
with proofs taken by `&mut`, take one place of the whole type, not a tuple of
places.

r[core.check.place-tuple.proofs]
In an argument `&(p, ..; t..)`, a tuple of places gives, beside its parts, one
term for each proof component of the tuple type `T` that the parameter has
there, in order. A part that is a single place gives no terms, whatever its
type. The places are read as those of `&(p, ..)`. The tuple is then checked
against `T` from left to right and from the outside in, as one built by value
is (`types.tuple.dependent`): the term of a place is its component's value,
and later components, also those inside a nested tuple, are checked with that
value in place of its name. The parameter's value is the tuple. The proofs
have no value at run time, so the argument compiles as `&(p, ..)` does.
