# 81. Proposed: dependent tuples (RFC 0081)

**This chapter is from [RFC 0081](../design/rfcs/0081-dependent-tuples.md),
a draft. None of it is decided or implemented.**

r[types.tuple.dependent]
A tuple type may name its components, `(r: T, @(P(r)))`, and a component's
type may mention earlier components of the same type, logical names,
parameters and immutable locals, under the rules for a struct's dependent
fields (`types.struct.dependent`, `values.open.dependent`). A name scopes
over the later components of its type only, and two tuple types that differ
only in names are the same type. A tuple expression checked against such a
type checks each component with the earlier components' values in place of
their names; `_` in a proof component is a checked obligation. Mentioning a
`mut` local or a `&mut` parameter in such a type is rejected. Proof
components are left out of the tuple's model.
