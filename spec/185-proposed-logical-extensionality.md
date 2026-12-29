# 185. Equality of logical structures (proposed)

Proposed by [RFC 0185](../design/rfcs/0185-logical-extensionality.md).
This addition to the fact step is inactive until accepted.

r[logic.hole.struct]
For a goal `a === b` at the same instantiation of a nonrecursive logical
struct with independent data fields and any number of proof fields with at most 16 fields in all, the
fact step of `logic.hole` identifies the values from direct facts
`a.f === b.f` for **every** data field `f` in any order. A direct fact is an available equation with the exact
projected operands and orientation shown, including an equation available
from a conjunction. This step does not reverse an equation. Reconstruction
uses declaration order.
A data field is any field other than a proof, including a field of type
`Prop`. Its type may use the struct parameters but no field. A proof
may depend on earlier fields. Only the stored proof arguments are
disregarded, after their propositions agree by substitution. The step
requires at least one data field. All fields count regardless of visibility.
The step neither introduces field names into the context nor inspects
the body of a definition. Match direct equations in the given direction,
without invoking search on the fields. Nested structs need their own
equations. If any equation is absent, this step supplies no proof and
the other steps are unchanged.
