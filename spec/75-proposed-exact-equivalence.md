# 75. Exact equivalence (proposed)

Proposed by [RFC 0075](../design/rfcs/0075-exact-equivalence.md).

r[gen.std.exact-equiv]
The logical trait `std::logical::ExactEquiv: Equiv` requires a proof
that for all `a` and `b` of the implementing type, `a == b` implies
`a === b`. A caller with this bound may use that implication. The
structural derive requires a structural equivalence and exactness on
every compared component. `Nat`, `Int` and `Bool` satisfy it.
