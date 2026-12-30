# 214. Proposed: elements of known lists (RFC 0214)

**The rule in this chapter is from
[RFC 0214](../design/rfcs/0214-elements-of-known-lists.md), a draft that the
owner has not accepted.** It changes no other rule: which proofs are accepted
stays the same.

r[logic.index.list.known]
The kernel computes `get(l, i)` (`logic.index.list`) for a numeral `i` without
walking `l` one element at a time, where `l` is written out down to that
element: by its elements, by copies of one value, by writes at known indices, or
as a known range of such a list. The value is the one that the definition of
`get` gives. Where `l` or a number that it depends on is not known, `get` is
unfolded like any logic fn.
