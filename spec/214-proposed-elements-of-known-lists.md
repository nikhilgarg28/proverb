# 214. Proposed: elements of known lists (RFC 0214)

**The rule in this chapter is from
[RFC 0214](../design/rfcs/0214-elements-of-known-lists.md), a draft that the
owner has not accepted.** It changes no other rule: which proofs are accepted
stays the same.

r[logic.index.list.known]
The kernel computes the element at a numeral `i` of the list `l` that an array,
a slice or `read_at` is read from (`List.get` of the core) without walking `l`
one element at a time, where `l` is written out down to that element: by its
elements, by copies of one value, by writes at known indices, or as a known range
of such a list. The value is the one that the definition of `List.get` gives.
Where `l` or a number that it depends on is not known, `List.get` is unfolded
like any logic fn. So is `l[i]` of a logical `List`, which is std's `get`
(`logic.index.list`).
