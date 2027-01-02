# 208. Taking a whole array apart

Proposed by [RFC 0208](../design/rfcs/0208-whole-array-patterns.md).

r[ops.pat.array.whole]
A by-value array pattern that moves a part requires an owned whole array
whose length is known when the pattern is checked. A slice and an array
of unknown length cannot be consumed this way. The source can be a
temporary, a local, a by-value parameter or a field that can be moved
from its owner. A nested pattern may take an array supplied by an
enclosing consuming pattern, including a variant or another array.
This permission never extends to moving from an indexed place.
Once the pattern and guard
succeed, the whole array is consumed in one step and each element is
supplied once to its subpattern, in index order. Each has its snapshot
from that index. Failure leaves the array whole. The source cannot be
used again until reinitialized. No element place is moved from
([values.element.move](03-values-and-places.md)).

r[ops.pat.array.skip]
In a consuming array pattern every omitted element must admit discard.
A `..` covering one or more linear elements is an error, as is a wildcard
over a linear element. Discarded elements end in the ordinary array drop
order. A by-value binding of the rest (`rest @ ..`) is an error.
