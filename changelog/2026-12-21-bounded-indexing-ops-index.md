# Bounded indexing (`ops.index`)

2026-12-21

`Index::index_value` now takes a proof of validity. Previously it required
a result even for invalid indices. `IndexMut` now specifies the selected
cell on entry and release and requires preservation of every other
valid element. One bound and one call suffice.

Runtime element brackets on arrays and slices now select the std
accessors, including for elements without `Discard`. The checked
projection keeps a loan on the selected cell. Returning two exclusive
element loans requires evidence that their indices differ.
