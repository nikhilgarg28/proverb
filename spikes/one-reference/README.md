# Trial: one kind of reference

Not for merging. `std/lifetime` on this branch lets an exclusive stored
reference track its current value, and tells the owner the last value once the
reference is given up (`done`, `ends`, `one_end`). `shorten` turns a reference
for a longer lifetime into one for a lifetime within it, given the longer
one's `Alive` lent for the shorter.

Run each with `proverb check --std std <file>`. `x3_wrong` and `o5_wrongway`
are refused, the others pass. `ends` doesn't name its place or lifetime, so
it shows the shape of the rule and isn't sound with two borrows.

`cost4.py` needs a second kind of lend without the fact about the borrowed
value, which isn't on this branch.
