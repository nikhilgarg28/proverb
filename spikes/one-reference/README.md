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

`l1_live` and `l2_two` pass the `Alive` of references through generic code by
an associated type, written out. `l3_missing` leaves it out and is refused.
They need no change to `std`. `w1_method` borrows one field for a short time
and then returns the whole, and needs the pass of `spike/borrow-ends`.

## permission/

`ends` above is a proposition, which is unsound with `logic.choice`: logic can
define a value from it before the borrow ends. The programs in `permission/`
use a permission `Last` instead. They need `std/lifetime` as on `main` with
`std-lifetime-api.diff` applied. `settle` stands in for what the end of the
lending block would give, and is only sound right after it. `t3_wrong` is
refused. `t6_noloop` should pass and doesn't: the proof search misses the last
step.
