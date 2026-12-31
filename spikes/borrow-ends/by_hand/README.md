# The two gaps, by hand

Programs that show what RFC 0227 proposes for borrows that share a lifetime and
for borrows kept after a branch or a loop. The compiler doesn't choose any of
this yet: `using` heads and `lend` calls stand where the RFC says a borrow
starts. `python3 run.py PROVERB` in this directory runs them with the pass on.

- `early_*`: the borrow starts before the branch or the loop. A borrow of a part
  is taken from the borrowed whole with `find_ref`.
- `group_*`, `shorter_*`: one lifetime for several borrows, and a shorter one
  made from a stored reference.
- `*_then_store`: a plain name, parameter or result lent when it is stored.
- `rust/`: rustc 1.101 accepts all of these but `outlive.rs`. Of the others, the
  RFC refuses all but `alias.rs`, unless the program is changed.
- `period_first.json`: a core program in which one lifetime begins before the two
  places are held, one after the other. `proverb erase` accepts it. A core file is
  tied to the standard library it was made with, so its `library` value has to be
  replaced after a change to that library.
