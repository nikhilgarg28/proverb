# Trials for RFC 0227, not for merging

- `gen.py` writes `s_live.prvb` and `s_plain.prvb`: a slice of `std` (copies and comparisons of `Option` and pairs, an iterator with `Map`, `Filter` and `Take`, closures), with the hidden permission `Live` written out and without it. Both run and return 42. `neg.py` writes the programs that have to be refused.
- `drop_*.prvb`: values whose `drop` reads what they borrowed, in generic code, `Option`, `Box` and `Vec`.
- `p5.prvb` and `b1.prvb` are two bugs of today's compiler that have nothing to do with references. A field whose type is an associated type (`x: I::Item`) can't be used at a concrete type, and a field of a place whose type is an associated type (`l.1` for `l: &<M<A> as Lives>::Live`) gives a core program that the checker refuses. `b3.prvb` is a way around the second.
- `lean/Proverb/CoreSpec/DropLifetimeLitmus.lean` (`lake exe drop-lifetimes`): the same question about `drop` for the core's model.
- `lean/Proverb/CoreSpec/FinalValues.lean`: the rules for final values.
