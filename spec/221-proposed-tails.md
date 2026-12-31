# 221. Proposed: a value with a tail behind it (RFC 0221)

> **Status: proposed.** [RFC 0221](../design/rfcs/0221-tails.md) is a draft.
> Nothing here binds, and nothing here is implemented.

r[std.tail.trait]
A type `R` with `std::tail::Tail` says what lies in a tail. `R::At<i>` is the type of element `i`. All of
these types have one size and one alignment, which the implementation proves. No value of `R` is needed.

r[std.tail.ref]
`TailRef<k, H, R, n>` leads to a block with an `H` and behind it the elements 0 to `n - 1` of the tail `R`,
each at the next place that its alignment allows. The block has the larger alignment of `H` and
`R::At<i>`, and is there until the lifetime `k` ends. A `TailRef` is `Copy` and is one address: `n` is a
logical value, which nothing at run time keeps. For `std.cell.atomic` it is pointer-like. It has `Send`
where `H` and each `R::At<i>` have.

While `k` lives, `t.head()` is the `H` as a place lent with `&`, and `t.at<i>(j)` is element `i` lent the same
way, for a `j` with proofs that it is `i` and that `i < n`. There is no way to get either with `&mut`. So
what may change behind a `TailRef` lies in a cell (`cell.holds`).

The model of a `TailRef` is that of its head. Nothing is known of an element beyond its type, also not that
two uses of `at` give one with the same snapshot. So a right to a cell in a tail can't be kept elsewhere.
An `Atomic` keeps its claim inside, and needs nothing of the sort.

r[std.tail.new]
A block is made in memory of its caller's, for a number `height` that is known at run time. It gets its
head by moving a value in, and each element from `R::first(j)`. No other code sees the block before all of
it is there. What comes back is a `TailRef<k, H, R, n>` with a proof of `n === height`. The size of the
block is worked out with checks, so a number that is too large gives an error.

The step that lends the block until `k` ends uses up the whole claim to it: the head, the padding and every
element. Whoever frees or reuses the memory shows `@Dead(k)` first. As every use of a `TailRef` needs
`&Alive<k>`, no thread is then still using it. What the block holds at that moment is lost, and nobody takes
it out. So `H` and each `R::At<i>` must be types for which being dropped does nothing: they are not linear,
and neither they nor a part of them implements `Drop`.
