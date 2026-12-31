# 221. Proposed: a value with a tail behind it (RFC 0221)

> **Status: proposed.** [RFC 0221](../design/rfcs/0221-tails.md) is a draft.
> Nothing here binds, and nothing here is implemented.

r[std.tail.trait]
A type `R` with `std::tail::Tail` says what lies in a tail. `R::At<i>` is the type of element `i`. All of
these types have one size and one alignment, which the implementation proves. No value of `R` is needed.

r[std.tail.ref]
`TailRef<k, H, R, n>` leads to a block with an `H` and behind it the elements 0 to `n - 1` of the tail `R`,
each at the next place that its alignment allows. The block is there until the lifetime `k` ends. A
`TailRef` is `Copy` and is one address: `n` is a logical value, which nothing at run time keeps. It has
`Send` where `H` and each `R::At<i>` have.

While `k` lives, `t.head()` is the `H` as a place lent with `&`, and `t.at<i>(j)` is element `i` lent the same
way, for a `j` with proofs that it is `i` and that `i < n`. There is no way to get either with `&mut`. So
what may change behind a `TailRef` lies in a cell (`cell.holds`).

r[std.tail.new]
A block is made in memory of its caller's, for a number `n` that is known at run time. It gets its head by
moving a value in, and each element from `R::first(j)`. No other code sees the block before all of it is
there. The size of the block is worked out with checks, so a number that is too large gives an error.
`H` and each `R::At<i>` may be lost without cleanup, since nothing drops them when `k` ends.
