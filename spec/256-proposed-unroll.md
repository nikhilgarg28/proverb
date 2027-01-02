# 256. Proposed: a strategy for each number in a range (RFC 0256)

**This chapter is from [RFC 0256](../design/rfcs/0256-unroll.md), which is proposed.** It isn't built yet. It adds
one step and one strategy to [chapter 101](101-proposed-proof-strategies.md). `_` stays as it is.

r[logic.strategy.unroll]
`g.unroll()` is a built-in step of `std::proof` (`logic.strategy.steps`) that finishes a goal. It proves a goal about every number in a
range whose bounds are known:

```proverb-loose
forall |i: Nat| i < hi ==> P
forall |i: Nat| lo <= i && i < hi ==> P
```

- `i` is a `Nat` or an `Int`. The bounds are the first premises after it, in either order, joined by `&&` or each with a `==>` of its own. For
  a `Nat`, `lo <= i` may be left out, and then `lo` is 0.
- `lo` and `hi` have to evaluate to numbers, as `compute` evaluates. A fact such as `n === 3` doesn't make `n` known, and neither does a bound on a
  const parameter.
- For each number from `lo` to `hi - 1`, in this order, the step makes the goal `P` with the number in place of `i`, and proves it as `check` does,
  with the facts of `g`. Where `P` uses the proof of a bound, the proof at that number takes its place. An empty range leaves no goal.
- It returns a proof of `g` if it proves all of these goals. It stops at the first that it can't prove and returns `None`. For the error
  (`logic.strategy.run`), that goal is the last one that the run evaluated.
- It returns `None` for a goal of any other form, and where a bound isn't known. It splits nothing in `P`, so a second `forall` in `P` stays as it is.

The number of goals has no limit of its own. The limit on the work of a strategy applies (`logic.strategy.run`).

`unroll(g)` is `g.unroll()`, so that it can follow `by`. The prelude has its name, as it has `linear`.

```proverb
fn small(t: [u32; 3])
    needs(@(t[0] < 100), @(t[1] < 100), @(t[2] < 100))
    gives(@(forall |i: Nat| i < 3 ==> t[i] < 100))
{
    let each: @(forall |i: Nat| i < 3 ==> t[i] < 100) = prove!(_) by unroll;
}
```

r[logic.strategy.unroll.hint]
Where `_` can't prove a goal that has the form above with known bounds, its error suggests `by unroll`.

## Amended rules

`logic.prove.strategy`: "`check`, `compute`, `linear` and `search` are strategies of `std::proof`" gains `unroll`, and so does the row of `mod.prelude`.

`logic.strategy.steps`: the table of the steps that finish a goal gains the row "`g.unroll()` | Proves a goal for each number in a known range
(`logic.strategy.unroll`)", and `unroll` joins the built-in steps and the fns that can follow `by`.
