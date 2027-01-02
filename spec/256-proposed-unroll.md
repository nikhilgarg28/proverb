# 256. Proposed: a strategy for each number in a range (RFC 0256)

**This chapter is from [RFC 0256](../design/rfcs/0256-unroll.md), which Nikhil accepted on 2027-01-02.** It adds
one step and one strategy to [chapter 101](101-proposed-proof-strategies.md). `_` stays as it is.

r[logic.strategy.unroll]
`g.unroll()` is a built-in step of `std::proof` (`logic.strategy.steps`) that finishes a goal. It proves a goal about every number in a
range whose bounds are known. With `L` for `lo <= i` and `U` for `i < hi`, either of which may be written the other way round (`i >= lo`, `hi > i`), the goal
has one of these forms:

| Goal | Range |
|---|---|
| `forall |i| L && U ==> P`, `forall |i| U && L ==> P` | `lo` to `hi - 1` |
| `forall |i| L ==> U ==> P`, `forall |i| U ==> L ==> P` | `lo` to `hi - 1` |
| `forall |i: Nat| U ==> P`, where none of the above fits | 0 to `hi - 1` |

- The type of `i` in logic is `Nat` or `Int`. A binder written with a runtime integer type, such as `usize`, has such a type there. The step opens no definition to find the form. Any other comparison, such as `i <= 3`, isn't a bound. What
  follows the bounds belongs to `P`, also where it is another premise.
- `lo` and `hi` are evaluated as `compute` evaluates, without any fact, and each has to give a number. So a fact `n === 3` doesn't make `n` known,
  and neither does a bound on a const parameter.
- For each number of the range, in rising order, the step makes the goal `P` with the number in place of `i`, and proves it as `check` does, with the facts
  of `g`. Where `P` uses the proof of a bound, as the index in `t[i]` does, a proof of the bound at that number takes its place. An empty range leaves no goal.
- It returns a proof of `g` if it proves all of these goals, and stops at the first that it can't prove. For the error (`logic.strategy.run`), that
  goal is then the last `check` that the run evaluated. Where the form doesn't fit or a bound isn't a number, the step returns `None` and what was left is `g`.
- Only this range is unrolled. `check` proves another `forall` in `P` as it proves any, without trying its numbers.

The number of goals has no limit of its own. Evaluating the bounds, each goal and building the proof count towards the limit on the work of the run
(`logic.strategy.run`), each goal before the next is made.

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
Where `_` can't prove a goal that has one of these forms and known bounds, its error suggests `unroll`, without running it: `prove!(_) by unroll` in place
of a `_`, and for the `needs` of a call the entry that gives it, as in `a.finish() # (prove!(_) by unroll)`. Where the module has another `unroll`, the
suggestion has the path `std::proof::unroll`.

## Amended rules

`logic.prove.strategy`: "`check`, `compute`, `linear` and `search` are strategies of `std::proof`" gains `unroll`.

`mod.prelude`: the table gains the row "`unroll` | `std::proof`".

`logic.strategy.steps`: the table of the steps that finish a goal gains the row "`g.unroll()` | Proves a goal for each number in a known range
(`logic.strategy.unroll`)", and `unroll` joins the built-in steps and the fns that can follow `by`.
