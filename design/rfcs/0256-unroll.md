# RFC 0256: A strategy for each number in a range

- **Status:** accepted
- **Issue:** issues/unroll.md
- **Supersedes:** none

## Summary

Add the proof strategy `unroll`. It proves a statement about every `i < 3` by proving it for 0, 1 and 2. It runs only where a program asks for it by
name, so `_` does not change. Two examples of [RFC 0216](0216-partial-values.md) then say `a.finish() # (prove!(_) by unroll)` in place of `a.finish()`.

Nikhil chose a named strategy over a new step of `_`, and the name, and accepted this RFC with the two changed examples, on 2027-01-02 (UTC). It isn't built yet.

## Motivation

```proverb-loose
let mut a: [Slot<u32>; 3] = [Slot::Uninit; 3];
a[2].write(7);
a[0].write(5);
a[1].write(6);
a.finish()          // P0312
```

`finish` needs a proof that for every `i < 3`, slot `i` is filled. Each write gives a fact about one slot, and `_` proves `a[0]`, `a[1]` and `a[2]`
filled when it is asked about them. It doesn't see that `i` can only be one of these. Today a program can write three cases by hand.

An array that is filled in a loop doesn't need this. The loop states the fact for every `i` already.

## Design

```proverb-loose
a.finish() # (prove!(_) by unroll)
```

This is how a call takes a proof today (`fn.contract.explicit`). `by` right after an operation is for built-in ones such as `a + b` (`ops.by.ops`), so
`a.finish() by unroll` is P0323, and this RFC leaves that rule alone.

`unroll` takes a goal for every `i` with `lo <= i < hi`, where both bounds evaluate to numbers. It proves the goal at each number with `check`, which is
what `_` does, and puts the proofs together. The kernel checks the result as it checks any proof, so nothing new is trusted.

It isn't about slots or arrays:

```proverb-loose
let small: @(forall |i: Nat| i < 4 ==> table[i] < 100) = prove!(_) by unroll;
```

What it leaves alone:

- **A bound that isn't a number.** For `const N: usize`, `i < N` has no first and last case to list. Use a loop or induction.
- **Another `forall` inside.** Of `forall |i: Nat| i < 2 ==> forall |j: Nat| j < 2 ==> ..`, only the outer one is unrolled. Each of its goals is a
  `forall` again. `check` takes a new `j` and proves the rest for it, as always, but it doesn't try 0 and 1.
- **The statement itself.** It makes no cases inside `P` and opens no definition.

**When it fails**, the error shows the first goal without a proof, such as `a[1]` is `Init`, with the facts there. **When `_` fails** on a goal that
`unroll` fits, the error suggests it:

```text
error[P0312]: no fact in scope proves what this needs
help: the goal is about every `i < 3`. To prove it for 0, 1 and 2, write `a.finish() # (prove!(_) by unroll)`
```

**Cost.** One search for each number. Single facts of this kind took roughly 0.2 ms each in an array of 64 slots, on a busy Mac. There is no
limit on the length, such as 64, but the limit on the work of any strategy applies, with its own error.

## Rules

| Rule | Examples |
|---|---|
| `logic.strategy.unroll` | `litmus/logic-unroll/facts.accept.prvb`, `litmus/logic-unroll/facts.reject.prvb`, `litmus/logic-unroll/lower-bound.accept.prvb`, `litmus/logic-unroll/empty.accept.prvb`, `litmus/logic-unroll/parameter.reject.prvb`, `litmus/logic-unroll/nested.accept.prvb`, `litmus/logic-unroll/nested.reject.prvb`, `litmus/partial/finish-array.accept.prvb`, `litmus/partial/finish-array.reject.prvb` |
| `logic.strategy.unroll.hint` | `litmus/logic-unroll/hole.reject.prvb` |

`logic.strategy.unroll.hint` is about the text of an error, so it has no accepted example.

Changed expectations: the call in `litmus/partial/finish-array.accept.prvb` and `litmus/partial/finish-array.reject.prvb` gets
`# (prove!(_) by unroll)`. The outcomes stay.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | One more built-in step and strategy. `_` is unchanged |
| Ownership and permissions | None |
| Erasure and runtime behavior | None. A proof leaves no code |
| Modules, compilation and caching | The prelude gains the name `unroll`. A declaration of the module with that name wins, as for `linear` |
| C interoperability | None |
| Diagnostics | P0312 suggests `unroll` where it fits, in the form for that place. A rendered test checks the text, since an example checks only the code and line |
| Trust model and Lean model | No new trust or kernel rule. The Lean model has no strategies, and it checks the finished proof |

## Alternatives

- **A step of `_`, as the last resort, for lengths up to 64.** The example of RFC 0216 would stay as it is. But `_` is meant to be cheap and
  predictable. The cost of this step depends on a length, and a proof would pass at 64 and fail at 65. A step can be added to `_` later
  without breaking a program, but not taken away.
- **Each write extends a fact about all slots that are filled so far.** Every write would pay, also where nobody asks.
- **`g.unroll(each)` with a strategy for each number.** This would also prove nested ranges. It can be added later if programs need it.
- **`a.finish() by unroll`.** This is shorter, but it needs `by` after a call. RFC 0036 gives `by` to the built-in operations only, since a call already
  has its slot, `#`, with an entry for each of its `needs`. It would be an RFC of its own, for every proof and strategy.
- **Cases by hand.** This works today, with a line for each number.

## Prior art

- Lean's [`decide`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/) evaluates an instance of `Decidable`
  for a closed goal. `decide +revert` first moves the facts that the goal depends on into it. `interval_cases` of [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/IntervalCases.html)
  makes one goal for each number between known bounds, and finds the bounds among the facts or takes those it is given. `unroll` takes them only from the goal, and runs `check` on each.

## Unresolved questions

None about the language. The build adds the step to the strategy runner, then the hint, then the examples. Evaluating a bound to a number is new there, and so
is keeping the failed goal for the error. Rendered tests cover the hint, a goal with an unknown bound, which gets none, and the first number that fails.
It measures the time for 4, 64 and 1,024 numbers.
