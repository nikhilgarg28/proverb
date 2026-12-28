# In which order does one block begin and end different periods?

- **Kind:** decision
- **Status:** open
- **Blocks:** unique elaboration of a head with more than one period type
- **Rules:** `ops.using.period.one`, `ops.using.period.key`, `ops.using.order`, `elab.hold`

## Question

Consider three components whose period types, in source order, are
`P, Q, P`. The first and third use the same key. Should the calls go
`begin P, begin Q` and then `end P, end Q` on every way out?

[Chapter 145](../spec/145-proposed-block-lifetimes.md) orders the keys
by first occurrence. It requires one begin and one end for each period,
with the places held before begin, component entries left to right,
component exits right to left and releases right to left. It does not
explicitly say whether the order of keys is also the order of the
calls between distinct period types. In particular, reversing the
list of keys gives `Q, P`, while scanning components from the right
and taking each type once gives `P, Q`.

The difference matters to a proof that two valid elaborations produce
identical Core. These are ordinary calls in Core. The grouping rule
alone gives no license to exchange them.

## Options

1. Begin and end in first-occurrence order. I recommend this because
   it uses the same ordered groups for naming and both sets of calls,
   and matches the proposed lowering in #827.
2. Begin in first-occurrence order and end in reverse order of begin.
   This treats each period as nested inside the earlier periods.
3. Begin left to right and end in the order of last occurrence, scanning
   from the right. This follows the traversal of components at exit.
   It can differ from both other options, as for `P, Q, R, Q`, whose
   ends would be `Q, R, P`.

All three preserve the decisions on [scope components](../design/decisions/rfc-0087-accepted.md)
and [shared lifetimes](../design/decisions/rfc-0145-accepted.md).
They leave [the timing of local drops](../design/decisions/rfc-0049-accepted.md)
and [the return of the permission](../design/decisions/using-permission-may-be-used-up.md)
unchanged. They agree when the only period is `Lifetime`.

## Log

### 2026-12-28, reviewing the key grouping proof on PR #933

[PR #827](https://github.com/nikhilgarg28/proverb/pull/827) at
`e4d2e9f57` collects the distinct periods on first occurrence. Its
elaborator iterates that list forward for both begin and end. This
is evidence of the intended reading. The question remains open for
the owner. The Lean key grouping proof is independent of the answer.
