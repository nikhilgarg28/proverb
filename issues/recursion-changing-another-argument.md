# May a structural call change a different argument refined by an enclosing match?

- **Kind:** decision
- **Status:** open
- **Blocks:** reconciling the expected rejection of `g(Flag::Off, t)` with `logic.fn.total.nested`
- **Rules:** `logic.fn.total.nested`, `logic.fn.total`

## Question

In [the existing decided example](../litmus/types-logical/nested-match-changes-refined.reject.prvb),
`g(flag, xs)` matches first on `flag` and then on `xs`. In the `On` and
`Cons(_, t)` arm it calls `g(Flag::Off, t)`. The example expects P0312.
Should this call be accepted?

[Chapter 33](../spec/33-proposed-recursive-logical-types.md) and the
[accepted RFC 0031](../design/rfcs/0031-recursive-logical-types.md)
require one common parameter whose argument is a name bound by a match
at a direct recursive field. Here `xs` meets that condition at the only
call. The rule says nothing about retaining the value of `flag`. The
[task on recursion inside a body](logic-recursion-in-part-of-body.md)
expects essentially the same program with a changed flag to work.

## Options

1. Keep the accepted structural rule and change the example to acceptance.
   The value of `g(On, Cons(x, t))` is always 1. The same decreasing
   parameter suffices even if other arguments change. This requires
   explicit approval to replace the decided rejection. The older
   [translation bug](logic-recursion-other-value.md) explains why it
   matters that the call use the arguments as written.
2. Amend the rule to require that any parameter already scrutinized by
   an enclosing match retain its value when descent uses an inner match.
   This would preserve the rejection and require changing the task above.
   A call on two tails could still use the outer parameter for descent,
   as in [dot](../litmus/logic-fn/recursion-on-two-parameters.accept.prvb).
   This adds a restriction beyond the termination condition in RFC 0031.

The first option follows [the acceptance of RFC 0031](recursive-logical-types.md).
Neither option changes [induction on proofs](../design/decisions/induction-recurses-on-a-named-part.md),
[measured recursion](../design/decisions/decreases-is-fuel-plus-equation.md)
or [mutually recursive groups](../design/decisions/rfc-0127-accepted.md).

## Log

### 2026-12-28, grounding review for PR #933

The existing program already isolates the disputed call. Its source and
expected outcome are unchanged pending the decision. The structural
descent test can be proved independently of this example's final verdict.
