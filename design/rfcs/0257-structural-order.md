# RFC 0257: One parameter order for structural recursion

- **Status:** accepted
- **Accepted:** 2027-01-02 05:16 UTC by Nikhil
- **Issue:** issues/structural-parameter-order.md
- **Supersedes:** none

## Summary

A logic function can call itself on a smaller first argument and any
second argument, or on the same first argument and a smaller second
one. Neither call needs a written measure. The [decision](../decisions/two-parameter-recursion.md)
covers any number of parameters. One order must work for every call,
regardless of the order in which the body matches its arguments.

## Motivation

In `lexgrow`, a link of `x` moves to the front of `y`. Once `x` is
empty, each call removes a link of `y`. The first phase can make `y`
longer, so neither parameter alone shrinks at every call.

## Design

For `Chain` with variants `End` and `Link(bool, Chain)`, write `xt` and
`yt` for the tails exposed by matching `x` and `y`.

| Calls in one body | Result |
|---|---|
| `f(xt, Chain::Link(a, y))` and `f(x, yt)` | Accept with order `x, y` |
| `f(xt, Chain::Link(true, y))` and `f(Chain::Link(true, x), yt)` | Refuse without a measure. Each call requires a different order. |
| `f(x, y)` | Refuse without a measure. Nothing shrinks. |

Choose one permutation of the parameters for all calls. In each call,
skip the unchanged prefix. A next argument must exist and be a direct
or nested recursive part of its corresponding parameter. Later arguments
may grow. This is lexicographic descent on finite structural sizes.
For one parameter the existing smaller-part test is unchanged. The
permutation depends on the calls, independent of match nesting.

## Rules

| Rule | Examples |
|---|---|
| `logic.fn.total` | `litmus/logic-recursion/lexgrow.accept.prvb`, `litmus/logic-recursion/lexgrow2.accept.prvb`, `litmus/logic-recursion/loop1.reject.prvb`, `litmus/types-logical/nested-match-changes-refined.accept.prvb` |
| `logic.fn.total.nested` | `litmus/logic-recursion/lexgrow.accept.prvb`, `litmus/logic-recursion/lexgrow2.accept.prvb`, `litmus/logic-recursion/loop1.reject.prvb`, `litmus/types-logical/nested-match-changes-refined.accept.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Parameter types and signatures stay the same. |
| Contracts, logic and proofs | Explicit measures, proof induction and mutually recursive groups retain their rules. |
| Ownership and permissions | No runtime borrows or moves change. |
| Erasure and runtime behavior | Logic functions remain erased. |
| Modules, compilation and caching | The order is local to the checked body. |
| C interoperability | No ABI change. |
| Diagnostics | No valid order and no measure gives P0312. |
| Trust model and Lean model | The build must justify descent in the existing kernel and update Lean’s `decreases` check. |

## Alternatives

One decreasing parameter excludes `lexgrow`. Following match order
makes `lexgrow2` fail after a harmless reordering. Choosing an order
per call admits `loop1`, which can move a link back and forth forever.

## Prior art

[RFC 0031](0031-recursive-logical-types.md) supplies the recursive
field test. This RFC changes how the function uses that test
across parameters.

## Unresolved questions

None. The compiler and Lean model will be updated together. Check
both match orders, a three-parameter example and a cycle of incompatible
orders. The [issue](../../issues/recursive-logic-comparison.md) records
the results before implementation.
