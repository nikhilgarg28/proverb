# RFC 0208: Taking a whole array apart

- **Status:** proposed
- **Issue:** issues/whole-array-patterns.md
- **Supersedes:** none

## Summary

Let a by-value pattern consume an entire fixed-length array. This would
authorize a new checked operation on a whole value. The prohibition on
moving from an element place in `values.element.move` stays in force.
This proposal contains specification examples only.

## Motivation

```
struct Job { id: u32 }
fn split(jobs: [Job; 2]) -> (Job, Job) {
    let [first, second] = jobs;
    (first, second)
}
```

Today the program needs a different input type or replacement values.
The caller has already handed over both jobs. The function never needs a
partly initialized array.

## Design

The pattern consumes the array once. Its parts become owned together,
just as the parts of a tuple do. A skipped part must permit discard.
An owned field, a variant payload and a by-value parameter can each
supply the whole array. A parameter is named in the signature and
destructured in the body. This proposal adds no parameter syntax.
A borrow still names a place and an indexed move remains an error.
See [the proposed rules](../../spec/208-proposed-whole-array-patterns.md).

## Rules

| Rule | Examples |
|---|---|
| `ops.pat.array.whole` | `litmus/ops-pat-array-whole/field.accept.prvb`, `litmus/ops-pat-array-whole/guard.accept.prvb`, `litmus/ops-pat-array-whole/index.reject.prvb`, `litmus/ops-pat-array-whole/length.reject.prvb`, `litmus/ops-pat-array-whole/linear.accept.prvb`, `litmus/ops-pat-array-whole/nested.accept.prvb`, `litmus/ops-pat-array-whole/pair.accept.prvb`, `litmus/ops-pat-array-whole/parameter.accept.prvb`, `litmus/ops-pat-array-whole/reuse.reject.prvb`, `litmus/ops-pat-array-whole/variant.accept.prvb` |
| `ops.pat.array.skip` | `litmus/ops-pat-array-skip/ends.accept.prvb`, `litmus/ops-pat-array-skip/linear.reject.prvb`, `litmus/ops-pat-array-skip/rest.reject.prvb`, `litmus/ops-pat-array-skip/wild.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The length must be known during checking, before specialization. No new syntax. |
| Contracts, logic and proofs | The snapshot of each binding is the corresponding element of the input snapshot. |
| Ownership and permissions | A successful arm takes the entire input. A failed guard moves nothing. Skipped parts must be discardable. |
| Erasure and runtime behavior | Transfer each part once and end discarded parts in the ordinary array drop order. No replacement allocation. |
| Modules, compilation and caching | No signature change. Invalidate cached bodies when Core gains the operation. |
| C interoperability | No layout or calling convention change. |
| Diagnostics | Distinguish an unknown length, a skipped linear part and an owned rest binding. |
| Trust model and Lean model | Add the same consuming rule to Core and its executable Lean model. No new trusted primitive or axiom. |

## Alternatives

Keeping only borrowed patterns prevents taking ownership of both jobs.
An indexed move would require tracking holes and their drop obligations.
An owned rest binding would also need a rule computing the residual type
and its length. Neither extension is needed to split the pair.

## Prior art

[Rust slice patterns](https://doc.rust-lang.org/reference/patterns.html#slice-patterns)
cover arrays and slices. Proverb also checks whether each omitted element
permits discard.

## Unresolved questions

[The decision issue](../../issues/whole-array-patterns.md) blocks implementation.
After acceptance, add the consuming Core rule and matching Lean checks,
then lower source patterns and exercise all backends. Verify a failed
guard, zero length, a second use of the input, linear omissions, and drop
counts for both named and skipped elements. Run the boundary examples
and retain the existing indexed-move rejection.
