# When a maximum is only an upper bound

A colleague implements `max`. Your tests pass. Then a caller asks if `max(2, 5)` could ever return `6`. You look at the two promises in the signature.

```text
a ≤ r
b ≤ r
```

Six satisfies both. So does a million. An implementation can be perfectly correct and its signature can still leave a caller unable to prove what they need.

## What does the caller need?

Imagine using the larger of two valid indices to read a slice. You know the slice contains both positions. If the result is one of those positions, the read is in bounds. Knowing only that the result is at least as large as both positions gives you no such guarantee.

For unsigned integers, a third condition settles it.

```text
r = a  or  r = b
```

Try changing the inputs in the [contract exercise](../../website/templates/play.html). Watch what happens when the inputs are equal. The first two inequalities still admit plenty of answers. The third condition leaves just one.

## Read the actual program

The [generic maximum test](../../compiler/crates/elab/tests/generic-max-u32.prvb) chooses an input in each branch. Its declared guarantee uses an ordering trait and gives the caller two ordering facts. In the [Tour](../../website/templates/tour.html) you can inspect the implementation and run it.

The distinction matters whenever you publish a function. Callers build on what the signature promises. If a caller depends on something stronger, make that dependency explicit.
