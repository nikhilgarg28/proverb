# `for` loops and kept facts

- **Status:** proposed

## The problem

A fact kept across a loop is a `let mut` binding with a declared type, a
template over the places it reads. It is declared before the loop and
reassigned in the body (`logic.kept`). This works for `while` and `loop`.

A `for i in a..b` breaks it in two ways.

1. **Scope.** The binding is declared before the loop, where `i` does not
   exist, so its template cannot mention `i`.
2. **Timing.** `i` advances between iterations, at a point where no user
   code runs. A fact about `i` becomes a fact about the old `i` there, and
   there is nowhere to write the reassignment.

The second is the real obstacle. An initialization block alone solves only
the first.

The requirement is to solve this with the general `let mut` mechanism and
not with a loop-specific invariant clause.

## What already works

A kept binding that does not mention `i` needs nothing new:

```
let mut size: @(seen.len() === g.n) = _;
for j in 0..gr.adj[u].len() {
    ..
    seen[w.v as usize] = true;
    size = _;
}
```

In the program study most `for`-shaped loops were of this kind, or kept
nothing at all (matrix multiply, graph search). The ones that keep a fact
about the counter are accumulations (`sum`, `partition`).

## Options

### A. Do nothing: a loop that keeps a fact about its counter is a `while`

```
let mut total = 0u64;
let mut i = 0usize;
let mut part: @(total === sum(xs.take(i))) = _;
while i < xs.len() {
    total += xs[i];
    i += 1;
    part = sum_step(part, _);
}
```

- No new rule. The counter is an ordinary variable, the increment is a
  visible statement, and the reassignment follows it.
- Costs two lines over a `for` (the declaration and the increment), and the
  bound fact comes from the loop condition instead of the range.

### B. The loop variable advances at a visible point

The body ends with a block that runs after the increment:

```
let mut total = 0u64;
for i in 0..xs.len() with (part: @(total === sum(xs.take(i))) = _) {
    total += xs[i];
} then {
    part = sum_step(part, _);      // i has already advanced here
}
```

- `with (..)` declares ordinary `let mut` bindings where `i` is in scope.
  They are checked at the start value and live until the loop ends.
- In the `then` block `i` is the next value, so the existing rule (an
  assignment is checked against the template at the current versions)
  applies unchanged.
- Costs a second block. A proof that needs a value from the body has to
  get it through an outer variable.

### C. An assignment in the body is checked at the next value

```
for i in 0..xs.len() with (part: @(total === sum(xs.take(i))) = _) {
    total += xs[i];
    part = sum_step(part, _);      // checked at i + 1
}
```

- One block, and the proof sits beside the code it is about.
- Needs one new typing rule: in a `for` body, an assignment to a binding
  whose template mentions the loop variable is checked with the loop
  variable's next value. That is a special case for `for`, which is what
  the requirement asks to avoid. It is the same idea as a `keep` clause
  with different spelling.

### D. The loop is an expression that carries state

The loop names the values it carries; the body evaluates to their next
values; the loop evaluates to their final values.

```
let (total, part) =
    for i in 0..xs.len()
        from (total: u64 = 0, part: @(total === sum(xs.take(i))) = _)
    {
        let t = total + xs[i];
        (t, sum_step(part, _))     // the next state: checked at i + 1
    };
```

- The carried values are a tuple whose types may mention `i` and each
  other. The body is a function from the state at `i` to the state at
  `i + 1`, so "checked at the next value" is not a special rule; it is the
  type of the body.
- It handles runtime accumulators and proofs in the same way, so it is not
  specific to invariants.
- It is a second way to carry state, beside `let mut`. `while` loops would
  keep using `let mut`.
- `break` has no natural result type, since the state's type depends on
  `i`. Either `break` is not allowed in this form, or the loop's result is
  an enum of "finished" and "stopped at `j`".

## Assessment

| | New rules | Uses `let mut` kept bindings | Proof beside the code | `break` |
|---|---|---|---|---|
| A, `while` | None | Yes | Yes | Yes |
| B, `then` block | A declaration clause and a block | Yes | No | Yes |
| C, checked at next | A declaration clause and a typing rule | Yes, with a special case | Yes | Yes |
| D, state-carrying | A new loop form | No | Yes | Awkward |

A is the only option that adds nothing and keeps one mechanism. B is the
only extension that uses the `let mut` mechanism without changing its
typing rule. D is the cleanest in principle and the furthest from the
existing mechanism.

The specification currently states A (`ops.for.kept`): a `for` keeps no
fact about its loop variable, and such a loop is written as a `while`.

## Recommendation

Stay with A until real code shows the two extra lines matter. If an
extension is wanted, B is the one consistent with the requirement.
