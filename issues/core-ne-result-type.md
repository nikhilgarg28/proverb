# The core checker types `ne` as its operands, and the interpreter gives a `bool`

- **Kind:** soundness
- **Status:** open
- **Rules:** `core.check.prim`

## What is accepted

The core checker types the result of a primitive as `bool` for `eq` and
`lt` only, and as the type of its operands otherwise
(`lean/Proverb/Check.lean`, and `compiler/crates/core/src/check.rs`, which
agrees with it). The model's interpreter evaluates `ne` to a `bool`
(`lean/Proverb/Dyn.lean`). So the checker accepts

```
var x: int(32);
x := ne(1, 2);
return (move x)
```

and running it puts a `bool` in a place of type `int(32)`.

## Why it should not be

`core.check.prim` gives each primitive a signature; `ne`'s is a comparison,
and its result is a `bool`. A checked program must not reach a state the
interpreter has no rule for.

## Impact

None yet in what the compiler produces: elaboration writes `a != b` as
`eq` and a negation, and nothing else emits `ne`. A core program written
by hand or by another tool can reach the mismatch.

## Log

### 2026-11-30, elaboration

Found when elaboration first emitted comparisons.
