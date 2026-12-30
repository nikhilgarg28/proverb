# Move large values without copying them at each call

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Labels:** lowering, llvm, perf

## Goal

A value of more than four words goes to a Proverb function by address, and so
does its result (RFC 0129). The LLVM backend then copies more than it needs:
the callee copies the argument into a slot of its own, a result is built in a
temporary and copied to where it belongs, and `return f(x)` copies the
result of `f` once more. A value that is moved needs none of these copies.

```proverb
pub struct Big { pub a: [u64; 64], pub n: u64 }
fn step(b: Big, k: u64) -> Big {
    if k < 2 { let mut c = b; c.n = c.n.wrapping_add(k); return c; }
    let d = step(b, k - 1);
    step(d, k - 2)
}
```

## Approach

This is lowering, not an optimization pass over the program: Core already says
which operands are moves, and erasure drops the difference. The compiler has
no rewrite layer of its own
([decision](../design/decisions/release-pipeline-has-no-shared-rewrite-layer.md)).
`values.modes.meaning` says that whether a pointer or a copy is passed is not
observable, so no rule changes.

1. **Keep the move.** A by-value argument in the runtime IR records whether its
   operand was a `Move` of a whole place. The Lean model of erasure
   (`IArg` in `Erase.lean`) records the same, and `lean-compare erase`
   compares it.
2. **The callee owns the bytes at the address.** It uses the parameter where it
   lies, and may write there. The caller passes the address of the place that
   it moves from. For a copy, or anything that is not a move of a whole
   local, the caller makes the copy that the callee makes today.
3. **The result goes to its place.** For `p = f(..)`, where `p` is a whole
   local and no argument of the call is, or lies in, `p`, the caller passes the
   address of `p`. In every other case it keeps the temporary.
4. **A returned local is the result.** If every `return` that returns a value
   returns the same local, and that local is not a parameter, it lives at the
   result's address from the start. `return f(x)` then has no copy left.

Steps 2 and 3 are a change to how all Proverb functions call each other, so
they apply to direct calls, calls through function pointers, thunks, exports'
adapters and drop glue alike. Each step is a commit of its own, with its
tests, and can be reviewed alone.

## Required behavior

- An argument is never lent at an address that the caller reads again before it
  writes it. This includes the same value passed twice, `x = f(x)`, a value
  moved in a loop, one that is moved on only one path, a field or an element
  moved out of a larger value, and the payload of a matched enum.
- The result's address never overlaps an argument's.
- A static, a value behind a borrow and a constant are never lent as an
  argument that the callee may write.
- Foreign calls, and values up to four words, are passed as now.
- Cranelift and C keep their convention. Nothing links their Proverb
  functions with LLVM's.

## Out of scope

Removing copies between two locals of one function, and field by field
construction in place.

## How it is verified

- New programs in `source-runs`, one for each case in the first point above. Each
  calls a function that overwrites its parameter and then checks what
  the caller still owns. Each has a recursive callee with two calls of itself,
  since LLVM inlines any smaller one and the test would then test nothing.
- Every such test fails when the condition it guards is removed. The pull
  request says which condition was removed for which test.
- A test on the emitted LLVM IR: `step` above has no `memcpy` or `memmove` of
  the whole value on the path with the two calls, where it has three.
- `cargo xtask lean-compare erase`, `cargo xtask diff-run` and
  `cargo xtask diff-run --fuzz 2000`, in which `--fuzz` programs must include
  values over four words by move and by copy. If the generator makes none,
  extend it.
- `cargo xtask bench` and release build times before and after.

## Log

### 2026-12-30, comparison with Rust 1.101

On an M5 Pro, `step` with 520-byte values took 296 ms and Rust 115 ms. Its
frame was 1,568 bytes and Rust's 528. Leaving out only the callee's copy gained
4%, so the result's copies matter as much. Rust passes the address of a moved
value and builds the result of a tail call in the caller's slot without any
optimization of its own intermediate code: the time was the same with
`-Zmir-opt-level=0`.
