# Check an option match in a proof block with an explicit goal

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
- **Blocks:** direct reasoning about a successful allocation result
- **Rules:** `logic.match.refine`, `logic.prove`

## Reproducer

P0300 reports an unsupported proposition shape for the proof match.
A runtime `let Some` with a proof of impossibility in the other arm works.

```proverb
fn result(r: Option<usize>) needs(@(r === Some(0))) {
    prove!(r === Some(0)) by {
        match r {
            Some(_) => _,
            None => std::ops::unreachable(_),
        }
    };
}
```

## Done when

Check the selected constructor against the stated goal in both arms.
Dropping the equality precondition must fail. Keep proof elimination
separate from runtime computation.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

The elaborator passes an equation for the current read into each written
arm, then applies the resulting proof to reflexivity. This uses the
existing rule for non-variable scrutinees in `logic.match.refine`. It
does not ask proof search to invent a split or compute a runtime value.

The driver test `a_proof_match_uses_the_equation_of_the_current_read`
checks this example, a named equation and the payload. Removing the premise,
changing the constructor or payload, overwriting `r` or matching another
value each fails with P0312. The original succeeds again on the same cache.
In the allocator's `reclaim`, the last allocation now admits this proof
of `Some(0)`. Claiming `Some(1)` instead fails.
