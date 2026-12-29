# Make a checked addition usable in an executable

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973 (b2b0fc5e6)
- **Blocks:** checked arithmetic in the LZ4 decoder
- **Rules:** `ops.int.variants`

## Reproducer

Check succeeds. Build reports P0300 for the pending body of
`checked_add` in the generated primitive library.

```proverb
fn main() -> u32 {
    match 3usize.checked_add(4) {
        Some(n) => n as u32,
        None => 0,
    }
}
```

## Done when

Implement the generated method and verify in-range, boundary and
overflow calls on signed and unsigned integers. Keep a separate pending
method in the reachability tests. Preserve the distinction between
checking a declaration and linking a reachable body.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

Signed and unsigned sums and overflow passed on C, Cranelift and LLVM.
The two pending-body checks still exercise reachability via checked_sub.

### 2026-12-29, coordinating with PR #893

The six generated unsigned bodies now match
[the std expansion](https://github.com/nikhilgarg28/proverb/pull/893)
at `c29de3327`. All six signed implementations are unchanged. The pending
declaration tests use signed `checked_sub` because that branch fills in
unsigned subtraction as well. Regenerate the integer file and the
recorded std locals on the combined tree after restacking.

### 2026-12-29, checking the same source at both widths

[The repository job at 0369520bb](https://github.com/nikhilgarg28/proverb/actions/runs/52433835843/job/162199909898)
found a problem with that alignment. The generated comparison used
`18446744073709551615usize`. Checking the same source at 32 bits gave
P0207, masking the expected results of six associated type tests and
one pointer-width test. [The other branch's job](https://github.com/nikhilgarg28/proverb/actions/runs/51979930308/job/160713802416)
also reported the out-of-range literal.

Keep the checked `overflowing_add` approach for both signs when combining
these branches. It uses the operand's width. The existing cross-target
tests cover the reused source. The executable test
`checked_add_returns_exact_sums_and_rejects_overflow` now checks
`usize::MAX + 0` and `usize::MAX + 1` through `checked_add` as well.
