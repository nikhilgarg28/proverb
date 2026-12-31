# A by-value let that only copies a field prevents returning the whole struct

- **Kind:** task
- **Status:** open
- **Blocks:** whole-place use after a non-moving record pattern
- **Rules:** `ops.pat.let-place`, `values.open.move`, `core.check.move`

## Reproducer

```proverb
struct Q { a: u32, b: u32 }
fn f(q: Q) -> Q { let Q { a, .. } = q; q }
```

The compiler reports P0907 when returning `q`. The field `a` is copied
and `..` leaves `b` in place. Both fields are present, so `q` should be whole.

## Required behavior

Accept the example above and keep accepting the equivalent
`match q { Q { a, .. } => q }` and the tuple version. Check that a real
move of a non-Copy field still requires refilling it before a whole use.
Fix the lowering without relaxing Core's whole-place check.

## Log

### 2026-12-31, PR #1149

[Review](https://github.com/nikhilgarg28/proverb/pull/1149#issuecomment-8247770854)
reproduced this on main and with #1147 and #1148. No linear part is involved.
