# Prove `s[n..]` in bounds when the length is stated as `s.len() === N`

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #790
- **Rules:** `logic.hole.linear.facts`

## Goal

This function is refused with P0312, "cannot prove that `s[1..]` is in
bounds":

```
fn rest(s: &[u32]) needs(@(s.len() === 3)) { let _t = &s[1..]; }
```

So are `s[0..]` with `s.len() === 0` or `=== 1`, the same with `&mut`, and the
same with `s.len() == 3`. A stated `let h: @(1 <= s.len()) = _;` is proved and
does not help. All of these are accepted:

- the length written the other way round, `3 === s.len()`;
- both ends written, `&s[1..3]`, or only the upper one, `&s[..0]`.

std states lengths as `s.len() === N`, so a caller that has only the contract
of a function such as `as_slice` meets the refusal.

## Verification

The refused forms above are accepted. `array-contracts.prvb` in
`compiler/crates/testkit/tests/source-runs` can then write `[..0]`, `[3..3]`
and the like as `[n..]`.

## Log

### 2026-12-25, turning std's `.prvb.in` files into ordinary tests

Found when a caller of std's array views stopped at `&empty[0..]`. Compilers
of 2026-12-24 refuse it too. The work on index bounds takes it up after
PR 665.

### 2026-12-26, after PR 790

Every refused form above is accepted on main, shared and exclusive, and
`s[4..]` with `s.len() === 3` is still refused. `array-contracts.prvb` returns
42 with `[0..]`, `[1..]` and `[3..]` in it too. It keeps its ranges, because
`slice-of-known-length.prvb` in the same directory now covers the open ones.
