# Make a checked addition usable in an executable

- **Kind:** task
- **Status:** open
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
