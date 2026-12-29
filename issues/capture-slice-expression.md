# Capture a full slice projection in a snapshot

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973 (13a976ad8)
- **Blocks:** short logical observations in JSON clients
- **Rules:** `logic.capture`, `types.logical.snapshot`

## Reproducer

The direct capture gives P0300. Binding the slice to a local first
and passing that local to `snap!` succeeds.

```proverb
pub fn example() {
    let a = [1u8];
    let _s = std::logical::snapshots<u8>(snap!(a[..]));
}
```

## Done when

Make the full-slice expression work where the corresponding named
loan works, or identify the precise place restriction and give the
binding as a repair. Preserve access checks, bounds and snapshot versions.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

The full-range test checks slice identity, const array length and
agreement with a named loan. The stale snapshot control still fails.
Partial ranges and snapshot methods are outside this issue.
