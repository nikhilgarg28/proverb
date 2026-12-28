# Identify the assertion that aborted a test

- **Kind:** task
- **Status:** open
- **Blocks:** locating a failing malformed-input or bitmap case
- **Rules:** `ops.assert`, `test.report`

## Reproducer

Run a test with several assertions. LZ4 malformed cases reported an
explicit abort without the failing predicate. Small named tests helped.

```proverb
#[test]
fn report() needs(Abort) {
    assert(true);
    assert(false);
}
```

## Done when

Include the source file and position of a failing assertion in text
and JSON. Test two failing sites in the same test and assert that the
reported site follows the executed branch. Avoid duplicate evaluation,
extra printing requirements on operand types and changes to release ABI.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
