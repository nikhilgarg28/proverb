# Identify the assertion that aborted a test

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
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

### 2026-12-29, PR #973

The test runner now reports the expression at the executed call to
the built-in assertion. Text includes the source position. JSON
`finished` events include an optional `assertion` object. The checked
assertion body still performs the abort. A test-only argument carries
a site ID. The driver resolves IDs against the current source only on
failure and omits ambiguous or missing locations.

The driver test `test_assertion_location_follows_execution_across_edits`
checks a generic helper with two branches, a side effect in an operand,
an ordinary abort and a line edit with all runtime instances reused.
Changing the second expected byte for the overlapping LZ4 match in
PR #952 identified the comparison in the helper at
`tests/blocks.prvb:28:9` in both output formats.
