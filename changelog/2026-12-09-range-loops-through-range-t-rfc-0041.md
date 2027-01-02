# Range loops through `Range<T>` ([RFC 0041](../design/rfcs/0041-range-loops.md))

2026-12-09

- The built-in `for i in a..b` (`ops.for`) is retired: `a..b` builds
  std's `Range<T>` (`ops.range`), and `for` steps it like any iterator.
- `Iterator` gains `within(origin, now)` and two laws; a loop knows
  `within(start, it)` at every step, so a range loop's body knows
  `a <= i && i < b` (`gen.std.iter.within`).
- An implementation may restate a member's signature with its own logic
  members written out; a call that selects it sees the restatement
  (`gen.trait.contract.restate`). RFC 0008's opening rules are unchanged.
