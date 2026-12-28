# 03 · Generic hash map

The [map](src/lib.prvb) uses linear probing over a caller-owned slice of
`Slot<K, V>`. Keys implement `Copy`, `Eq` and `Key::hash`. Values implement
`Copy`. Equal keys must have equal hashes. The example `u32` implementation
uses the integer itself. The client tests also define a two-byte key.

Start with `new<K, V, N>()` for positive capacity. Keep the table intact
between calls. Editing its slots or changing their order can break lookup.
A zero-length slice is a valid full table.

- `insert` returns `Ok(None)` for a new key, `Ok(Some(old))` for an update,
  or the input pair in `Err` when full. Updates work in a full table.
- `get` and `remove` return an optional value. Deletion leaves a tombstone.
  A probe remembers the first tombstone and keeps looking for the key.
- `grow<K, V, M>` rehashes live entries into a new array. The caller proves
  the old length is less than `M`. The old table is unchanged. A failed
  reinsertion would return `None`. The proof does not rule that out.
- `len` counts live slots by scanning the table.

The [diary](DIARY.md) separates these intended semantics from the properties
proved by the public contracts. In particular, a successful lookup proves
pair membership. A miss carries no proof of absence.

## Checks

After [building the driver](../README.md#run-a-benchmark), run from the root

```sh
compiler/target/release/proverb test --manifest-path crucible/hashmap/Proverb.toml
python3 crucible/bench.py hashmap --samples 10
```

The [client tests](tests/map.prvb) compare 512 deterministic operations
against a linear list of pairs. After every operation they check the size
and all 17 candidate keys, including absent ones. Other tests cover growth,
a collision that wraps past the last slot, replacement after deletion,
and zero and one slot.

## Work per call

[bench](src/main.prvb) fills 16 slots, rehashes into 64 and inserts 32 more
keys. It removes every third key, reinserts those 16 with new values and
looks up all 48. Keys are `seed + 64 * i`, so all share a home slot in both
tables. The checksum starts with the sum of removed values and folds in
each final value in key order using wrapping multiply by 31 and addition.
The [four answers](bench.json) were calculated independently from a list
of pairs. Table initialization and rehashing are timed. See the
[first measurements](DIARY.md#timings) for a run with spread-out keys.
