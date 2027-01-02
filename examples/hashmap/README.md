# 03 · Generic hash map

The [map](src/lib.prvb) uses linear probing over a caller-owned slice of
`Slot<K, V>`. Keys implement `Copy`, `Eq` and `Key`. An implementation
defines a logical `hash_code` and proves `hash` returns it. Equivalent keys
must have equal hashes even if their models differ. The `u32` implementation
uses the integer itself. The client tests also define a two-byte key.
Values need only `Copy`.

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

## A spec for repeated writes

The [spec](src/spec.prvb) offers `api::put` when the caller can rule out
a full table without this key. The [implementation](src/impl.prvb) calls
`insert` and proves its error branch impossible. The [client](tests/updates.prvb)
proves that any nonempty sequence of writes to that key leaves its last
value readable. It uses only the public facts about each write and read,
without walking the probe order.

## Checked guarantees

The [generic client](tests/map.prvb#L197-L239) proves that after a successful
`insert`, an immediate `get` on the same slice with the same key returns
`Some(value)` in the model. This includes replacement and works even when
the input has duplicate keys. An error requires every slot to hold a live,
unequal key. One known tombstone anywhere rules out failure.

The [diary](DIARY.md#get-after-insert) explains how the probe order proof
works, why membership alone fell short and how much checking it cost.
A lookup hit also proves pair membership. A miss needn't imply physical
absence.

The [second scenario](src/spec.prvb) writes a key, removes a different
one and reads the original. The [client loop](tests/updates.prvb#L59)
proves the result for any number of insertions and removals on other
keys. Its first insert requires room. Later insertions can fail. Different
keys may have the same hash. The test starts with a collision at slot zero.

This guarantee preserves a visible binding. It does not show that a
removed key becomes absent or that growth preserves all bindings.
An arbitrary input slice can even hold two copies of the same key.
See [the counterexamples](DIARY.md#keeping-another-key-readable).

## Checks

After [building the driver](../PROGRAMS.md#run-a-benchmark), run from the root

```sh
compiler/target/release/proverb test --manifest-path examples/hashmap/Proverb.toml
python3 examples/bench.py hashmap --samples 10
```

The [client tests](tests/map.prvb) compare 512 deterministic operations
against a linear list of pairs. After every operation they check the size
and all 17 candidate keys, including absent ones. Other tests cover growth,
wraparound, duplicate keys, full-circuit tombstone reuse with a value
that has no equality operator, replacement after deletion, and capacities
zero and one.

## Work per call

[bench](src/main.prvb) fills 16 slots, rehashes into 64 and inserts 32 more
keys. It removes every third key, reinserts those 16 with new values and
looks up all 48. Keys are `seed + 64 * i`, so all share a home slot in both
tables. The checksum starts with the sum of removed values and folds in
each final value in key order using wrapping multiply by 31 and addition.
The [four answers](bench.json) were calculated independently from a list
of pairs. Table initialization and rehashing are timed. See the
[first measurements](DIARY.md#timings) for a run with spread-out keys.
