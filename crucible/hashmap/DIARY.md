# 03 · Hash map diary

## Can another package rely on lookup?

I tried to use the map from a client that had just inserted a pair.
There are two facts I'd like to use after that call.

1. The pair exists in the table.
2. Looking up the key will return exactly the value I inserted.

I got the first. The [model](src/lib.prvb) defines `contains` as the
existence of a live slot with an equivalent key and the specified value.
It says nothing about which bucket to start at or which path to probe.
This made the same predicate useful across the public API.

- Successful insertion establishes membership in the new table. A returned
  old value belonged to the old table. Failure keeps the table and returns
  the input pair.
- A lookup hit or a removed value proves membership before the call.
  A failed removal leaves the table unchanged.

The [client](tests/map.prvb) calls a function that **requires** membership
after both insert and lookup. No runtime scan or assertion supplies the
evidence. But replacing `assert(v == value)` with `prove!(v === value)`
in that same client got P0312. Both pairs could exist. Also, `None`
from lookup makes no claim at all. To close the gap I'd need uniqueness
and a reason every live key is reachable before the first empty slot.
That invariant would have to survive rehashing and deletion.

## What changed under edits

Reversing the branch to accept unequal keys failed at the membership
witness. Writing `Deleted` instead of the input pair failed at the
post-write equality. Trying to grow 16 slots into 16 failed at the call.

Even `key == k` in place of `k == key` got P0312. I could supply the
missing direction with one explicit use of the symmetry law in the
last argument of `witness`.

```proverb
<ModelOf<K> as PartialEquiv>::symm(model!(key), model!(k), _)
```

The most revealing bug was deleting to `Empty` instead of `Deleted`.
That checks. It hides later keys in the same cluster, but every lookup
that still succeeds tells the truth. Both `collision_across_zero` and
the linear reference caught it. The six tests passed on the final
version. Checking all 17 keys after **each** operation was worth more
than comparing just the final contents.

## Practical costs

I first put the slots inside a const-generic struct. I got as far as a
working map, then struggled to connect the length of the array field's
logical list to its capacity. The standard library uses
`element_snapshots` and `snapshot_size` internally. They aren't available
to this client. With a slice I could use public `snapshots` and
`written`, lift equality through `Slot::model` with `congr`, and package
the index as an existential witness. This worked, at a price. Clients
now see slots and must preserve their layout between calls.

The generic key and value types felt familiar. The [hash module](../../std/hash.prvb)
is still a placeholder, so I defined `Key`. I also couldn't give the
benchmark's defined `extern fn` a `Heap` requirement for a growing
`Vec`. Explicit growth to a larger inline array worked. The type checker
discharged the capacity inequality at both call sites.

### Reduced cases

A Rust-style `?` in this library got P0300 at the question mark.
An explicit `match` with an early return checked.

```proverb
pub struct Bag<K: Copy, V: Copy, const N: usize> { xs: [(K,V); N] }
impl<K: Copy + Eq, V: Copy, const N: usize> Bag<K, V, N> {
    fn index(&self, _key: K) -> (r: Option<usize>)
        gives(@(match r { Some(i) => i < N, None => true }))
    { None }
    pub fn get(&self, key: K) -> Option<V> {
        let i = self.index(key)?;
        let (_, v) = self.xs[i];
        Some(v)
    }
}
```

The first zero-capacity test hit a compiler bug. Both `check` and `build`
reported P0900, “repetition requires a positive length”, on this binary.

```proverb
fn fill<const N: usize>() -> [u8; N] { [0u8; N] }
fn main() -> u32 {
    let a = fill<0>();
    a.len() as u32
}
```

I constrained `new` to positive capacities. The empty-slice test still
runs against an explicitly typed `[]`.

## Timings

In the [shared run](../README.md#measurements) the median check was
211.59 ms, development build 236.99 ms, unchanged rebuild 224.31 ms,
and release build 330.11 ms. All 13 typed bodies were reused on every
rebuild. The colliding workload took 5.53 µs per call over batches of
16,384.

I repeated the runtime measurement in ten alternating pairs, changing
only the key stride from 64 to 1. The same operations and expected
checksums took 5.14 µs clustered and 0.90 µs spread out. Probe order
made a much larger difference than I could have learned from a single
throughput number.
