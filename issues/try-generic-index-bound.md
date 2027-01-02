# Keep the index fact through a generic method call with question mark

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973 (73a768244)
- **Blocks:** idiomatic early return in the map
- **Rules:** `ops.try`, `ops.try.fact`

## Reproducer

Check the example. P0300 at `?` says the expression could not be
typed. Writing the two match arms explicitly worked in the map.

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

## Done when

Check the same dependent bound through both forms. Test a method
returning a real index and one returning None. With the bound removed
indexing must still require a proof. No change to residual conversion.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

A generic client ran the hit and miss cases. Removing the returned
bound still failed at the index. The only fallback checks both
projections independently of the unsupported bounds.
