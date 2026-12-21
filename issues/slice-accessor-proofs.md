# Prove adjacent slice loans and range contents

- **Kind:** task
- **Status:** open
- **Blocks:** shared and exclusive split accessors in std::slice
- **Rules:** `fn.accessor.one`, `fn.accessor.restore`, `types.slice`

## Task

The following reduced example on bef754b reports P0307 for the returned
places. It is a compiler probe, omitting the public content guarantees.

```
fn split_at_mut<T: ?Discard>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T])
    needs(@(mid <= s.len()))
{
    (s[..mid], s[mid..])
}
```

Prove disjointness of adjacent half-open ranges, including empty ranges at
either end. Keep rejecting actual overlap and parent access during exclusive
loans. Verify that after writes to both parts and the end of both loans the
parent contains exactly the two final parts in order.

The shared version also needs a way to state the contents. A named pair
of shared results with `gives(@(left === s[..mid]), @(right === s[mid..]))`
currently reports P0300 during elaboration of the first range. Cover the
logical range expressions and reject a contract that exchanges the halves.
Use the same element model as array indexing. No heap operations are needed.

## Log

### 2026-12-21
Reproduced both diagnostics with the source checker while adding the first
shared slice accessors.
