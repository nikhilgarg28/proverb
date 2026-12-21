# Prove adjacent slice loans and range contents

- **Kind:** task
- **Status:** open
- **Blocks:** exclusive split accessors in std::slice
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

### 2026-12-21

Shared half-open range models now check. The compiler tests exercise
adjacent mutable results with exact entry contents, reject overlapping
results and check writes through both parts of a nested view at runtime.
The remaining blocker is proving restoration when those loans end.

The source checker rejects `final!(a)` for an exclusive component of a
named pair. Core's range write in `with_part` still has no representation.
Support final snapshots of individual exclusive results, preserve both
slice lengths, and model the splice in Lean and Core. Check that swapping
the final halves or changing any element outside the loan fails. Keep
`split_at_mut` out of the public module until these checks pass.

### 2026-12-21

The restoration branch projects the individual final results and checks
the parent's complete model against two bounded writes. The Lean length
theorem covers arbitrary replacements. In the public signatures each
replacement is the final value of the corresponding loan. The library
tests compare the backing array with Rust after nested loans end.

Remaining work for clients is to prove arithmetic facts about the two
view lengths directly from the range models and to support arbitrary
disjoint selections. The public split does not assume either theorem.
