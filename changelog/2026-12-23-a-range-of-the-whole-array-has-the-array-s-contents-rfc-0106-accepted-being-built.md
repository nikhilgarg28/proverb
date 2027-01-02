# A range of the whole array has the array's contents (RFC 0106, accepted, being built)

2026-12-23

- `a[..]`, `a[0..]` and `a[0..3]` on an array of 3 have the array's own
  element list in Core, so facts carry between them and `a`
  (`core.check.element`, `core.check.call.part`, `core.check.alias`). Before,
  Core described them by a different term, and `sort(&mut a[..])` followed by
  `binary_search(&a[..], &key)` was refused.
- A contract about `a[0..hi]` called with `hi` equal to the full length no
  longer matches the caller's `a[..]` by itself.
