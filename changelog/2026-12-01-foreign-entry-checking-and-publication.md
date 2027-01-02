# Foreign-entry checking and publication

2026-12-01

- Preserve the existing nullable C pointer representation of `Option<Ptr<T>>`
  when narrowing the general C-layout guarantee to extern types.
- Limit `core.check.foreign` to function entry obligations. Previously it
  also required core validation of unused extern types, published aliases
  and export names; these publication checks belong to the backend.
- Reject elided `needs(..)` and `gives(..)` on defined extern functions.
  Previously the entry rule did not explicitly address contract elisions.
