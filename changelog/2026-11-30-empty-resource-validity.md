# Empty resource validity

2026-11-30

- Every `Resource` implementation proves `valid(empty())` as a fifth law.
  The token invariant includes locations with no tokens. Previously the
  specification asserted that invariant without an empty-validity law,
  while the Lean model restricted it to locations with tokens. Empty
  ownership does not mean uninitialized storage. Model, compiler and
  example updates are tracked for the core section's implementation pass.
  (`perm.resource.empty`, `perm.invariant`)
