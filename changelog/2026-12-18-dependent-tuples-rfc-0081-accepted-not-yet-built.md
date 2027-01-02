# Dependent tuples (RFC 0081, accepted, not yet built)

2026-12-18

- A tuple type may name its components and let later components mention
  earlier ones, `(r: u32, @(a <= r))`, anywhere a type is written, under the
  rules for a struct's dependent fields (`types.tuple.dependent`). Types
  that differ only in names are the same; proof components leave the model;
  mentioning a `mut` local or `&mut` parameter is rejected (P0268).
- Grammar: a tuple type's components may be written `name: type`
  (`syntax.type.tuple.dependent`).
