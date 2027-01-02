# Charter, asset, deed and stake; `perm` records (RFC 0017)

2026-12-08

- Rename the permission algebra: `Resource` is `Charter`, `Loc<R>` is
  `Asset<C>`, `Token<R>(loc, v)` is `Deed<C>(asset, stake)`, and a
  contribution is a stake. The token rules are the deed rules. A resource
  step is a permission step. `Scope::Token<k>` and `Assurance::Token` are
  `Scope::Deed<k>` and `Assurance::Deed`.
- Rename rule identifiers: `perm.resource`, `perm.resource.empty`,
  `perm.loc`, `perm.token`, `logic.kept.token`, `ops.using.token`,
  `mem.tokens` and `core.check.enter.token` become `perm.charter`,
  `perm.charter.empty`, `perm.asset`, `perm.deed`, `logic.kept.deed`,
  `ops.using.deed`, `mem.deeds` and `core.check.enter.pinned`.
- Add `perm.record`: a record with indices is declared
  `perm Name(indices) { fields }` and is always `Logical`. It was written
  `#[derive(Logical)] struct Name(indices) { fields }`, which is now
  rejected.
- The owner accepted the RFC on 2026-12-13.
