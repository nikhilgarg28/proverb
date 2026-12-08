# The empty charter is valid

- **Status:** accepted

The deed invariant applies to every asset, including one with no
deeds. The join of no stakes is `empty()`, so each `Charter`
implementation supplies `valid_empty() -> @(valid(empty()))`.

For fractional ownership, no stakes sum to zero, which is valid.
An uninitialized allocation is different: its permission describes owned
storage that has not been initialized. Empty ownership grants no access
to that storage.

## Alternatives

Restricting the invariant to assets with deeds avoids an explicit
empty-validity law, but leaves the empty case outside the statement.
Requiring the law keeps one invariant for empty and nonempty assets.
It adds a proof obligation to each charter implementation.

The existing identity, commutativity and validity-of-parts laws already
imply `valid(empty())` whenever any valid charter value exists. Thus the
new law excludes only charters with no valid values, for which no deed
could be created. It does not require a deed while preparing a logical
charter value or require every intermediate value to be valid. Create
still requires validity of its input; Update still preserves every frame.

## Decision

Require empty validity as the fifth charter law. It is proved by each
charter implementation, not added as a trusted axiom.

## Rules

| Rule | Meaning |
|---|---|
| `perm.charter.empty` | Every charter proves that its empty stake is valid |
| `perm.invariant` | The invariant also covers assets with no deeds |
