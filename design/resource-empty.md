# The empty resource is valid

- **Status:** accepted

The token invariant applies to every location, including one with no
tokens. The join of no contributions is `empty()`, so each `Resource`
implementation supplies `valid_empty() -> @(valid(empty()))`.

For fractional ownership, no contributions sum to zero, which is valid.
An uninitialized allocation is different: its permission describes owned
storage that has not been initialized. Empty ownership grants no access
to that storage.

## Alternatives

Restricting the invariant to locations with tokens avoids an explicit
empty-validity law, but leaves the empty case outside the statement.
Requiring the law keeps one invariant for empty and nonempty locations.
It adds a proof obligation to each resource implementation.

The existing identity, commutativity and validity-of-parts laws already
imply `valid(empty())` whenever any valid resource value exists. Thus the
new law excludes only resources with no valid values, for which no token
could be created. It does not require a token while preparing a logical
resource value or require every intermediate value to be valid. Create
still requires validity of its input; Update still preserves every frame.

## Decision

Require empty validity as the fifth resource law. It is proved by each
resource implementation, not added as a trusted axiom.

## Rules

| Rule | Meaning |
|---|---|
| `perm.resource.empty` | Every resource proves that its empty contribution is valid |
| `perm.invariant` | The invariant also covers locations with no tokens |
