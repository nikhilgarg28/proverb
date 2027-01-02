# Recursive and nested logical types ([RFC 0031](../design/rfcs/0031-recursive-logical-types.md))

2026-12-09

- Accepted, not yet in force: a logical struct or enum may mention itself,
  directly or nested through another logical type's parameter (a `Tree`
  with `Seq<Tree>` children). Every logical type becomes an inductive
  declaration of the kernel, with positivity checked and nested
  occurrences turned into auxiliary mutual types. Logic fns over nested
  types recurse by a measure (`size_by`); permissions, runtime fields and
  recursive `perm` records stay out.
