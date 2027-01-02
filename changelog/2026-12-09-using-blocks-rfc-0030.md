# `using` blocks (RFC 0030)

2026-12-09

- A `using` scope always has a body: `using [<k>] HEAD [as PAT] { BODY }`.
  Several scopes are one tuple head, `using (a, b) as (x, y) { .. }`; a
  tuple of scopes is a scope (`gen.scope.tuple`), checked in Core by
  `core.check.enter.tuple`, and a tuple of permissions is a permission.
- The key is named by a binder before the head, `using<k>`. The keyword
  stays `using`, reserved; `with` is an ordinary name.
- The owner accepted the RFC on PR #134 (2026-12-09).
