# The permissions that a program starts with are `Copy`, and passed by value

- **Aliases:** —
- **Date (UTC):** 2026-12-25 09:46Z
- **Rules or area:** `perm.copy`, `perm.root.copy`, `fn.contract.find.copy` (proposed); `perm.root`, `perm.value`, `types.class.perms`
- **Source:** the owner, in the design of threads: "sounds like we could make Abort etc just Copy and have everyone take Abort, not &Abort?"
- **Serves:** —
- **Recorded in:** RFC 0137, not accepted yet; [copy-permissions](../../issues/copy-permissions.md)
- **Audit:** Changes RFC 0003 and RFC 0080 (D24), where the roots are never `Copy` and are lent by `&`
