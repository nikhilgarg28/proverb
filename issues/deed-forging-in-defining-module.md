# A defining module can forge its own permissions

- **Kind:** soundness
- **Status:** later
- **Blocks:** nothing; accepted as a documented trust-base widening
- **Rules:** `perm.rules`, `trust.base`, D4 and D19 of [perms-as-structs](perms-as-structs.md)

## Problem

Under [perms-as-structs](perms-as-structs.md), a permission is a struct with
private fields, so only its own module can build one (D4). That stops
clients. It does not stop the defining module: any checked function in
`std::perm` can write

```
fn forge<C: Charter, a: Asset<C>, s: C>() -> Deed<C, a, s> { Deed { _seal: () } }
```

and break the ledger invariant (`perm.invariant`) without any trusted
declaration. The same holds for `Alive` in `std::lifetime`, the memory
permissions in `std::mem`, and the roots in their module.

So the trusted base is the whole defining module, not only the six deed
rules and the other listed trusted declarations.

## Decision for now

Accepted (Nikhil, 2026-12-16, D19 (b)): treat each defining module as
trusted and record that in TRUST.md. Keep those modules small and review
every function in them as trusted code.

## Possible fixes, for later

- **Trusted types:** `pub trusted "reason" struct Deed<..>;`, declared without
  fields, has no constructor or destructor anywhere. Its values come only
  from trusted declarations, as a bodyless `trusted fn` mirrors. The
  trusted base is then exactly the listed declarations.
- **Construction authority:** a struct names the declarations allowed to
  build it, and Core checks that only they do.

## Log

### 2026-12-16
Raised by Codex's review of PR #257; filed at Nikhil's request.
