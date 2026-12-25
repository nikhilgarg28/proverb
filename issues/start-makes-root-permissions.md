# Any program can call the function that makes the root permissions

- **Kind:** soundness
- **Status:** open
- **Blocks:** the build of RFC 0137, whose guarantee it breaks
- **Rules:** `fn.entry.roots`, `perm.root.copy`

## What is accepted

`std::perm::start` makes the three root permissions for the host, and it is public.
This program checks, and aborts when it runs, though its `main` lists nothing:

```
use std::perm::{Abort, start};

fn make() gives(Abort) { let (a, h, g) = start(); }
fn main() -> u32 { make(); assert(false); 0 }
```

## Why it should not be

`fn.entry.roots` says that a root permission comes to exist in no other way than
through the list of an entry.

## Impact

A signature without `Abort`, `Heap` or `Globals` guarantees nothing about a function
whose body calls `start`. No memory error follows: no rule relies on there being
one of each. Closed when only the host's generated entry can call `start`, and
`litmus-packages/copy-permissions/calls-start.reject.json` is rejected.

## Log

### 2026-12-25, review of RFC 0137

Found again by the review. It was noted as open when `start` was built
([std-start-builds-the-roots](../design/decisions/std-start-builds-the-roots.md)),
without an issue.
