# The permissions of threads and fibers need no import (RFC 0192, accepted)

2026-12-29

- `Spawn`, `Suspend`, `Deadlock` and `Schedule` are used without an import, like `Abort`, `Heap` and `Globals`
  (`mod.prelude`).
