# Which root permissions the host has

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0019; the `needs` blocks of the trusted imports in `std`
- **Rules:** `perm.root`, `perm.root.host`, `perm.root.mark`, `trust.import.roots`, `trust.import.roots.host`

## Question

RFC 0003 gave the language three roots and deferred every other effect on
the operating system. Which roots does the host have, how fine are they,
and where are they declared?

## What it blocks

[RFC 0019](../design/rfcs/0019-host-roots.md), and giving each trusted
import of `std` the roots of its effects.

## Options

Each was decided by the owner on 2026-12-08; see the log.

1. Fine-grained roots plus a catch-all `Host` (chosen), a single `Host`,
   or fine-grained roots only.
2. The list: `Stdio`, `Fs`, `Net`, `Env`, `Clock`, `Random`, `Process`,
   with `Threads` reserved (chosen).
3. `Heap` covers all memory from the operating system, `mmap` included
   (chosen), or only the system allocator, with page mapping under `Host`.
4. Roots other than `Abort` and `Globals` declared in `std` with RFC
   0018's mark (chosen), or every root declared by the specification.
5. Accept RFC 0003 with its three roots now and add these in this RFC
   (chosen), or hold RFC 0003.

## Log

### 2026-12-08, owner, project thread

The owner asked for the full list of privileged permissions that come only
from entry points, naming `Abort`, the system heap and the host, and
expecting more. The list was put to the owner in a document with five
recommendations, and the owner agreed with all five. RFC 0019 drafts them.
The acceptance of RFC 0019 itself remains the owner's.
