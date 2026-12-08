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

### 2026-12-08, fresh-session review

A review in a separate session found three blockers and seven should-fix
items. Fixed in the draft: each root has its own language item
(`root.fs` and so on), since RFC 0018 gives an item to one declaration;
the rows say what a root authorizes rather than what a function depends
on, the determinism claim is kept only for every root out of reach, and
an operation two rows describe needs both; `Heap` covers memory the
caller receives or that outlives the call; `Stdio` excepts `abort`'s
diagnostic; `Env` covers changing as well as reading; the revision table
gains `perm.token`/`perm.define`/`mod.std.builtin`,
`perm.fungible.builtin`, `mem.alloc.heap`/`mem.alloc.sys`, `mod.prelude`,
`trust.abi.pointer`, `trust.import.contract` and RFC 0018's table; three
rejected examples were added and one corrected.

Put to the owner, with the draft written on the recommendation: I/O
through a permission obtained under a root needs no further root, and a
raw descriptor needs `Host`; an import that lists a root has no function
value (`trust.import.roots.address`), which also closes the gap for
RFC 0003's roots; a root-free import's result depends only on its
arguments and permissions, with C library state under `Globals`; no
trusted declaration may create a thread until `Threads` exists; every
root is in the prelude.

### 2026-12-08, owner, answers to the review

The owner agreed with all five recommendations: I/O through a permission
obtained under a root needs no further root, and a raw descriptor needs
`Host`; an import that lists a root has no function value; a root-free
import's result depends only on its arguments and permissions, with C
library state under `Globals`; no trusted declaration creates a thread
until `Threads` exists; every root is in the prelude. The draft already
said so. RFC 0019 is marked proposed; its acceptance remains the owner's.
