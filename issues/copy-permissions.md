# Are the permissions a program starts with `Copy`?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0137 ([root-permissions-are-copy](../design/decisions/root-permissions-are-copy.md))
- **Blocks:** how a new thread gets its permissions (RFC 0134, not written yet)
- **Rules:** `perm.copy`, `perm.root.copy`, `fn.contract.find.copy`

## Question

Are `Abort`, `Heap` and `Globals` `Copy`, and passed by value, as
[RFC 0137](../design/rfcs/0137-copy-permissions.md) proposes?

## Options

1. **`Copy`, by value.** Recommended. A thread, or a closure that is stored,
   takes its own copy, with no rule of its own. A function that is given a
   value with an `Abort` inside can abort although its `needs` doesn't say so.
   That is possible today too, but only for the one holder of `Abort`.
2. **As today, lent by `&`.** A thread that outlives the function that starts it
   can't borrow them, so starting a thread needs a special rule, or the
   thread's handle names each loan in its type.
3. **`Clone`, lent by `&`.** Works like 1 for threads, with one more line at
   each start of a thread, and signatures keep the `&`.

## Log

### 2026-12-25, raised

Raised in the design of threads. The owner asked why these permissions should be
cloned and not copied, and why they are not passed by value everywhere, and
later: "sounds like we could make Abort etc just Copy and have everyone take
Abort, not &Abort?"

### 2026-12-25, adversarial review of RFC 0137

A separate session tried about 80 programs on a trial compiler. It found no way to break
memory safety. It showed that a call that writes `# (&a)` has to change together with the
function it calls, that an entry by value kept the same `Abort` from a later entry by
`&`, that a loan of a root no longer ends, that several rules were missing from the list
of revisions, and that `std::perm::start` lets any program make the roots. The text, the
rules and the examples were changed accordingly, and the last point has its own issue,
[start-makes-root-permissions](start-makes-root-permissions.md).

### 2026-12-25, accepted

The owner chose "Accept it" for "Accept RFC 0137: Abort, Heap and Globals are Copy,
passed by value?", after being told that lending `&Abort` for one call no longer bounds it
to that call, and of the gap in `std::perm::start`.
