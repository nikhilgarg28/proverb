# Are the permissions a program starts with `Copy`?

- **Kind:** decision
- **Status:** open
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
