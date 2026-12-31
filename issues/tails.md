# How does a type describe a block whose length is known at run time?

- **Kind:** decision
- **Status:** open
- **Blocks:** LevelDB's skip list
- **Rules:** `std.tail.trait`, `std.tail.ref`, `std.tail.new`

## Question

Is [RFC 0221](../design/rfcs/0221-tails.md) accepted? It adds `TailRef<k, H, R, n>` to std, a one-word reference to a value with `n`
elements behind it, where only proofs know `n`.

Two choices inside it:

1. Where does the memory come from? std's `Arena` counts each loan and takes each back. A skip list never gives back a single
   node, so it needs an arena that lends for as long as it lives. **Recommendation:** a function that turns a block of any allocator
   into a loan until `k` ends, and an arena that lends this way as a type of its own.
2. A std type, or a tail as the last field of a struct as in C? **Recommendation:** the std type. It needs no change to the language
   and was as fast in a trial.

## Log

- 2026-12-31: first draft, after a skip list had run with it. Not reviewed.
- 2026-12-31: an independent review found the design sound. Making a block now also proves how many elements it has, the
  conditions for lending it are written down, and a head or element that owns memory is refused.
