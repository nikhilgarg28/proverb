# The kernel reads an element of a known list directly

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0214, accepted 2026-12-30
- **Blocks:** merging the build of RFC 0214
- **Rules:** `logic.index.list.known`

## Question

Should the kernel find the element of a list at a known index by itself, as
[RFC 0214](../design/rfcs/0214-elements-of-known-lists.md) says?

## Options

1. Yes, with about 300 trusted lines (recommended). The owner asked for such a
   rule on 2026-12-30; what is open is the text of the RFC.
2. Keep unfolding the definitions. Nothing new is trusted, and a proof for each
   element of an array of 1,024 takes about half a minute.

## Log

### 2026-12-30, project thread on `Partible` and partial values

Raised after measuring how the time to check proofs about arrays grows with
their length. The owner prefers fast proofs about arrays, "even if we have to add
another rule/trusted fn etc in core".

### 2026-12-30, project thread on `Partible` and partial values

The owner accepted the RFC ("Yes I do though I wonder if we can make it any
faster?"), and later said that more code in the core is fine if proofs about
arrays then don't grow with their length. The kernel now also keeps the last
write at each index, which is about 90 of the 300 lines.
