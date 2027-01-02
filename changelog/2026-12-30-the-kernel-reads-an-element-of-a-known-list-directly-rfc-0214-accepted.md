# The kernel reads an element of a known list directly (RFC 0214, accepted)

2026-12-30

- For an array or a slice that is written out, the kernel finds the element at a known index without walking the list
  (`logic.index.list.known`). It accepted the same proofs before, but took half a minute for one on each element of 1,024.
- The trust model has a row for it, `trusted.kernel.list`.
