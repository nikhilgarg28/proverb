# Implementations' heads are compared as types are

2026-12-31

- `impl Named for Tag<Snap<usize>>` and `impl Named for Tag<Snap<u64>>` are for one type where an address has 64 bits, since both snapshots are 64-bit
  numbers. The compiler compared the heads as they are written and accepted both, and with them a program that proved `1 === 2`. They overlap now (P0235),
  and so do `Snap<T>` and `Nat` (`gen.impl.coherence`).
