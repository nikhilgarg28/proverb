# Slice operations are methods with Rust's names

2026-12-23

- `std::slice` had 103 free functions. The ones Rust has are now methods on
  `[T]`, with Rust's argument order: `s.last()` takes no index,
  `s.binary_search(&k)` returns a `Result`, and callbacks go by value. Where
  Rust returns an `Option`, they take a proof and return the value itself.
  The other functions are gone. Indexing, `std::mem::replace` and a comparison
  with `s.len()` say the same.
- Element, split and bulk-write contracts promise snapshots, so a type whose
  model leaves out a field keeps that field too.
- A proof inside an accessor's entry that is known at once no longer rests on
  an entry known only when the access ends (`fn.accessor.yield`). The
  compiler rejected its own output for such a call.
