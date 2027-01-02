# Slice chapter for methods

2026-12-23

- `spec/slice.md` states what holds for every slice method and where they
  differ from Rust. It no longer repeats about 100 signatures, which std's own
  source states and the compiler checks. `spec/array.md` drops the cursor
  functions that are gone.
- `spec/index.md` lists `splice_list`, the snapshots a released range leaves.
