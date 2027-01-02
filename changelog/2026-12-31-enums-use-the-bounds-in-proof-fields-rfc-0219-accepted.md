# Enums use the bounds in proof fields (RFC 0219, accepted)

2026-12-31

- `Option<Nanos>` takes 4 bytes for `struct Nanos { nanos: u32, ok: @(nanos < 1_000_000_000) }`. The compiler reads which values the proof field
  rules out, from comparisons of an integer field with a constant (`layout.spare.read`). It doesn't search for proofs.
- The attribute `#[spare(..)]` of RFC 0212 goes, with `layout.spare.declare` and `layout.spare.param`.
- The kernel checks a proof for each comparison and works out the spare values itself (`core.check.spare`).
- A constant in such a bound may not depend on the size of an enum around the struct (`const.eval.order`, `core.check.const.order`).
- The layout of an enum such as `Option<NonZero<T>>` is not known while `T` isn't (`mach.value`).
