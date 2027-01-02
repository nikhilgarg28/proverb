# One boundary for every other language (RFC 0115, accepted, being built)

2026-12-29

- Foreign declarations are written `import c "header.h" { .. }`, and `use` is for Proverb modules only (`mod.import`).
- Borrows, slices, `Box`, foreign objects (`Foreign<T>`), `&CStr`, `Option`, `Result` and callbacks cross in both
  directions, besides plain values. Exported functions may borrow or take the roots they need
  ([chapter 115](../spec/115-proposed-foreign-boundary.md)).
- What a foreign caller and a foreign function promise is written out (`foreign.caller`, `foreign.frame`), and the trust
  report lists it. A foreign object stays on its thread unless its declaration claims otherwise.
- Ordinary code may call an `extern fn` pointer (`trust.abi.call`).
