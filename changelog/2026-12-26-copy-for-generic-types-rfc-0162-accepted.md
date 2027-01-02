# `Copy` for generic types (RFC 0162, accepted)

2026-12-26

- A generic type that derives `Copy` is `Copy` where its fields are (`types.class.copy.param`), so an `Option<u32>`
  can be used twice ([chapter 162](../spec/162-proposed-copy-for-generic-types.md)).
