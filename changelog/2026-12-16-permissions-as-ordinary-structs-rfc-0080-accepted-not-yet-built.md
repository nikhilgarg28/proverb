# Permissions as ordinary structs (RFC 0080, accepted, not yet built)

2026-12-16

- Permissions stop being a language category: a permission is a `Phantom`
  struct with logical generic parameters for identity and logical fields
  for state, sealed by private fields, linear by `!Discard`. Core loses its
  permission context, steps, `take`/`put`, held entries, root types and the
  `abort` operand. The rules change as the build lands; until then the
  current chapters stay in force.
- `needs`/`gives` take any `Fungible` type, whose coexisting values are
  equal, whether or not it erases; entries become ordinary parameters and
  results and are erased by type.
