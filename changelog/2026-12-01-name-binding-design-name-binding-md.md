# Name binding ([design/name-binding.md](../design/name-binding.md))

2026-12-01

- Resolve type and value names separately with nearest-binding lookup
  and no retry after a type error. Modules share the type namespace;
  named-field struct construction uses it without reserving a value name.
- Make module/import collisions visibility-aware, while rejecting
  redundant imports even when they name identical declarations.
- Check every dependency of exposed signatures and contracts, including
  logical functions and visible fields. Ordinary methods are private by
  default; interface members inherit visibility without member modifiers.
- Restrict ordinary user-type implementations to the defining package
  without granting private-field access.
- Reject static patterns and missing constructor payloads. State scope
  for block declarations, locals, generic/value parameters and contracts,
  and require unique names within binding groups.
- Add direct declaration imports and per-entry aliases. Selective imports
  introduce only selected names and bind all visible target namespaces.
- Require declared package source names independent of checkout directory
  names. Manifest encoding and broader packaging work remain separate.
