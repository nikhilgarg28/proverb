# Trait values amended (RFC 0053)

2026-12-10

- `gen.any.compile`: a trait value carries the addresses of its witnesses'
  member tables and each destructure is compiled once. Before: one copy of
  each destructure per witness list, which needed the whole program.
- `gen.any.layout`: the body holds no bound type name inline, by the
  finite-types relation. `gen.any.layout.marker` and the derive
  `LayoutIndependent` are removed. Before: a holder declared the marker.
- The class `Prebuilt` is renamed `Closed` and `gen.any.prebuilt` becomes
  `gen.any.closed`. Open names are defined by exclusion: every type, const
  and logical variable except a `Closed` parameter and a logical result
  declared `Closed`. `Closed` may bound const and logical parameters and
  logical results, and not a trait method's own parameters.
- `gen.any.keys`: a trait value type mentions every open logical name its
  witnesses mention. Before: only `using` keys counted, so a generic
  function's lifetime parameter, a closure's parameter or a trait's `Self`
  could hide a key.
- `gen.any.construct`: a destructured type is hidden again only under
  traits of the bound it was destructured with and their supertraits.
- `gen.any.held`: a logical trait value hides what a trait value may hide.
- The owner accepted the RFC on PR #166.
