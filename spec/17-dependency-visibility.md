# 17. Dependency visibility (proposed)

These rules are proposed by [RFC 0001](../design/rfcs/0001-dependency-visibility.md).
They are not accepted or implemented. The package checker takes a resolved
dependency graph; concrete manifest serialization and version resolution
remain separate decisions. The fixture notation does not settle them.

## Dependency edges

r[mod.dependency.visibility]
A declared package dependency has a Boolean `public` attribute, false
when omitted. Any other value is rejected. `std` is an implicit public
dependency. A private edge permits using the dependency's visible items
inside the depending package but does not authorize exposing that package.

## Public exposure

r[mod.dependency.exposure]
Every external declaration identity in a package's semantic public
surface must belong to that package, `std`, or a package reachable through
public dependency edges only. The check covers all unrestricted `pub`
declarations, including unused ones: parameter and result types, public
fields, aliases, bounds, associated types and client-visible interface
implementations. Aliases retain the identity they denote. Private edges
do not contribute to this closure; another all-public path may authorize
the same resolved identity.

r[mod.dependency.logical]
A package's semantic public surface includes exported model types,
logical signatures, public contracts, permission types and published laws.
External identities in those declarations require a public dependency
path. Ordinary runtime bodies and proof helpers do not expose dependencies
merely by using them. Logical function bodies remain opaque outside their
file under `logic.fn.opaque`; their checked bodies remain implementation
and proof-replay metadata.

## Representation

r[mod.dependency.representation]
A private field's type and its equally private structural-model field do
not alone make their declaring package a public dependency. Layout,
proof-replay and implementation metadata may retain private dependencies.
Public class properties and model types still belong to the semantic
surface. External identities required in a published C signature or its
complete exposed C layouts require public dependency paths even when the
corresponding Proverb fields are private.

## Names and identity

r[mod.dependency.import]
A source path naming another package requires a direct declared dependency
on that package, apart from implicit `std`. Either visibility of a direct
edge permits importing its public items. Transitive public dependencies
make their identities available to interpret signatures, not their names
available for source imports. Receiving an inferred type from such a
signature needs no additional source import. Private items of dependencies
remain inaccessible.

r[mod.dependency.identity]
Dependency visibility preserves resolved package identity. Types and
logical declarations from different resolved package instances remain
distinct even when their package names and declaration paths are spelled
the same. A public dependency edge neither unifies versions nor converts
between their types. Every identity in an exported signature retains its
defining instance across transitive public edges.
