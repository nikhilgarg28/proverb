# Inline module interfaces and checked implementations

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance and implementation of RFC 0007 module interfaces
- **Rules:** `iface.declaration`, `iface.signature`, `iface.type.abstract`, `iface.constant.abstract`, `iface.instance`, `iface.complete`, `iface.layout`

## Question

Adopt [RFC 0007](../design/rfcs/0007-module-interfaces.md) on top of RFC 0006?
The owner requested a separate RFC/PR after agreeing to inline interfaces,
full repeated contracts, deferred associated items and one implementation block.
These choices are now precise and reviewable; the RFC is not accepted merely
because its preparation was authorized.

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| I1: identity and syntax | interface mod + impl mod, one ordinary module, inline only | Separate header files/providers require loading and discovery rules |
| I2: multiplicity | One active interface, at most one selected impl; no reopening | Fragments spread the completion/review surface |
| I3: matching | Full fn signature including needs/gives; alpha-renaming and transparent normalization only | Contract inference or logical-equivalence matching complicates the boundary |
| I4: visibility | Interface-only modifiers; completions reject modifiers; extras private | Repeated checked modifiers add redundancy; ignored modifiers mislead |
| I5: definitions/defaults | Interface concrete definitions final; trait method defaults retain normal semantics, concrete override choice declared | Placement-dependent final trait methods would be a separate trait feature |
| I6: associated choices | Deferred module/instance types and constants remain abstract outside; publish equations in interface | Publishing hidden choices makes implementation edits change client assumptions |
| I7: nominal opacity | Sized runtime struct/enum/union completions, explicit classes/models; abstract slots add no ownership and cannot hide pure/resource classification | Opaque nominal logical/permission kinds need an explicit public classification protocol |
| I8: instances | All interface-type instances/members in owning crate declared; private helper instances globally coherent | Scoped/private instances need new evidence and selection rules |
| I9: downstream traits | Preserve lawful downstream-owned trait instances | Globally sealing a type against new traits is a separate restriction |
| I10: associated constants | Plain-data, no parameters/default initializers initially; concrete interface may fix/defer values | General compile-time execution or associated defaults broaden this proposal |
| I11: verification | All active obligations checked before complete artifact, no new trust; selected cfg only | Unused missing bodies or unproved laws would permit unchecked contracts |
| I12: compilation | Separate semantic interface from layout/witness/codegen metadata | Interface-text-only artifact caching is unsound after hidden layout/value edits |

## Explicit follow-ups

These are not settled by accepting this RFC and do not block its bounded first
version: opaque nominal logical/permission kind syntax and proof model; associated
constant/type defaults; parameterized or first-class modules; cross-package
provider selection and module identity; implementation/interface fragments;
stable C ABI for opaque by-value types. Each needs a later design decision before
implementation. Existing deferred general const-evaluation work stays separate.

## Log

### 2026-12-02, owner request

Requested a separate RFC and PR for the agreed module-interface direction.
Refinements require full repeated fn contracts, allow deferred associated
types/constants, keep inline modules only, prevent implementation-only instance
leakage, keep fixed interface bodies and favor a single implementation block.
The proposal explicitly preserves ordinary trait-default behavior and records
the narrower initial opaque/associated-constant scope for review.

### 2026-12-02, independent RFC review

The fresh review corrected the private inherent-helper boundary, preserved
Drop discharge of linear fields, made hidden constant/layout opacity transitive,
required public pure/resource classification, specified associated-constant
lookup and strengthened the paper boundary cases. No remaining blocker was
reported on re-review. RFC 0007 is proposed; this issue remains open for the
owner's decision. No new compiler behavior or semantic test execution is claimed.
