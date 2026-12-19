# Carry field visibility through Core destructuring

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #295
- **Blocks:** checking the permission premise of Core destructuring independently of elaboration
- **Rules:** `core.check.destruct`, `values.open.owned`, `mod.vis.fields`

## Goal

Enforce the [C8 decision](core-open-struct-with-plain-fields.md) at the
Core boundary. A caller that owns a struct may consume its enclosing
obligation by destructuring only where its fields are visible. Ownership
alone cannot establish visibility.

## Required behavior

Carry the defining and calling modules and the visibility of the type
and fields through the shared format. Derive access from those declarations
in Lean and Rust. A flag on the statement supplied by elaboration would
let the producer authorize its own action. Account for the caller of a
generic function separately from the module that defined its body.

## Verification

Use a linear struct with one private plain field. Hold the statement,
type and ownership fixed. Accept inside the defining module and reject
in an unrelated module with `perm.struct`. Repeat with an accessible
field in a visible type and with a private empty linear type. The latter
isolates type visibility because no fields impose a seal. Source rule
P0106 already rejects a field more visible than its type.
Check that leaving a value open still preserves the enclosing obligation.
Compare both checkers on serialized inputs, including a missing module
and a reference to an unknown module.

## Log

### PR #295

Core carries the intersection of the type and field scopes in the
struct declaration's `sealed` path. The defining module on the body
signature determines access even for generic calls. Both kernels
accept the module itself and its descendants. A missing caller or
an unrelated path cannot open a sealed declaration. This is a lexical
check. Core has no module registry and does not authenticate module
paths. Source checking still enforces file privacy.

### 2026-12-19, V0 follow-up

[CORE-14](consistency-audit.md) identifies the constant answers in the
Lean instance. Rust also returns true. The shared struct declaration
currently omits field visibility and the query receives only a type.
