# Which cleanup obligations may remain at a Core destructor return?

- **Kind:** decision
- **Status:** open
- **Blocks:** consistent acceptance and erasure of destructors with nonplain fields
- **Rules:** `values.drop.fields-out`, `values.drop.discharges`, `core.check.drop-def`

## Question

Should final Core require explicit cleanup of every nonplain field, or
should it describe a cleanup operation that the eraser must execute?

An empty destructor of `Auto { t: Ticket }`, where `Ticket` is linear,
can return with a whole receiver. Both checkers accept a whole receiver
unconditionally. An opened receiver instead has each field checked. The
positive Core example `drops-a-type-with-a-drop-implementation-holding-a-discard-field-dropped`
contains this distinction. The equivalent source may already open the
receiver, which is why a source test alone misses the problem.

I recommend requiring the final Core body to contain its cleanup. Elaboration
already knows the field order and control flow. Accept a whole receiver
only if all its remaining fields are plain, including the payloads of every
possible variant. Require an explicit move or consumption of each linear
field and an explicit drop of any remaining nonplain Discard field.
An alternative implicit cleanup rule needs a precise runtime operation for
each residual state and a corresponding model of its effects.

Keep the existing example until its intended outcome is decided. Add
separate examples for a truly plain field, a moved linear field, a live
linear field and two nested drops with observable order on early return.

## Log

### 2026-12-13, PR #225

Raised while aligning destructor binder checks. Rejecting changed Copy
and Discard bounds is independent of this decision.
