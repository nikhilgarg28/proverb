# Ownership, constants and zero-sized storage

- **Status:** accepted

## Problem

A linear ticket with no permission fields still represents an obligation.
Opening it to change a plain field cannot discharge that obligation. A
runtime move may leave its old bytes intact, so absence of an interpreter
error is not evidence that ownership was respected.

Likewise, `256` is not a `u8` constant, even though a host integer can hold
it. Two empty tickets in adjacent slots occupy zero bytes but remain two
owned values. Physical storage alone is not enough to describe either
constant typing or logical cell ownership.

## Decisions

The accepted decisions are C1-C16 and C16a in
[the reconciliation task](../issues/core-semantics-reconciliation.md).
The issue records retain the examples and alternatives considered.

- The independent Rust kernel is checked against Lean. Full proof-term
  support remains M5 work; choosing it does not implement it.
- Resources prove that their empty contribution is valid. The ledger
  invariant holds even at locations with no tokens.
- Ownership is accounted for in checking and the extended semantics.
  Normal returns consume or transfer every linear obligation, including
  obligations without permissions. Runtime moves remain ordinary reads.
- Struct construction installs fields in an open destination, then packs.
  Open permission fields retain their actual types; sibling-dependent
  compatibility is checked at pack. Whole values have all required active
  components initialized.
- Opening preserves an explicit enclosing `!Discard` obligation.
  Explicit by-value destructuring consumes it while retaining field
  obligations. Independent mutable field borrows update the enclosing
  whole; dependent paths open as [core-contents](core-contents.md) requires.
- Unborrowed plain locals may merge whole and moved-out states as
  unavailable. Nonplain and borrowed states still agree.
- Permission contents remain state with stable type indices. A mutation
  does not turn an old proof into a proof about the new state.
- Holds, scopes, explicit keys and dynamic lifetime freshness follow
  [core-contents](core-contents.md), including nested release ordering and
  conservative token pinning.
- Runtime integer constants carry their resolved width and signedness.
  Source checking diagnoses range errors; core checking independently
  validates the serialized constant.
- Empty runtime values have size zero and alignment one. Required effects
  and ownership remain. Logical cells use an erased origin and slot/path,
  separate from byte addresses, with origin creation derived from Create.

## Alternatives and costs

Runtime move flags could detect some checker defects but would add code
and storage. Static accounting keeps lowered programs free of those
costs. A blanket requirement to open every mutated struct is simpler but
unnecessarily invalidates independent whole values. Tracking affected
dependencies preserves unrelated facts while rejecting stale ones.

One-byte empty values simplify C emission but impose payload storage on
zero-cost abstractions. Genuine zero size instead requires explicit
logical provenance and omission of empty fields, parameters and results
where the backend representation needs it. It does not broaden which
types may cross a foreign interface.

## Rules

| Rule | Meaning |
|---|---|
| `perm.resource.empty` | Empty ownership is valid |
| `perm.invariant` | Every location satisfies the ledger invariant |
| `core.sound.statement` | Linear obligations are consumed or transferred on normal exit |
| `core.ghost.linear` | Ownership accounting is ghost state |
| `core.ctx.initialized` | Whole values have every required initialized component |
| `core.check.construct` | Permission-bearing construction installs fields then packs |
| `core.check.put` | An open permission field retains its actual type |
| `core.check.pack` | Packing validates dependent field types |
| `core.check.destruct` | Explicit destruction consumes the enclosing obligation |
| `core.check.end` | Plain fields cannot hide an unconsumed enclosing obligation |
| `values.open.owned` | Open owned values retain enclosing obligations |
| `values.open.join` | Plain locals may merge as unavailable |
| `types.literal.range` | Source literals fit their resolved types |
| `core.check.literal` | Core independently validates typed literals |
| `types.zero-size` | Empty runtime payload has zero size and alignment one |
| `mem.cell.identity` | Logical cells differ even at equal byte addresses |
| `mem.cell.origin` | Create supplies an origin together with ownership |
| `mem.cell.operations` | Pointer and range operations preserve cell provenance |
| `mem.retype` | Retyping transfers authority between logical views |

## Implementation status

This record specifies accepted behavior, not a completed soundness proof.
The reconciliation task tracks the model, compiler, standard library,
litmus and lowering work and must report unsupported fragments explicitly.
