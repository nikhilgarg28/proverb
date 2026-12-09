# Reuse stack slots across disjoint lifetimes

- **Kind:** task
- **Status:** later
- **Blocks:** nothing
- **Labels:** lowering, perf

## Goal

A shared body of a generic function (see
[witness-table-dictionaries](witness-table-dictionaries.md)) gives every
local whose type mentions a type parameter its own stack slot, sized from
witnesses on entry. Two locals whose lifetimes never overlap could share
one slot, sized to the larger of the two, which lowers stack use in long
generic functions.

## Required behavior

- Erasure assigns slots from the lifetimes it already knows (a local's
  declaration to its end), so two locals share a slot only if no point of
  the body has both live.
- A shared slot's size and alignment are the largest of its locals'.
- The run of every program is unchanged: `diff-run --core` agrees, and the
  Lean erasure model assigns slots by the same rule, so
  `lean-compare erase` compares them.

## Out of scope

Slots of concrete types, which the backends already lay out; and reuse
across calls.

## How it is verified

The two comparisons above, plus a test that counts the slots of a generic
function with disjoint locals.

## Log

### 2026-12-09, PR #132
Recorded at the owner's request when they took W3 of the witness-table
plan (one slot per local for now).
