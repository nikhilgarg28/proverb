# Projecting a shared reference to a named subplace

- **Kind:** decision
- **Status:** open
- **Rules:** `life.rules`, `life.lend.several`, `life.one-lifetime`, `life.alive-explicit`, `fn.accessor`

The accepted Project rule preserves the lifetime of a first-class shared
reference when projecting to part of its referent. The tuple example in
`life.lend.several` spells this operation `split`. The specification leaves
the general operation for named fields open. A read-only
place such as `r.deref().field` can be read while the accessor is held.
Calling `.lend()` on that place introduces a fresh key.

For example, a function accepting a `Ref<k, Packet<T>>` may want to return
a `Ref<k, T>` to `payload`. A caller could store it alongside another
reference sharing `k` and use both with the original capability.

Possible first interfaces are a general selector, such as
`r.project(|p| &p.payload)`, or named accessors on the type that return
the appropriate `Ref<k, U>`. A selector is reusable and would need a
checked origin and extent for the returned place. Named accessors keep
private layout behind the type's API and require an explicit declaration
for each place it exposes. Either interface must keep the exact source key
and require `&Alive(k)` when opening the referent.

The explicit selector would let library code share one operation for
ordinary fields and slice elements. The general source operation needs
this interface decision. The already specified tuple split has its own
implementation dependencies in the lifetime build task.

## Log

### 2026-12-04, opened during shared reference implementation

Generic source now uses checked read-only projections under a hold.
First-class projections that retain the original key need an interface.

### 2026-12-21, slice iteration

`std::lifetime::project_index` covers one checked slice element. It keeps
the input key and takes both fields from the same scoped loan. The
exclusive counterpart consumes the remaining slice in a single split.
These named operations leave the choice of a general field selector open.
