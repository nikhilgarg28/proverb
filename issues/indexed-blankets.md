# Which implementations may have a type parameter as receiver?

- **Kind:** decision
- **Status:** open
- **Blocks:** checking one identity implementation for all modeled keys
- **Rules:** `gen.impl.no-blanket`, `gen.impl.indexed`, `core.check.impl.indexed`, `core.check.impl.founded`

## Question

Should the trait owner be able to write `impl<T: Model> Borrow<T> for T`
alongside implementations for specific borrowed views?

[RFC 0185](../design/rfcs/0185-indexed-blankets.md) recommends allowing
one general pattern per trait and further disjoint patterns indexed by
the first type argument. It also permits a single same-receiver dependency
between different traits under a restriction on chains. This covers
`Display` to `ToString`. A reversal of receiver and argument stays out.

Keeping the ban requires individual identity implementations. Restricting
the exception to `Trait<T> for T` addresses borrowing with fewer changes
but excludes output formats and marker adapters. Scanning every blanket
loses the existing bound on additional candidate work. The proposal
specifies how to measure complete checking before shipping the extension.

## Log

### 2026-12-29, proposal

Requested alongside the standard library comparison. This is independent
of any particular version of the Borrow interface. No authority to change
implementation selection follows from adding this issue.
