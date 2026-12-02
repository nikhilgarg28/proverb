# A scope whose exit produces a value

- **Kind:** design
- **Status:** later

## Scope

`using name = e { body }` already has the value of `body` (`ops.using.block`). What a scope cannot do is produce a value of its own when it exits: `Scope::exit` takes `&self` and returns nothing. A scope that measures its body, or one that commits a transaction and reports the outcome, wants to.

## Questions it must answer

- Whether `exit` may return a value, and how the block form combines it with the value of `body`.
- What the statement form, which has no block to be the value of, does with it.
- What an early exit by `return`, `break` or `?` does with it, since control does not continue after the scope.

## Related

[benchmarking](benchmarking.md), whose measuring scope is the first use.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.

### 2026-12-02, Scope Needs companion

The owner chose stored reports for the timer/allocation-counter cases: Scope gains call-scoped mutable Needs while exit continues to return unit. The companion RFC 0005 patch records that choice. General value-producing/fallible exits remain outside this work; this issue is not closed.
