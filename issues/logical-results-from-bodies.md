# Logical results from function bodies

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0077; std `Scope`/`Lending` (`enter` gives a fresh lifetime from a body)
- **Rules:** `fn.result.logical`, `fn.contract.return`, `core.check.call`, `core.check.return`

## Scope

[RFC 0077](../design/rfcs/0077-logical-results-from-bodies.md) lets a
function with a body give logical results (keys such as `Lifetime`), which
only trusted bodyless functions could give before.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| L1 | May any function have logical results, or only trusted bodyless ones? | (a) any function; (b) trusted bodyless only, as today | (a), decided |
| L2 | May a body return the result alone, leaving its keys to the value's type? | (a) yes, when the result's type names every key; the tuple form also stays; (b) no, always return every result as a tuple | (a) |
| L3 | Which named results are keys? | (a) those of an opaque logical type declared `Copy` (`Lifetime`); other logical results stay parts of the result, as in RFC 0005; (b) every named result of a logical type | (a) |

## Log

- 2026-12-13 02:25Z: owner chose L1 (a), "Yes, any fn (widen it)", in the thread "Bring resolution and type checking up to subset", after the Scope thread's `enter` met the trusted-only rule.
- 2026-12-13: decision card on L2 posted, recommending (a). RFC 0077 drafted; build on `claude/logical-results-types`.
