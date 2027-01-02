# Constants of logical types

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0094; `Grant<T, a, FULL>` in std::heap, Box and Vec
- **Rules:** `const.item`, `const.use`, `const.logical`, `const.logical.expr`, `const.logical.index`

## Scope

A logical type argument may name a constant (`types.param.index`), but
`const.item` allows only plain data, so the whole fraction of a cell,
`full()`, cannot be named in `Grant<T, a, ..>`.
[RFC 0094](../design/rfcs/0094-logical-constants.md) lets a constant have
a logical type.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| L1 | How is a logical constant spelled? | (a) plain `const`, the type decides; (b) `logic const` | (a) |
| L2 | What may its initializer be? | (a) any logical expression, logic fn calls included; (b) literals only | (a) |
| L3 | Accept RFC 0094? | accept; reject | accept |

## Log

### 2026-12-20, project thread "Build Box and Vec in std"

The owner leaned towards a logical constant `FULL` over allowing calls in
type arguments or a parameter plus a proof (08:05 UTC). He proposed plain
`const`, since the type makes the kind clear (10:28 UTC), which decides
L1 (a). He agreed to the recommendation, including L2 (a), and asked for
it to be built so that it works wherever constants work today (10:29
UTC). L3 is open.
