# Arguments choosing among the implementations of one trait

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0073, 2026-12-13
- **Blocks:** acceptance of RFC 0073; `T::truncate(x)` in the standard library (litmus `type-numeric/truncate`)
- **Rules:** `mod.method.clash`, `gen.member.qualified`

## Scope

[RFC 0073](../design/rfcs/0073-argument-directed-trait-members.md) lets
`u16::truncate(3u8)` call the member of `Truncate<S>` with `S` found from
the argument, when every candidate named `truncate` is a member of that one
trait at different arguments.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| A1 | Should argument types pick the implementation in `u16::truncate(3u8)`? | (a) yes, within one generic trait; (b) no, keep the clash: write `<u16 as Truncate<u8>>::truncate(x)`; (c) yes, also across different traits | (a), decided |
| A2 | Does an unsuffixed literal argument take its type from the one implementation it would fit? | (a) no: it is checked as at any generic call, so nothing else fixing it makes it an `i32`, as in Rust; (b) yes, when exactly one implementation's argument type can hold it | (a), decided |

## Log

- 2026-12-13: owner chose A1 (a) in the thread "Bring resolution and type checking up to subset", after the standard library's `Truncate<S>` (his choice for `T::truncate(x)`) met P0219 at `u16::truncate(3u8)`. RFC 0073 drafted.
- 2026-12-13: owner accepted RFC 0073 (PR #222), which settles A2 as (a): an unsuffixed literal argument stays `i32`.
