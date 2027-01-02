# Arguments choose among the implementations of one trait (RFC 0073)

2026-12-13

- When every same-named candidate of a call is a member of one trait at
  different trait arguments, the call is that trait's member, with the
  trait's arguments found from the call's: `u16::truncate(3u8)` is
  `<u16 as Truncate<u8>>::truncate(3u8)`. Before, the call was ambiguous
  (P0219). Members of different traits still clash; an unsuffixed literal
  argument stays `i32` (`mod.method.clash`, `gen.member.qualified`).
