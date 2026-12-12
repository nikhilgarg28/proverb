# Which logic bodies proof search sees

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0063; std coverage with sealed search (546 declarations on `claude/search-sealing-wip`); `std::logical`'s `open` marks
- **Rules:** `logic.search.bodies`, `logic.unfold.open`, `logic.fn.open`, `logic.fn.open.privacy`, `logic.fn.recursive`, `logic.prop.opaque`, `logic.fn.opaque`

## Scope

On 2026-12-11 the owner decided logic fn bodies are opaque only in proof
search; the kernel stays transparent. Sealing every body in search broke
546 std declarations. On 2026-12-12 he chose a narrower rule (D1-D4
below). [RFC 0063](../design/rfcs/0063-search-visible-bodies.md) states
it. Two details are left.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | Are recursive logic fns seen by search? | never; with fuel | never: decided 2026-12-12 |
| D2 | Where is a non-recursive body seen by default? | everywhere; crate; module; impl; nowhere | module: decided 2026-12-12 |
| D3 | How is a body opened wider, and how far? | binary `open logic fn`, reach = name visibility; levels; attribute; `logic abbrev`; `transparent` | `open logic fn`, binary: decided 2026-12-12 |
| D4 | What is `prop P(..);`? | opaque proposition; require arms; empty proposition | opaque proposition: decided 2026-12-12 |
| S1 | Is "its module" exactly `unfold!`'s access (descendants included; an impl member seen only from an impl member with the same receiver)? | (a) yes; (b) the declaring module only, members included | (a): one boundary for both; a descendant can already write `unfold!` there |
| S3 | May an `open` fn's body name a declaration less visible than the fn? | (a) no, as a signature; (b) yes, the call stays closed to the user | (a): the body is interface, and a user should be able to read what it states |
| S4 | Do seen bodies count where a proof is passed to an expected type (`h: @(small(i))` where `@(i < 10)` is wanted), not only in a hole? | (a) yes; (b) holes only | (a): `_` and passing `h` should agree |

## Log

### 2026-12-12, thread on sealing logic fns

The owner rejected sealing only recursive fns (it hides nothing), asked
how other verifiers do it, and chose module scope with a binary knob
(06:01Z), spelled `open logic fn` as a qualifier (06:06Z), and opaque
propositions for body-less `prop`s (06:09Z). RFC 0063 drafted with S1
and S3 open. A fresh review (same day) raised S4.
