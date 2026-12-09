# Patterns and matching for the end-to-end subset

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0029 on 2026-12-09, recorded on PR #136
- **Blocks:** RFC 0029; or-patterns, ranges, slice patterns, `if let`, `let .. else` and `while let` in the subset; the match compiler in elaboration
- **Rules:** `values.match.modes`, `values.match.move`, `logic.match.refine`, `logic.prop.match`

## Scope

The owner put every match form in the end-to-end subset except binding a
value while testing it ([match-binding-spelling](match-binding-spelling.md)).
The specification has no rule for which patterns exist, for the order in
which arms are tried, for exhaustiveness, or for what an arm knows about
the arms before it. [RFC 0029](../design/rfcs/0029-patterns-and-matching.md)
states all of them and adds the new forms.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | Can a slice pattern bind its middle, as Rust's `[first, rest @ .., last]`? | (a) not yet: `..` binds nothing until match-binding-spelling is decided; (b) a spelling of its own now, such as `..rest` | (a) |
| M2 | Which range patterns? | (a) `a..=b`, `a..b`, `a..`, `..=b` and `..b`; (b) only `a..=b` | (a) |
| M3 | An arm no value reaches | (a) an error; (b) allowed | (a) |
| M4 | `if let P = e && c` (let chains) | (a) not now; (b) in the subset | (a) |
| M5 | Does an arm know that the arms before it did not match? | (a) yes, each earlier arm's test, with its guard, is known false; (b) only its own pattern | (a) |
| M6 | A scrutinee whose type is `&T` or `&mut T` | (a) matched in that mode, binding borrows (`match v` on `&[u32]` binds `&u32`); (b) only through an explicit `&p` pattern or `&*v` | (a) |
| M7 | Covering `usize` and `isize` | (a) only by an open end or a catch-all, since their size depends on the target; (b) by ranges up to the target's maximum | (a) |
| M8 | Which names are constant patterns | (a) `const` items, associated constants and unit variants of integer, `char`, `bool` or `&str` type; never a const generic parameter; (b) also const generic parameters | (a) |
| M9 | Do exhaustiveness and reachability use facts? | (a) no, patterns alone, and an arm with a guard covers nothing; (b) yes, the prover may show guards total | (a) |
| M10 | An irrefutable pattern in `if let`, `while let` or `let .. else` | (a) an error; (b) allowed | (a) |
| M11 | Named branches: `if h: c` and `h: pat =>` | (a) now, Lean style: `h` proves the branch's test in it and the negation in later branches of an if chain; (b) now, with `~h` for the negation; (c) later | (a) |

## Log

### 2026-12-09

Raised with RFC 0029. M1 to M5 are recommendations for the owner. M6 to M10 were added after the RFC's review.

### 2026-12-09, the owner's decisions

The owner took (a) for M1 to M10 except M4, where let chains go into the
subset now (b). M1 (a) becomes `[first, rest @ .., last]` with the
`n @ pattern` spelling decided in match-binding-spelling. RFC 0029 records
both as `ops.pat.bind` and the let-chain paragraph of `ops.match.if-let`.

### 2026-12-09, named branches

The grammar chapter (RFC 0028, G1) found named match arms in use with no
rule. The owner asked to decide them together with named `if` branches,
now, and took (a) for M11 with these rules: a name proves only its own
branch's test (the negation in later branches of an if chain); names may
be reused and shadowed; a later branch's name is never in scope earlier;
unnamed branches are allowed. RFC 0029 records it as `ops.match.named`.

### 2026-12-09, accepted

The owner accepted RFC 0029 (2026-12-09, 08:09 UTC) with every decision recorded above.
