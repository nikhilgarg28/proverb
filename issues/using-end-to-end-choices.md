# Choices for `using` from source to a running program

- **Kind:** decision
- **Status:** open
- **Blocks:** [using-end-to-end](using-end-to-end.md), every step of it
- **Rules:** `ops.using`, `elab.hold`, `life.lend`, `life.rules`, `core.check.enter`, `mod.std.trusted`

## Question

[design/using-end-to-end.md](../design/using-end-to-end.md) proposes how a
program with `using` gets through the compiler. It leaves these to the
owner. Each is argued, with its options and costs, in the record's section
of the same name; the record's recommendation is given here.

| # | Question | Options | Recommended |
|---|---|---|---|
| E1 | How does the generic `std::lifetime` reach an implemented core with no type parameters? | A: elaboration writes instances per type lent, the trusted ones checked for admission and the two `exit`s with checked bodies. B: type parameters and interfaces in the implemented core first. C: lifetime forms built into the core | A |
| E2 | What says how a trusted lifetime declaration runs and is laid out? | A: its name. B: a tag in the format | B |
| E3 | How is `using` typed while the type checker has no associated types? | A: from the implementation's own `enter`, for a scope of a concrete type. B: associated types in general | A |
| E5 | Where is a use of a held place rejected with a message of its own? | A: in elaboration, by mode and overlap. B: left to the core, reported as P0301 | A |
| E6 | Is the first slice the one listed? | The record's list, or another | As listed |
| E7 | Is the order of work, and the gate on a checker that covers holds and scopes, as listed? | The record's six steps, or another | As listed |
| E8 | Does the core check a trusted lifetime declaration against an approved table (`core.check.trusted`)? | Yes, at the declaration boundary. No: trust the instances elaboration writes, as a new entry of the trust model | Yes |
| E9 | How is a `RefMut` read and written through? | A: `deref(&self)`, `deref_mut(&mut self)`. B: by value, a new reference given back | A |

E4, how `std` writes a trusted declaration, is
[std-trusted-declarations](std-trusted-declarations.md).

## Least committal choice

None is made: no code is written until these are decided.

## Log

### 2026-12-01, design proposed

Raised with the record.

### 2026-12-01, review of PR #35

The review supported E1 A on conditions (checked `exit`, admission of the
instances, names that cannot collide), preferred E2 B, asked for E3's
claim to be limited to concrete scopes, for E5 to cover exclusive holds
and overlap, for E6 to tell independent scopes from places under one key,
and for E7 to carry tests in every step and a gate on the checker. The
record was revised to match, and E8 and E9 were added. The review was
recommendations; none of these is decided.
