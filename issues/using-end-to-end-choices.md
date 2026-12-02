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
| E8 | What does the core admit as a function with no body (`core.check.trusted`)? | Only a tagged entry of an approved table, equal to its entry, or a C import that mentions nothing the table defines. Or: check tagged lifetime declarations only. Or: trust what elaboration writes, as a new entry of the trust model | The first |
| E9 | How is a `RefMut` read and written through, and must its binding be `mut`? | A: `deref(&self)`, `deref_mut(&mut self)`; with A1, `using mut r` by `values.local`, changing the decided example `life-lend/using-lend-mut.accept`; or A2, a rule letting `deref_mut` borrow a binding that is not `mut`. B: by value, a new reference given back | A with A1 |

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

### 2026-12-01, second review of PR #35

The review supported E1 to E7 as revised and left two points. E8: checking
only tagged declarations leaves a function with no body and no tag free to
duplicate a token; the record now rejects every function with no body that
is neither a table entry nor an import. E9: `deref_mut(&mut self)` on a
plain `using r` conflicts with `values.local`; the record now offers A1
and A2 and recommends A1, which changes one decided example. Still
recommendations; none of these is decided.

### 2026-12-01, E9 decided

The owner chose A with A1: `deref(&self)` and `deref_mut(&mut self)`, and
`using mut r` to write through the reference. The decided example
`life-lend/using-lend-mut.accept` changes when the record is accepted and
its rules are added. E1 to E3 and E5 to E8 remain open.
