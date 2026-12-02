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
| E8 | What does the core admit as a function with no body, and who answers for what elaboration writes for a trusted declaration? | A: marked `trusted` or an import, else rejected; the report printed from the core; the trust model names the carrying of trusted contracts as trusted. B: a table of `std`'s declarations in the checker. C: wait for type parameters in the core | A (decided) |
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

### 2026-12-01, E8 decided

The owner chose A. The core checks the program it is given and knows
nothing of `std`; a trusted declaration of `std` and one a programmer
writes are both assumptions and are treated alike; any layer above the
core can produce a wrong program, and a table for one library does not
change that. The table of the previous revision and the restriction on
what an import may mention are withdrawn. This differs from the second
review's request that the checker reject or validate assumptions against
an approved schema; it takes the alternative that review named, an
explicit decision in the trust model.

The owner also asked for type parameters in the implemented core, as
separate work after this. Whether it comes before the build steps here,
which would replace E1's bridge, is not yet settled. E1 to E3 and E5 to
E7 remain open.

### 2026-12-01, order of work decided

The owner decided that type parameters in the implemented core are
designed and built first, as RFC 0001 (pull request 44), and `using`
after. E1's bridge, in which elaboration writes trusted lifetime
declarations per type lent, is then not needed: `std::lifetime` enters the
core as written. The record is to be revised to E1's option B once RFC
0001 is decided, and it has not been revised yet. Since it was written,
`main` has adopted numbered RFCs and removed the reference checker, so the
revision also has to restate the record under that process and drop the
gate on a checker that covers holds.
