# RFC 0122: `linear` considers up to 64 facts and 64 atoms

- **Status:** accepted
- **Issue:** issues/linear-limits.md
- **Supersedes:** none

## Summary

RFC 0047 lets the hole procedure `linear` consider at most 32 facts and 32
atoms for one goal. This RFC raises both to 64. The other limits, 3 splits
and 256 rows, stay. A goal past a limit still fails with an error that names
the limit.

## Motivation

Code that names every step has more unknowns than code that nests its
expressions. In this function each `let` adds an atom and an equation:

```proverb-loose
fn sum4(p: &[u64], i: usize) -> .. {
    let i1 = i + 1;
    let i2 = i1 + 1;
    let i3 = i2 + 1;        // p[i3] needs i3 < p.len()
    ..
}
```

A loop unrolled by hand reaches 32 atoms at 31 such steps. A routine written
one machine instruction at a time names every intermediate value, and reaches
it with a loop of about 13 instructions. Three real routines written that way
were refused: `addmul_1`, `mpih_add_n` and a constant-time `memcmp`.

## Design

Only the two numbers in `logic.hole.linear.facts` change. An atom that an
equation in scope defines still counts, so the limit can be read off the
source: it is the number of different unknowns that the goal reaches.

Measured on 2026-12-24 with the compiler of PR #618:

| | 32 | 64 |
|---|---|---|
| The three routines | refused | checked, about 1 s each |
| Steps `let i2 = i1 + 1` in a row | 31 | 63 |
| A goal that fails in such code | 1 to 3 ms | 5 to 35 ms |

No goal in std or in the repository's programs reaches 32 facts or atoms, so
their checking time does not change.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.linear.facts` | `litmus/logic-hole/linear-64-atoms.accept.prvb`, `litmus/logic-hole/linear-65-atoms.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | Holes that failed on a limit may now be filled. A proof found before is found as before |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | A goal with more than 32 atoms costs more, above all where it fails |
| C interoperability | None |
| Diagnostics | The message names the new number |
| Trust model and Lean model | None. The kernel checks the certificate as before |

## Alternatives

- **Keep 32.** Longer code then needs `by` proofs written by hand, or a split
  into smaller functions, only because of how many names it uses.
- **Count only the atoms left once equations are solved.** Named steps would
  then cost nothing against the limit, whatever the length of the code. But
  the limit could no longer be read off the source, and a goal that fails
  after 60 steps took 50 to 300 ms.

## Prior art

Lean's `omega` has no limit on facts or atoms. It relies on Lean's limit on
total work, which gives an error that names no cause in the program.

## Unresolved questions

None. The build is one change of two constants, on top of PR #618, which
counts the rows as the specification says.
