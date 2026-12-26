# RFC 0125: A join point or loop lists the fields it writes

- **Status:** accepted
- **Issue:** issues/loops-forget-unwritten-fields.md
- **Supersedes:** none

## Summary

A Core join point or loop lists the places its predecessors write and gives
each a new variable. The compiler listed whole locals only, so a loop that
wrote `p.x` forgot everything about `p.y`. This RFC says that a listed place
may be a field, that elaboration lists the field a write goes to, and that
every field not listed keeps its value.

## Motivation

```proverb-loose
fn sweep(p: &mut Point, n: u32) needs(@(p.y === 1)) gives(@(final!(p).y === 1)) {
    let mut i: u32 = 0;
    while i < n {
        p.x = i;
        i = i + 1;
    }
}
```

This was refused with "cannot prove `(final!(p).y === 1)`", although nothing
writes `p.y`. The program had to carry the fact through the loop itself, in a
`let mut` proof assigned in each round. A struct with one field for each CPU
register needs one such proof for every register that the loop leaves alone.

An `if` did not have this problem, because elaboration passed one fact for
each unwritten field to the code after it. Those facts are not free: every
later proof looks at them.

## Design

In Core, a join point may list a field below a local:

```proverb-loose
join j[p.x -> v]() = { .. } in ..       // p.y is as at the join statement
loop l[p.x -> v]() exit [p.x -> w]() { .. }; ..
```

After the join, `p` is the struct it was at the statement with `v` at `x`. So
`p.y` is the same term as before and the facts about it still apply. No fact
is added.

A jump is accepted only where each field that is not listed holds what it
held at the statement. The checker compares them one by one, so it needs no
rule that a struct equals the struct of its fields. A jump that wrote an
unlisted field is rejected.

Elaboration lists the field written. It lists the whole local in three cases:

- a path writes the whole local;
- the local is not whole at the statement, for example where a field was
  moved out;
- the type of a sibling mentions a field on the way to the one written. Such
  a field cannot be written on its own either (`core.check.call.part`).

A write to an element of an array field, or to the payload of an enum field,
lists that field: other elements are forgotten, as before.

Measured on 2026-12-24 with a trial build, against main:

| | Before | After |
|---|---|---|
| 30 fields, three `if`s that write one of them | 0.79 s | 0.26 s |
| Elaboration of the benchmark with 1,000 functions, in instructions | 1,121 M | 1,138 M |

All programs of the repository get the same verdict as before, with the same
messages.

## Rules

| Rule | Examples |
|---|---|
| `core.check.join` | `litmus/logic-facts/unwritten-field.accept.prvb`, `litmus/logic-facts/unwritten-field.reject.prvb` |
| `core.check.loop` | `litmus/logic-facts/unwritten-field.accept.prvb`, `litmus/logic-facts/unwritten-field.reject.prvb` |
| `core.syntax.statements` | `litmus/logic-facts/unwritten-field.accept.prvb`, `litmus/logic-facts/unwritten-field.reject.prvb` |
| `elab.join` | `litmus/logic-facts/unwritten-field.accept.prvb`, `litmus/logic-facts/unwritten-field.reject.prvb` |
| `logic.version` | `litmus/logic-facts/unwritten-field.accept.prvb`, `litmus/logic-facts/unwritten-field.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | Holes after a loop may now be filled that were not. An `if` no longer adds a fact for each unwritten field |
| Ownership and permissions | A field moved out and put back in each round counts as written. The other fields keep their values |
| Erasure and runtime behavior | None. Listed places have no run-time meaning |
| Modules, compilation and caching | Code after an `if` on a large struct checks faster |
| C interoperability | None |
| Diagnostics | None. Core's own errors name the field that differs |
| Trust model and Lean model | Core's rule changes in the model and in the compiler's checker. No new trust |

## Alternatives

- **A fact for each unwritten field, at loops too.** Core stays as it is, but
  every fact in scope slows the proofs after it, and a struct of registers
  has dozens of them.
- **Leave it as it is.** The program carries each fact in a `let mut` proof.

## Prior art

Dafny's `modifies` clause for a loop and Frama-C's `loop assigns` name what a
loop may write, and everything else keeps its value. There the programmer
writes the list. Here elaboration computes it, and Core checks it.

## Unresolved questions

None. The build changes the Lean model and the compiler, with
hand-written Core programs on both sides of each condition and random ones.
