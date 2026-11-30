# Compile-time log

`log.jsonl` holds one line per recorded run of `cargo xtask bench`, oldest
first. A run times the core checker on generated programs of known size and
is recorded with `cargo xtask bench --record --note "<what changed>"`.

A line has the date, the commit it was measured at (`+changes` if the tree
had uncommitted changes), a note, the machine, and `results`: one entry per
program and configuration.

| field | meaning |
|---|---|
| `program` | which generated program; `fns`, `units` and `scoped` say how it was generated |
| `stmts` | statements in function bodies, not counting blocks and `skip` |
| `bytes` | size of the serialized program |
| `checker` | `reference` is the checker that mirrors the Lean model line for line; any other name is a checker the compiler uses |
| `threads` | threads the checker was allowed; 0 means all the machine has |
| `parse_ms` | time to read the serialized program into memory |
| `check_ms` | best time of up to five runs of the checker alone |
| `stmts_per_s` | `stmts` divided by `check_ms` |
| `rss_kb` | peak memory of the measuring process, which holds the parsed program and nothing else |

The programs are described at the top of `compiler/xtask/src/bench.rs`.
`small`, `medium` and `large` have short functions and differ in how many;
`long` has few functions of about 1,500 statements each; `wide` is `long`
with no local ever going out of scope. The last two exist to show any cost
that grows faster than the length of a function.

Times from different machines are not comparable. Compare lines with the
same `machine`, and when a change is measured, record the run before it and
the run after it on the same machine.
