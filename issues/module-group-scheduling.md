# Import tables, signatures and layouts are built for the whole crate at once

- **Kind:** task
- **Status:** later
- **Rules:** `mod.cycles`, `mod.signature`

## Goal

After parsing, the compiler finds the module graph, groups the modules that
depend on each other in cycles, and builds import tables, signatures and
layouts one group at a time in dependency order, independent groups in
parallel. A module's signature is then complete without waiting for the rest
of its crate.

## What happens now

Resolution builds one import table for the whole package and type checking
merges the signatures of all files; layouts are computed with every
declaration in view. These phases are fast today (resolution and type
checking together are 30 to 70 ms on the 4,000-function package of
`spikes/name-lookup-costs/`), but they are whole-crate steps that cannot
start until every file is parsed, and cannot be pipelined with code
generation of finished modules.

## Required behavior

Groups are found from the parsed files: imports and qualified paths in
bodies both make edges. Within a group, the current whole-group algorithm;
across groups, dependency order. Without glob imports (RFC 0014, G1), a
group's import table needs repeated passes only for named re-exports that
form a cycle inside it.

## Out of scope

Forbidding module cycles (RFC 0014's deferred M2).

## How it is verified

A spike over a generated crate with many small groups and one large one:
the phases' time by group size, and how much earlier downstream modules
start.

## Log

### 2026-12-06, RFC 0014

Raised with RFC 0014's section on modules.
