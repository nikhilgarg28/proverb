# Generic code is checked once for types of every level, as in Lean, so it works at `Heap`: type parameters of types, and those bounded by `Logical`, take types that hold typed memory's records, and all others take ordinary types

- **Aliases:** —
- **Date (UTC):** 2026-12-26 10:31Z
- **Rules or area:** `logic.level`, `logic.level.param`, `logic.level.arg`, `core.level`, `core.level.check`, `core.kernel.level`
- **Source:** project thread "Make generic code work with Heap": "Sounds good - I accept this but I don't want you to build it", about RFC 0159
- **Serves:** P2
- **Recorded in:** RFC 0159, spec, issue type-levels
- **Audit:** changes the part of [ghost-records-hold-dyn](ghost-records-hold-dyn.md) that keeps such types out of generic arguments and std's containers
