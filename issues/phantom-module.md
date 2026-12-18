# The module and prelude entry for Phantom

- **Kind:** decision
- **Status:** open
- **Blocks:** the two module table entries in M1 step 8
- **Rules:** `mod.prelude`, `mod.std.builtin`

## Question

Should the compiler declare `Phantom` in `std::marker` and include that
trait in the prelude? [RFC 0083](../design/rfcs/0083-phantom-module.md)
records the choice implemented in M1. This settles only the location and
prelude visibility of the marker in D128.

The alternatives are an explicit import for every use or a declaration
in `std::perm`. Both change lookup for the marker already used by M1.

## Log

### 2026-12-18, PR #270

The PR guard identified two module table edits without an RFC. The
M1 driver accepted a bound written with an alias of the marker and
rejected the same import from `std::mem` with P0100.
