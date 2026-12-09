# Clearing a plain place before an overwrite

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0032 on 2026-12-09, recorded on PR #138
- **Blocks:** overwriting plain places in elaboration (RFC 0032 build)
- **Rules:** `core.check.clear`, `elab.overwrite`, `core.check.assign`

`core.check.assign` writes only a moved-out place, so Core cannot overwrite
a plain value: `x = x + 1`, `p.x = 3` and `*r = 5` have no translation.

## C1: how Core overwrites a plain place

- (a) `core.check.assign` accepts a moved-out or plain place.
- (b) A new statement ends a plain value and leaves the place moved-out;
  assign stays as it is, and an overwrite is two statements.
- (c) No rule change: locals only, through `end x; var x; x := v`.

Decided: (b), named `clear p`.

## Log

### 2026-12-09, project thread

The owner was asked C1 with (a) recommended. The owner preferred (b): same
meaning for a plain place, and room to change what ending a value means
later. Names `discard` (a type class), `end`, `release` and `vacate` (a
memory step of RFC 0023) were ruled out; the owner chose `clear`. Lowering:
`clear` erases to nothing, so `clear p; p := r` is the assignment `p = r`
in the IR and in generated C and Rust.

### 2026-12-09, RFC 0032 review

A fresh adversarial review found 10 issues, all fixed in the RFC: `clear`
on an open place now requires its enclosing obligation consumed (as
`end` does); clearable places are defined (no statics, elements or `&`
roots); elements stay written by `elab.element`; a `&mut` parameter is
written as `r = e`; the hold premise defers to `core.check.hold`; a plain
local unavailable after a join is covered; field overwrites `unpack`
first; the chapter 13 edits are listed. RFC marked proposed.

### 2026-12-09, accepted

The owner accepted RFC 0032 (2026-12-09, 05:15 UTC) with no further
decision.
