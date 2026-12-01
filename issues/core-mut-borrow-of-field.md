# `&mut` of a field of a whole struct

- **Kind:** decision
- **Status:** closed
- **Closed by:** the accepted record [design/core-contents.md](../design/core-contents.md)
- **Rules:** `core.check.call`

## Question

`&mut` of a field of a whole struct. `core.check.call` needs the
place passed by `&mut` to be whole and afterwards gives it a fresh content.
For `&mut v.len` with `v` whole, the content of `v` cannot be updated
without opening it. The model requires `unpack` first for `&mut` of a
field, and allows `&` of a field of a whole struct. The rule should say so.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 6).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, core revision

Decided: passing a part of a whole place by `&mut` leaves the place whole,
and its content afterwards is its old content with the part replaced
(`core.check.call.part`). A field that a sibling's type mentions is still
passed only after `unpack`.
