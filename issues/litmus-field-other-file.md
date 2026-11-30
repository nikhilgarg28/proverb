# A litmus program about field visibility is rejected for a second reason

- **Kind:** task
- **Status:** open
- **Rules:** `mod.vis.default`

## Goal

`litmus/mod-vis/field-other-file.reject.prvb` is to be rejected because
the field `n` is visible only in `counter.prvb`. Its struct `Counter` is
declared with no visibility too, so in `other.prvb` the type itself cannot
be named: name resolution rejects the program at `&mut Counter` (P0102)
before the field is reached. A program rejected for two reasons does not
show that the second reason is checked.

## Required behavior

Declare the struct `pub(mod) struct Counter`, so that the field is the one
reason.

## Verification

`cargo test -p proverb-resolve` then records the program as resolving with
no error; the field error belongs to type checking.

## Log

### 2026-11-30, name resolution

Found when the resolver first read the program's two files as two files.
Not changed: it is a decided expectation, and the owner's to change.
