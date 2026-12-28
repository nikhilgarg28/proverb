# A litmus program about field visibility is rejected for a second reason

- **Kind:** decision
- **Status:** open
- **Rules:** `mod.vis.default`

## Question

May the program be changed as below, so that it is rejected for one reason?

## What is wrong

`litmus/mod-vis/field-other-file.reject.prvb` is to be rejected because
the field `n` is visible only in `counter.prvb`. Its struct `Counter` is
declared with no visibility too, so in `other.prvb` the type itself cannot
be named: name resolution rejects the program at `&mut Counter` (P0102)
before the field is reached. A program rejected for two reasons does not
show that the second reason is checked.

## The change

Declare the struct `pub(mod) struct Counter`, so that the field is the one
reason.

## Verification

`cargo test -p proverb-resolve` then records the program as resolving with
no error; the field error belongs to type checking.

## Log

### 2026-11-30, name resolution

Found when the resolver first read the program's two files as two files.
Not changed: it is a decided expectation, and the owner's to change.

### 2026-12-28, checking the field rules for PR #933

[Accepted RFC 0006](../design/rfcs/0006-code-organization.md) explicitly
retains older examples until a migration is authorized. The original
proposal above predates that decision. Two examples need migration.

- [field-other-file](../litmus/mod-vis/field-other-file.reject.prvb)
  says both files belong to the same module. Under `mod.vis.default`
  the field is visible there. Mutation of a value with a dependent
  proof also creates an unrelated obligation.
- [struct-field-hidden](../litmus/name-binding/struct-field-hidden.reject.prvb)
  declares `pub(mod) struct Point`. Under `mod.vis` that spelling is
  rejected before field access. It cannot isolate `mod.vis.fields`.

I recommend keeping both rejection expectations and moving the use
into an explicit sibling module. Declare a public container with a
private field. Use a read of `Counter.n` in the first program and a
literal naming `Point.x` in the second. Both should diagnose field
privacy at the use. A same-module read across files belongs in a
positive control. The decided sources and diagnostics remain unchanged.
