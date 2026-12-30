# RFC 0209: Ignored fields stay in match places

- **Status:** accepted
- **Issue:** issues/ignored-fields-in-match-places.md
- **Supersedes:** none

## Summary

A by-value match on an owned struct or tuple place leaves the parts
covered by `_` and `..` in their original places. Nikhil confirmed
the same rule for match as for let. [Decision](https://github.com/nikhilgarg28/proverb/pull/1039#issuecomment-8213286870)

## Motivation

Chapter 3 describes unbound payload cleanup as if it applied to every
by-value match. The compiler keeps unbound fields of an owned struct or
tuple in place, including through nested struct and tuple patterns.

## Design

An ignored part remains available inside the selected arm. If it is
still there when its original place ends, ordinary cleanup drops it.
The join after the match determines what is available. Two arms of a
nonplain tuple can move the same field and keep another one. If they
move different fields and both reach the join, the join rejects.

A temporary remains alive through the selected arm. At the match exit,
its remaining parts drop before the enclosing code resumes. The
temporary control records the order in the emitted C: the arm calls
`before`, its consumer drops the bound field, cleanup drops the ignored
field, then the continuation calls `after`.

The existing enum cleanup applies where an arm takes a variant apart.
Today the compiler also consumes the whole outer aggregate if a nested
enum arm moves a payload field. A tag test alone preserves the nested
enum. The two cases are recorded as compiler behavior. Nikhil's decision
covers struct and tuple destructuring.

## Rules

| Rule | Examples |
|---|---|
| `values.match.move` | `litmus-packages/ignored-match-fields/tuple.accept.json`, `litmus-packages/ignored-match-fields/record.accept.json`, `litmus-packages/ignored-match-fields/rest.accept.json`, `litmus-packages/ignored-match-fields/all-fields-ignored.accept.json`, `litmus-packages/ignored-match-fields/whole-ignored.accept.json`, `litmus-packages/ignored-match-fields/whole-use-after-move.reject.json`, `litmus-packages/ignored-match-fields/same-fields.accept.json`, `litmus-packages/ignored-match-fields/different-fields.reject.json`, `litmus-packages/ignored-match-fields/nested-record.accept.json`, `litmus-packages/ignored-match-fields/enum-tag-test.accept.json`, `litmus-packages/ignored-match-fields/nested-enum-move.reject.json`, `litmus-packages/ignored-match-fields/enum-move.reject.json`, `litmus-packages/ignored-match-fields/linear-field.reject.json`, `litmus-packages/ignored-match-fields/inside-arm.accept.json`, `litmus-packages/ignored-match-fields/temporary-timing.accept.json` |
| `values.open.join` | `litmus-packages/ignored-match-fields/same-fields.accept.json`, `litmus-packages/ignored-match-fields/different-fields.reject.json` |
| `ops.pat.linear` | `litmus-packages/ignored-match-fields/record.accept.json`, `litmus-packages/ignored-match-fields/linear-field.reject.json` |

## Interactions

Moving a bound field may leave the original place open. A whole use
must still satisfy the ordinary open-place rules. Ignoring a linear
field in a by-value pattern is still rejected under `ops.pat.linear`.
No existing example changes its verdict.

## Alternatives

Dropping ignored fields as the arm finishes would make a later use of
such a field impossible and run its destructor earlier.

## Prior art

Rust's by-value patterns also allow partial moves from a place while
the unbound fields stay there.

## Unresolved questions

Should moving a nested enum payload leave unrelated outer fields
available? The current compiler consumes the outer value. This RFC
records that boundary while the question remains open.
