# RFC 0237: Drop a remaining whole field before a merge

- **Status:** proposed
- **Issue:** issues/field-joins.md
- **Supersedes:** none

## Summary

Extend the path-end drop for a whole owned local to a whole field of an
owned product. The other fields keep their ordinary availability.

## Motivation

With a guard in `s.a`, the program `if c { take(s.a); } else {} use(s.b);`
can be checked without a run-time flag. The true path transfers a. The
false path drops a before the merge. Both paths can use b. This also
covers extracting an optional guard from a struct with `if let`.
See [the owner decision on #1247](https://github.com/nikhilgarg28/proverb/pull/1247#issuecomment-8273146442).

## Design

Compare the arriving states field by field where the product may be
opened. If a field is moved out on one path and whole on another, end
the remaining whole field on every path that still owns it. Do so after
the path's inner scopes end and before control joins. A whole product
on one path may have to open to expose the corresponding fields. A field
already partly moved is never dropped as a whole. Apply the rule recursively
to eligible parts. Retain the ordinary order among different locals and
visit fields within one local in declaration order, descending into each
nested product before visiting the next sibling.

| Paths | Effect |
|---|---|
| Take `x.s.a` or take nothing | Drop `x.s.a` on the second path. Keep `x.s.b` and other siblings. |
| Take `p.0` or take nothing | Drop `p.0` on the second path. Keep `p.1`. |
| Take b then a or take neither | If a is declared before b, drop a then b on the second path. |
| Take a or take b | Drop b on the first path and a on the second. Neither survives. |

A use of the missing field after the merge is rejected until it is
initialized again. A remaining `!Discard` field cannot be silently
consumed. A field behind `&mut` must agree on both paths. An outstanding
borrow that prevents the drop or an absent permission needed by `drop`
also makes the merge invalid. No new way to open a product is introduced.

The exits of a loop merge as for whole locals. For example, two breaks,
one after taking a and one leaving it whole, require a drop on the latter
exit. An implicit loop exit participates when it reaches that same merge.
A `continue` or ordinary back edge must instead satisfy the loop head,
including the initial entry. It cannot use an exit drop to leave a field
missing that is required at the head. Replacing it before continuing works.
Paths that return do not enter the merge.

## Rules

| Rule | Examples |
|---|---|
| `values.open.join` | `litmus-packages/field-joins/sibling.accept.json`, `litmus-packages/field-joins/linear.reject.json` |

These are design fixtures. The build must test ordinary Drop and linear
fields separately and compare destruction on each path in both C profiles.

## Interactions

Elaboration should emit drops before the merge so Core sees agreeing
states. The Lean model should make the same choice. No Core rule change,
new layout, flag, or assumption about borrowing is proposed.

## Alternatives

Requiring exact agreement rejects ordinary conditional moves. Tracking
the difference at run time would require a flag and postpone cleanup.

## Prior art

The whole-local exception in [chapter 3](../../spec/03-values-and-places.md)
already ends a value on the incoming path that still owns it. This
proposal applies that exception to a smaller place within a product.

## Unresolved questions

The [decision issue](../../issues/field-joins.md) asks for approval of the
wording and the ordering of several remaining fields.
