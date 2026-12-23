# Facts between two loans of a whole array

- **Kind:** decision
- **Status:** open
- **Blocks:** `sort(&mut a[..])` followed by `binary_search(&a[..], ..)` on a local array
- **Rules:** `types.slice`, `core.check.element`, `core.check.call.part`, `core.check.hold`

## Question

A callee's facts about `&mut a[..]` are lost at the next `a[..]` when `a`
is an array. How should they be kept?

1. Make `a[..]` its own place form in Core, the array read as a slice
   (RFC 0106). Changes the spec, the Lean model and Core, and not search.
   Recommended.
2. Leave it. `let v = &mut a[..]` and using `v` for both calls already
   checks.
3. Add a rewrite to proof search. Changes no rule, and makes every search
   slower.

## Log

### 2026-12-23, slice and array gaps thread

Found while fixing item 2 of the audit on PR 437. The other causes of that
item are fixed without a rule change. RFC 0106 is a draft of option 1.
