# Facts between two loans of a whole array

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0106 (PR #475)
- **Blocks:** `sort(&mut a[..])` followed by `binary_search(&a[..], ..)` on a local array
- **Rules:** `types.slice`, `core.check.element`, `core.check.call.part`, `core.check.alias`

## Question

A callee's facts about `&mut a[..]` are lost at the next `a[..]` when `a`
is an array. How should they be kept?

1. A range that covers a whole array, as `a[..]` does, has the array's own
   contents in Core (RFC 0106). Changes the spec, the Lean model and Core,
   and not search. Adds no form. Recommended.
2. Leave it. `let v = &mut a[..]` and using `v` for both calls already
   checks.
3. Restate facts in elaboration when a `&mut a[..]` ends. Changes no rule.
   Facts between `a` and `a[..]` are still lost.
4. Add a rewrite to proof search. Changes no rule, and makes every search
   slower.

## Log

### 2026-12-23, slice and array gaps thread

Found while fixing item 2 of the audit on PR 437. The other causes of that
item are fixed without a rule change. RFC 0106 is a draft of option 1.

### 2026-12-23, after the first draft

The first draft made `a[..]` itself a form of place. The owner objected that
Core would then learn a spelling, and asked whether elaboration could do it.
Elaboration was prototyped (branch `claude/view-facts-spike`) and is too
costly for arrays when it carries facts both ways. The owner agreed to
rewrite the RFC around a conversion from array to slice.

Review of that version found programs that check today and would be lost,
since Core would have had two ways to write the whole of an array. The RFC
now changes what a covering range contains and adds no form. The owner has
not seen this version yet.

### 2026-12-23, RFC 0106 accepted

The owner chose option 1 at 15:17Z, after reading that a contract about
`a[0..hi]` called with `hi` equal to the full length needs an extra proof
step.
