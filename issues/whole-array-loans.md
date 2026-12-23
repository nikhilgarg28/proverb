# Facts between two loans of a whole array

- **Kind:** decision
- **Status:** open
- **Blocks:** `sort(&mut a[..])` followed by `binary_search(&a[..], ..)` on a local array
- **Rules:** `types.slice`, `core.check.array-slice`

## Question

A callee's facts about `&mut a[..]` are lost at the next `a[..]` when `a`
is an array. How should they be kept?

1. Lend an array as a slice by a conversion in Core, `&mut p as [T]`, which
   elaboration writes for `a[..]` (RFC 0106). Changes the spec, the Lean
   model and Core, and not search. Recommended.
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

### 2026-12-23, the owner on the first draft

The first draft made `a[..]` itself a form of place. The owner objected that
Core would then learn a spelling, and asked whether elaboration could do it.
Elaboration was prototyped (branch `claude/view-facts-spike`) and is too
costly for arrays when it carries facts both ways. The owner agreed to
rewrite the RFC around the conversion, for review before it is built.
