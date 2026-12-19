# Opposite verdicts for the same Charter relay

- **Kind:** decision
- **Status:** closed
- **Closed by:** c51548a73 in #270, integrated through 914582f81 in #273
- **Rules:** `perm.charter`, `perm.record`, `fn.erase`

## Original question before c51548a73

Should the two variants exercise a shared borrow in an erased function,
or a by-value snapshot in a logic function?

In `litmus/perm-charter/`, `charter-steps-borrow-records-variant-2.accept.prvb`
and `charter-steps-borrow-records-variant-4.reject.prvb` have identical
programs after stripping litmus comments. Both declare `certify` with a
by-value `Snap<Right<R>>`. The rejection expects a shared parameter on
line 57. Both actually pass a reference to the by-value `relay` on line
62 and get P0202 there. Changing only line 62 to pass by value then
reveals P0230 at the call to the runtime function `Deed::validate` in
logic code.

I recommend testing erased borrowing. Use a Phantom, non-Discard record
and two erased functions taking `&Right<R>`. Have the helper validate
the deed locally. Vary only the reborrow at line 57. Keep a separate
test for exporting the proof of validity at the empty state. That
obligation needs the equality field and currently gets P0312 even
with correct borrows. Alternatively, keep both snapshot signatures and
test the passing mode of a purely logical helper without calling
`Deed::validate` in logic. That would no longer test an erased borrow.

## Log

### 2026-12-19, PR #273

An audit of single-file decided programs ignoring test comments and blank
lines found this conflicting pair. The compiler regression
`erased_charter_relay_must_reborrow_a_linear_record` isolates the
borrowing question. Neither decided file has changed.

### 2026-12-19, PR #273, explicit equality

M1-941 fixes the P0300 that blocked an explicit binding of the equality
field. The erased helper can retain its full guarantee with this body.

```
let eq = right.et;
rewrite right.e => R::empty() using eq;
let valid = Deed::validate(&right.owned);
_
```

Removing the rewrite gives P0312 as required by `logic.eq.use`. Removing
validation also gives P0312. The regression now covers both. This resolves
the independent proof question. The two conflicting verdicts remain for
owner review.

### 2026-12-19, parent refresh in PR #273

PR #270 changed both examples in c51548a73. Both helpers are now erased
functions taking shared references. Variant 2 explicitly reborrows with
`certify<R>(&right)`. Variant 4 passes `right` and expects P0202 at
that call. This resolves the contradiction without a new language rule.
The litmus files here are identical to 914582f81.

The stronger proof-return test above still exercises the rewrite and
local validation separately. Variants 3 and 5 are different diagnostic
questions. Each attempts a runtime call in logic and also has argument
errors. Check their P0230 marks separately from the borrow pair.

### 2026-12-19, M1-950

The typer now reports P0230 on selecting a runtime function in logic.
Variants 3 and 5 reach their marks at lines 57 and 62. Variant 5 also
has an independent type error at the later call. The two borrow verdicts
are unchanged.
