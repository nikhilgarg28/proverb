# Name the rule that forbids use of a moved local

- **Kind:** decision
- **Status:** closed
- **Closed by:** PR #951 and PR #1004
- **Blocks:** whole-rule coverage for bare value use
- **Rules:** `values.modes.bare`, `values.open.use`, `core.check.move`

## Question

Both the compiler and the shared Lean model reject the second use of `r`.

```proverb
struct R { n: u32 }
fn consume(r: R) {}
fn f(r: R) {
    consume(r);
    consume(r);
}
```

One reading is that chapter 3's move and initialization rules already imply
rejection. A second reading requires an explicit source rule for a moved whole
local. The text of `values.modes.bare` selects between move and copy, and
`values.open.use` covers initialized fields of an open place. Core separately
checks for whole content when moving.

I recommend adding an explicit source rule. Proposed wording follows.

> A local whose value has been moved out may not be read, borrowed, or moved
> again. An assignment may initialize it where the ordinary assignment rules
> permit it. Ending the scope of a moved local does not drop its former value.

## Log

### 2026-12-29, PR #1004

The review identified the missing source rule while checking the named
definition of `values.modes.bare`. The model retains the existing verdict
pending a decision on the English.

### 2026-12-29, owner decision on PR #1004

The owner approved the explicit moved-local rule. An ordinary use after a
move is checked by `values.moved`. After a split join,
`values.open.join` supplies the availability restriction.

The wording and decision-register entry are in [PR #951](https://github.com/nikhilgarg28/proverb/pull/951).
