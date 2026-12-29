# Does an in-scope inequality suffice for identical element indices?

- **Kind:** decision
- **Status:** open
- **Blocks:** whole-rule coverage for element exclusivity
- **Rules:** `values.exclusive.elements`, `logic.hole.fact`, `core.check.apart`

## Question

Consider this function with an inconsistent requirement.

```proverb
use std::mem::swap;
fn f(xs: &mut [u32; N], i: usize)
    needs(@(i < N), @(i !== i))
{
    swap(&mut xs[i], &mut xs[i]);
}
const N: usize = 2 + 2;
```

The compiler rejects the two accesses with P0307. The shared Lean model
also rejects before asking proof search for `i !== i`. One reading of
`values.exclusive.elements` accepts whenever the inequality has checked
evidence, including a named fact in an inconsistent context. Another
reading treats identical index values as an explicit exclusion from the
rule, even with such evidence.

I recommend the proof-based reading unless the identical-place
exclusion is a deliberate source restriction. It fits the English
and would leave the ordinary identical-index case to fail when it
cannot furnish evidence. If the restriction is deliberate, name it
in the English.

## Log

### 2026-12-29, PR #1004

Recorded from the `same_index_absurd` review example. The model's
existing rejection is preserved pending the owner's decision.
