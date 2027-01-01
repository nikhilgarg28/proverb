# A wrong equation of two recursive functions is refused only after a very long time

- **Kind:** task
- **Status:** open
- **Blocks:** an error in reasonable time for a wrong count of bits
- **Rules:** `ops.int.bit-methods`

## Goal

```proverb
use foundation::logical::count_finite;
fn ones(x: u64) -> (r: u32) gives(@(r === count_finite(x, 63))) { x.count_ones() }
```

`count_ones` gives `count_finite(x, 64)`, so this program is wrong, and `proverb check` should say so.
It runs for minutes and uses gigabytes instead. With the right width it takes 0.4 s, and so does the
error where the width is right and the number is another variable.

The core checker compares `count_finite(x, 64)` with `count_finite(x, 63)` by unfolding both. Each step
has two branches, whose arguments differ (`a / 2` and `(a - 1) / 2`), so nothing repeats and each bit
doubles the work: widths 8 and 7 take 0.6 s, 12 and 11 take 5 s, and 14 and 13 more than 12 s.

A program that is right is not slowed down. This is not special to asm code: `popcnt` and `cpop` meet it
since their contracts state the count.

## Required behavior

The programs above are refused in about the time of a right one. The remedy has to be general, such as a
limit on the work of one comparison, after which it counts as failed and the error says so. It must not
make the outcome depend on the speed of the machine.

## Out of scope

Proving equations of two widths.

## Verification

The program above and one with `popcnt` are refused within a second, and no accepted example changes.

## Log

### 2026-12-27
Found while the contract of `popcnt` was made exact, in the review of pull request 922.
