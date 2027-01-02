# Which Core term should build an array of empty slots?

- **Kind:** decision
- **Status:** open
- **Blocks:** constant-size checking and const-parameter lengths for empty slot repeats
- **Rules:** `core.syntax.statements`

## Question

Should Core admit a repeat of a payload-free union constructor without
requiring its type to be Copy? Which constructors should qualify?

RFC 0216 (`rfc-0216-accepted`, #1104, `partial.slot.repeat`) already
requires this source program to work. The question is how to represent
it in Core while preserving the restriction on copying existing values.

```proverb-loose
use std::heap::Slot;

fn empty<T: ?Discard, const N: usize>() -> [Slot<T>; N] {
    [Slot::Uninit; N]
}
```

## Options

1. Check a repeat of a constructor with no fields once. Restrict it to
   slots, or allow any nullary union constructor that can be built
   independently. The latter would generalize the RFC's exception. A
   variable, an Init payload and an arbitrary call must not gain Copy.
2. Keep Core's operand repeat and add a checked array builder that calls a
   constructor once per element. This could also represent a handwritten
   `T::uninit()` that writes bytes, as RFC 0216 requires. It needs rules
   for effects and proof of the result. Empty slots must still erase
   without a loop.
3. Keep expanding literals into separate constructions. This adds no
   Core rule but cannot meet the accepted requirement for abstract
   lengths and imposes a large compile-time cost.

## Log

### 2026-12-31, review of #1109

Queue job 818 ran `cargo run -q -p proverb-driver --bin proverb -- check`
on the function above on the shared Arm Linux worker with a distinct
source file for each size. Wall time including Cargo after a warm-up at
100 elements was 0.269 s for 4,096 and 40.219 s for 65,536. Both checked.
With N abstract the result was P0907, `core.syntax.statements`, because
`[o; n]` copies a value that is not Copy. No trusted checker change was
made in #1109.
