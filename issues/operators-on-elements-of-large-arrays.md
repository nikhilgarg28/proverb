# Check an operator on elements of a large array without overflowing the stack

- **Kind:** task
- **Status:** open
- **Blocks:** the last step of [declared operators](declared-operators-build.md)
- **Rules:** `core.check.prim`, `types.slice`

## Goal

The compiler must check this program. On main at 39f0b68dd it aborts with a stack overflow:

```
fn write() -> u32 {
    let mut a = [7u32; 100000];
    a[5] = 1;
    let s = &mut a[..];
    s[3] = 2;
    s[99998] = 4;
    s[3] ^ s[99998] ^ s[5]
}
```

The result of `^` is defined as `^` of its operands. So the kernel evaluates the operands, and
to find an element it walks the list, which has the writes in it, one element at a time.

With `s[3].wrapping_add(s[99998])` in place of `^` the program checks today, because the
result of `wrapping_add` is an unknown value with a fact about it. RFC 0164 defines that result
too, so `testkit/tests/source-runs/large-array-slices.prvb` would then abort like the program above.

## Verification

The program above is checked in a driver test with the default stack size, in about the time that
an array of 1,000 elements takes. `large-array-slices.prvb` still passes when `wrapping_add` is
declared as RFC 0164 says.

## Related

[Proving the value of an element](element-value-of-large-array.md) walks the same list, and is slow
where this overflows. [Slices of large arrays](slice-of-a-large-array-overflows-the-stack.md) overflow
at their length.

## Log

### 2026-12-26, project thread "Move integer operators to intrinsics"

Found with a trial of RFC 0164. The cause was read off the trial's behaviour and not traced in
the kernel.
