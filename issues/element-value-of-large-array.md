# Prove the value of an element of a large array without walking to it

- **Kind:** task
- **Status:** open
- **Rules:** `types.slice`

## Goal

This is accepted, but takes 9 s to check. With 10,000 elements it takes
0.5 s, and with 1,000,000 it does not finish in 30 s:

```proverb
fn main() {
    let a = [42u32; 100000];
    let s = &a[..];
    let r = s[99999];
    prove!(r === 42);
}
```

The proof compares the element at 99,999 of a list of copies with 42, and
the kernel finds that element by walking the list up to it, one copy at a
time. The time should not depend on the index.

The read `s[99999]` alone, without the `prove!`, takes 0.2 s at any length:
its bounds need only the array's length, which the search puts in as a
numeral.

## How it is verified

The program above checks in the same time with 100 and with 1,000,000
elements. `prove!(r === 41)` stays refused, as quickly. Checking std and the
other programs costs no more.

## Out of scope

An array with its elements written out, `[1, 2, ..]`.

## Log

### 2026-12-25, slices of large arrays

Found while fixing a stack overflow on slices of arrays with 10,000
elements.

### 2026-12-30, the build of RFC 0214

The kernel reads the element directly, so the program above checks in 0.06 s
with 100 and with 1,000,000 elements. `prove!(r === 41)` is refused in 0.05 s at
100. At 1,000,000 it took 6.6 s, and 8.2 and 10.2 s in two later runs with the
compiler's daemon already running. So a false claim about a large array is still
slow to refuse, and this stays open for that.
