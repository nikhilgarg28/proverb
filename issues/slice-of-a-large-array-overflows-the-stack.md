# Prove a bound in a slice of a large array without overflowing the stack

- **Kind:** task
- **Status:** open
- **Blocks:** programs that borrow an array of about 10,000 elements or more as a slice
- **Rules:** `core.check.len`, `logic.hole.linear.facts`

## Goal

The compiler must check this program. Today it aborts with a stack
overflow:

```
fn main() -> u32 { let a = [42u32; 10000]; let s = &a[..]; s[3] }
```

With 1,000 elements it is checked in 0.2 s, and with a larger thread stack
so is one with 30,001. Indexing the array itself works at any length. The
bound may also come from an `if` or a loop: whatever asks for a fact about
the length of `&a[..]`, `&a[1..]` or `&a[..n]` overflows.

Proof search asks the kernel whether two types are equal, and the kernel
takes a few frames for each unit of the array's length
(`Kernel::reduce_primitive`, `whnf`, `whnf_app` in
[proof_kernel.rs](../compiler/crates/core/src/proof_kernel.rs)).

[Computing `pow2` of a large literal](large-powers-overflow-the-stack.md)
ends in the same way for another reason. A limit on the kernel's depth would
turn both into an error message, but this program must be accepted.

## Verification

The program above, and the same one with 4294967301 elements of `()`, are
checked in the driver's tests with the default stack size, in about the time
that 1,000 elements take.

## Log

### 2026-12-25, storing a slice's length as a `usize`

Found while testing slices of more than 2^32 elements. It is older than that
change: main at 14d90106f overflows as well.
