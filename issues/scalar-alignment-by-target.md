# Some targets align a scalar to less than its size

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that adds each target's alignment of scalars to the layout rule
- **Blocks:** building any program for 32-bit x86 (but Windows) and s390x
- **Rules:** `mach.value`

## Goal

The layout rule aligned every scalar to its size. The C compilers of some
targets do not: the System V ABI of 32-bit x86, and Apple's of 32-bit Arm,
align `unsigned long long` and `double` to 4 bytes, and the s390x ABI aligns
`unsigned __int128` to 8. Proofs compute sizes by this rule, so on those
targets a proof could be told a size the program does not have. The C
backend states the size and alignment of every type of the program to the C
compiler, which then refused every program there, since the library's own
types hold a `u64` and a `u128`.

## Required behavior

- The target says how it aligns the integers of 64 and 128 bits and the
  float of 64. Every other scalar is aligned to its size.
- The checker, the model, the backends and the C compiler give every type
  the same size and alignment on every target.
- An alignment is a power of two and at most the size, and a `usize` is
  aligned as a pointer. The core checker refuses a program that says
  otherwise.
- A program checked for one alignment is not lowered for another.

## Out of scope

- AIX, whose `double` has one alignment as the first field of a struct and
  another after it. The assertions refuse programs there.
- A 128-bit integer on a target whose C has none: the C backend brings its
  own, aligned to 16 bytes, so no foreign type is laid out by it.

## Verification

Programs of the model on i686, armv7, s390x and x86-64, whose proofs state a
size or an alignment that their runs give back; and a source program for
i686 and s390x whose C is compiled by clang for that target.

## Log

### 2026-12-23, review of PR #463
Found by compiling the C of small programs with clang for each target:
the build of computed sizes emitted C for i686 and s390x that clang refuses.
