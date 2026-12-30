# RFC 0129: small values travel in registers between Proverb functions

- **Status:** accepted
- **Issue:** issues/values-in-registers.md
- **Supersedes:** none

## Summary

When one Proverb function calls another, a struct, tuple, enum, array or slice of up to 32 bytes
travels in registers, both as an argument and as a result. Today each one is written to memory, and
its address is passed.

There is no new syntax, and no program changes its meaning or its proofs. `trust.abi.foreign`
already says that ordinary functions have an implementation-defined calling convention, so no rule
changes either. Performance work needs no RFC by the [RFC process](README.md). The owner asked for
one here, because the convention affects several builds in progress. The owner accepted it on
2026-12-25, which authorizes the build, with
[four choices](../../issues/values-in-registers.md): values up to four words, arguments as well as
results, `swifttailcc` for `become`, and Cranelift only if measurements support it. A fifth choice,
the same day, gave arrays of small numbers vector registers.

The build is a pull request of its own. The measurements come from a throwaway change to the LLVM
backend, except those in "Arrays of small numbers", which come from versions of the build.

## Motivation

```
struct Fe { a: u64, b: u64, c: u64, d: u64 }

fn add(x: Fe, y: Fe) -> Fe { .. }
```

`Fe` is 32 bytes, as are a SHA-256 digest and a 256-bit number. A call of `add` that is not inlined
takes three addresses. The caller has both arguments in memory. The callee copies them, computes, and
writes the result where the caller said, and the caller copies it to where it belongs.

The same happens for smaller values. The LLVM and Cranelift backends pass by address every value
that is not a single number, `bool`, `char` or pointer, and so also `(u64, u64)` and `Option<u64>`. A
C or Rust compiler returns those in two registers.

This matters only for calls that are left after inlining:

- **In small programs there are none.** We built 56 of the programs in
  `testkit/tests/source-runs` for release. LLVM inlined every call between Proverb functions.
- **In a large program there are many.** No large Proverb program exists, so we counted in this
  compiler's own checker, `proverb-core`, which is written in Rust. After optimization it has
  114,279 calls, and 3,620 of them get their result through memory. Of those, 2,334 results (64%)
  are of three or four words. Nearly all of these, 2,238, are of three. This counts places in the
  code, not how often each one runs.

## Design

### The rule

A word is as large as a pointer: 8 bytes on the 64-bit targets, 4 on a 32-bit one. The limit is four
words, so 32 bytes or 16.

1. A value of at most **four words** is passed and returned as its words. A larger one goes by
   address, as today.
2. A word is an integer or a pointer, and an array of small numbers uses vectors:

   | What the word holds | Passed as |
   |---|---|
   | One pointer, in every variant that uses the word | a pointer, so that LLVM keeps knowing what it points to |
   | One number, `bool` or `char` | an integer. Floats are integers here, as in the backend today |
   | Half of a `u128` | an integer |
   | Up to 16 bytes of an array of numbers smaller than a word, if the array is larger than a word | a vector |
   | Several smaller fields, as in `(u32, u32)` or the tag and payload of `Option<u32>` | an integer |
   | A pointer in one variant and a number in another | an integer. LLVM then no longer knows what the pointer points to |
   | The end of a value whose size is no multiple of a word | an integer, filled up with zeros and never read past the value |

3. **Bytes that mean nothing are zero.** A word may contain padding, or the payload of a variant that
   the value does not have. In LLVM one `poison` byte spoils the whole word, and the bytes that do
   mean something with it. So the backend clears such bytes before it forms the word, and passes
   zero for a word that is not used at all. Today it clears a new value before writing its fields.
   The build must keep that.
   The owner added the vector row on 2026-12-25, after the first measurements of the build. See
   "Arrays of small numbers" below. It covers `[u8; 9]` to `[u8; 32]`, the same for `u16` and `u32`,
   and a struct that holds only such an array. Vectors have 16 bytes, which every x86-64 and aarch64
   processor supports, so that the convention does not depend on `--target-cpu`.
4. A borrowed argument, `&x` or `&mut x`, stays an address, since a program may ask for that address.
   A borrowed slice is the address of its elements and its length, as in PR 646.
5. A zero-sized value takes nothing, as today.
6. When the registers for arguments run out, the remaining words go on the stack.
7. A field may start inside one word and end in the next, as the payload of `Option<(u32, u32)>`
   does. The backend then reads and writes the word in pieces, cut where the field's own words
   begin. Otherwise LLVM sees accesses that overlap in part, and keeps the value in memory even where
   the call is inlined. In one test the cut made a call take 3 instead of 12 ns.

Which way a value travels follows from its type and layout alone. It does not depend on the body of
the function, on who calls it, or on how many registers are left. So a call through a function
pointer or a trait value is made like any other, and a change to a body never recompiles a caller for
this reason. Callers depend on the layout already today, because they reserve the space.

`extern fn` and imported C functions keep the C convention exactly.

### How many registers each convention has

We compiled small functions with LLVM 23, the version in Rust 1.101. This is how many `u64` results
each convention returns in registers. Beyond that number, LLVM uses memory without being told.

| LLVM convention | x86-64 | aarch64 | riscv64 | Tail call between functions with unequal parameters |
|---|---|---|---|---|
| C, and `fastcc` | 3 | 8 | 2 | no |
| `tailcc` | 3 | 8 | not available | yes, if the result fits in registers |
| `swiftcc` | 4 | 8 | not available | no |
| `swifttailcc` | 4 | 8 | not available | yes |
| `x86_regcallcc` | at least 10 | not available | not available | no |

Our LLVM backend builds for x86-64 only today. The other columns show that the rule fits what comes
later. Ordinary functions use `swiftcc` on x86-64 and aarch64. On x86-64 the fourth word is what it adds
over the C convention. On riscv64 they use the C convention, and results of three or four words
go through memory there. That costs speed only.

### Together with `become` (RFC 0126)

RFC 0126 gives functions that contain `become`, or are reached by it, the convention `tailcc`. On x86-64 LLVM
refuses such a call if the result has four words, because it would need memory. With `swifttailcc`,
LLVM accepts it on both targets. We checked that it compiles, and did not run one.

Two things follow for RFC 0126 (choice V3, decided):

- **It uses `swifttailcc`**, with the same words as here.
- **Such a function has two entries.** A call has to use the convention of the function it calls.
  If callers used the new one directly, adding a `become` to a body would recompile all of them. So
  `become` goes to the function itself, and ordinary calls go to a small function in front of it with
  the ordinary convention. RFC 0126 has that small function already, for a function whose address is
  taken.

`swifttailcc` for every function would avoid the second entry. In our measurements it cost 0.1 to
0.2 ns more for most calls.

### Copies

The backend copies a value of several fields as bytes. PR 646's thread found that LLVM then
sometimes cuts a pointer into two halves, which made seven of 46 loops 15 to 184 times slower when
inlining ran first. No pointer is cut if the copy moves the
words of rule 2. They are what such a copy should move for a value of at most four
words. The build uses one function for both, so that calls and copies agree.

### The other backends

- **Cranelift**, which makes development builds by default, passes by address as well. Its convention `tail`
  returns up to eight words in registers on x86-64. All calls remain in a development build, so the
  gain may be larger there. We have not measured it, neither for running nor for compiling.
- **The C backend** passes structs by value, and the C compiler decides. It stays as it is.

## Measurements

The throwaway change to the LLVM backend passes every word as `i64`, for arguments and results. So
pointers that stay pointers, and copies by words, are not measured, and none of these programs
passes a pointer or a slice in a struct.

One x86-64 machine with LLVM 23 at `-O3`. Each program calls one small function 100 or 200 million
times, and that function was kept from being inlined. Times are nanoseconds per round of the loop,
the best of seven runs. The median was within 9% of the best.

| What is passed | Today | `swiftcc` | `swifttailcc` |
|---|---|---|---|
| Two `Fe` in, one out | 6.18 | 2.07 | 2.06 |
| Three `Fe` in, one out | 6.24 | 2.08 | 2.23 |
| One `Fe` in, one out, read from an array and written back | 5.79 | 0.92 | 1.02 |
| Two `[u32; 8]` in, one out | 3.68 | 1.56 | 1.70 |
| The same, built for AVX2 | 3.64 | **3.85** | 3.83 |
| A struct of 24 bytes in and out | 1.01 | 0.78 | 0.85 |
| An enum of 24 bytes out | 1.12 | 0.93 | 1.04 |
| An enum of 16 bytes out | 1.52 | 1.37 | 1.50 |
| `(u64, u64)` out | 0.63 | 0.52 | 0.61 |

- **Large gains are at four words.** Part of the time today is a stall: the callee writes the result
  in pieces of one size, and the caller reads it back in larger ones, which the processor cannot
  serve from its store buffer.
- **Up to three words the gain is 10 to 25%.**
- **One case got 6% slower.** With AVX2, eight `u32` fit in one vector register, and splitting them
  into four words costs more than memory. This is what Rust ran into. See Prior art.
- **These calls do almost nothing else.** In a whole program the gain is far smaller. Go
  reports [about 5%](https://go.dev/doc/go1.17) from its change, which replaced a convention that
  used no registers at all.
- **Results alone gain less.** In an earlier run of the same programs, two `Fe` in and one out
  went from 6.7 to 5.7 ns with results in registers, and to 2.2 with arguments too. For the `Fe` from
  an array, results alone were enough.
- **Passing by address when registers run out was worse** with three `Fe` in that earlier run:
  5.5 ns instead of 3.6. Hence rule 6.
- The 56 programs gave the same results as before. Their code grew by 1.2%, although no
  call was left in them. We have not found out why.
- Compile time is not measured. One small program is too little to say anything.

### Arrays of small numbers

The build first passed all arrays in integer registers. Code that computes on every byte then has to
take each one out of an integer and put the results back together. So these arrays use vector
registers instead. The other choice was to leave `u8` and `u16` arrays in memory. Nanoseconds per
round, plain x86-64 and then AVX2:

| What one call does | Today | Integer registers | Vector registers |
|---|---|---|---|
| Compute on two `[u8; 32]`, one out | 3.8, 4.2 | 6.8, 11.8 | 0.6, 2.1 |
| The same in a loop over the bytes | 4.2, 4.2 | 9.5, 12.6 | 0.9, 2.1 |
| Compute on two `[u8; 16]`, one out | 4.0, 4.1 | 4.4, 5.9 | 0.7, 0.8 |
| Compare two `[u8; 32]` | 7.2, 7.4 | 2.3, 1.8 | 2.3, 2.3 |
| Return one of two `[u8; 32]` | 1.4, 1.9 | 1.3, 1.6 | 0.9, 1.3 |
| Add two `[u32; 8]` | 3.7, 4.4 | 1.6, 4.1 | 0.5, 1.9 |
| Mix four `u32` one by one | 10.7, 10.8 | 4.7, 4.7 | 6.0, 5.8 |
| Read two `u64` from `[u8; 16]` | 5.5, 5.6 | 1.3, 1.3 | **2.9, 7.9** |
| Read two bytes of `[u8; 32]`, and store single bytes between calls | 1.2, 1.7 | 1.1, 1.7 | **5.8, 3.1** |

The last two rows are the price: code that touches a few bytes one at a time can get slower than
today. An array of up to one word stays an integer, since reading a number from four or eight bytes is
common and was almost three times faster that way for `[u8; 4]`. Computing on each byte of `[u8; 8]` would be
faster in a vector (0.5 instead of 3.3), but both beat today (7.5).

These are the best of five runs of 100 or 200 million rounds, on the machine of the measurements above.

## Rules

None: process only. The existing rule `trust.abi.foreign` leaves the convention of ordinary functions
to the implementation, and `trust.abi` fixes that of extern functions. Neither changes.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. The convention is not part of a type and cannot be named |
| Contracts, logic and proofs | None |
| Ownership and permissions | None. `&` and `&mut` still pass an address |
| Erasure and runtime behavior | Same results. Erasure and the runtime IR stay as they are; the change is in `abi.rs`, `lower.rs` and `lib.rs` of `backend_llvm`, the last for the call of `main` |
| Modules, compilation and caching | A caller depends on the signature and the layouts of its types, as today. Objects built before and after the change cannot be linked together, so the cache key gets a new version |
| C interoperability | None. The small functions between C and Proverb convert, as today |
| Diagnostics | None |
| Trust model and Lean model | No new entry. `trusted.backend` covers how calls are made. Lean's model ends at the erased program |
| PR 646 | A borrowed slice becomes one case of rule 4. Its `noalias` stays on the address of the elements |
| RFC 0126 | Uses `swifttailcc` in place of `tailcc`, and ordinary calls of a function that contains `become` go to a small function in front of it |

## Alternatives

- **Keep it, and rely on inlining.** This costs nothing, and is right for all programs we have today.
  Large programs keep calls, and development builds keep all of them.
- **Three words, with the C convention.** This covers 96% of the results of three or four
  words counted above, and works the same with any LLVM convention. The values it leaves out are the ones
  that gained most: 256-bit numbers and digests.
- **More than four words.** On x86-64 only `x86_regcallcc` can, and it exists only there. With more
  results in registers, the caller has fewer left for its own values.
- **Results only.** Simpler, but the caller then writes each result to memory for the next call. See
  the measurements.
- **Choose for each function**, from its body or from its callers. LLVM does some of this itself
  for functions that it sees whole. In our own convention it would make callers depend on bodies.
- **An attribute on a function or type.** The programmer would have to know the target's registers.

## Prior art

- **Rust** does this up to two words. We compiled examples with Rust 1.101 on x86-64: `(u64, u64)` and
  `Option<u64>` come back in two registers, and three words or `[u64; 4]` go through memory. An
  argument of three words goes by address. Rust used to pass more small structs in registers and
  stopped, because LLVM then vectorized some functions less well
  ([issue 97540](https://github.com/rust-lang/rust/issues/97540)). Our `[u32; 8]` got faster on
  plain x86-64 and slower with AVX2, so the build must test more such functions.
  [A proposal of 2024](https://mcyoung.xyz/2024/04/17/calling-convention) argues for a faster
  convention in Rust.
- **Go** passes and returns values [in registers](https://tip.golang.org/src/cmd/compile/abi-internal)
  since 1.17: nine for integers on x86-64, for arguments and again for results. Structs are split
  into their fields. Arrays of more than one element go on the stack.
- **Swift** made its own convention for this reason. [Its design
  notes](https://fuchsia.googlesource.com/third_party/swift/+/refs/tags/autoclosure-dragon/docs/CallingConvention.rst)
  say that values of about three pointers are common and that C returns only two of them in
  registers. They suggest a limit of about 32 bytes and four values. `swiftcc` in LLVM is that
  convention.

## Unresolved questions

None. The owner took the recommended option of V1 to V4 on
[values-in-registers](../../issues/values-in-registers.md).

Order of the build, after PR 646:

1. One function that gives the words of a type, with tests for padding, enums whose variants differ,
   nested structs and arrays.
2. Results and arguments in the LLVM backend, with LLVM 19 and 23. The measurements above run again,
   along with the loops of `runtime-perf` and functions that take small arrays and should vectorize.
3. Copies of small values by the same words.
4. Cranelift, if it makes edit, compile and run faster in total.

Each step runs `cargo xtask diff-run --fuzz` against Lean, with types of zero to five words, and
`bench-backends` before and after. Function pointers, trait values, callbacks from C and the entry
of a program get a test at three, four and five words. `Option<u32>` in both variants tests rule 3.

One review by a separate agent has read the draft. It ran the LLVM table again with the same result.
It found that rule 3 as first written could lose the bytes that mean something, and that the first
draft contradicted RFC 0126 on functions that contain `become`. Both are fixed above. No person has reviewed it.
