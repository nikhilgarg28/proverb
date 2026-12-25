# RFC 0129: small values travel in registers between Proverb functions

- **Status:** draft
- **Issue:** issues/values-in-registers.md
- **Supersedes:** none

## Summary

When one Proverb function calls another, a struct, tuple, enum, array or slice of up to 32 bytes
travels in registers, both as an argument and as a result. Today each one is written to memory, and
its address is passed.

There is no new syntax, and no program changes its meaning or its proofs. `trust.abi.foreign`
already says that ordinary functions have an implementation-defined calling convention, so no rule
changes either. Performance work needs no RFC by the [RFC process](README.md). The owner asked for
one here, because the convention affects several builds in progress. Accepting it authorizes the
build. Four choices are open, on [values-in-registers](../../issues/values-in-registers.md).

Nothing is built. The measurements come from a throwaway change to the LLVM backend.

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

A word is 8 bytes on a 64-bit target.

1. A value of at most **four words** is passed and returned as its words. A larger one goes by
   address, as today.
2. A word that holds exactly one number or pointer has that type, in every variant of an enum. Any
   other word is an integer. So `(u32, u32)` is one integer, and `Option<u64>` is a tag and a number.
   A pointer stays a pointer, and LLVM keeps knowing what it points to.
3. A word may contain bytes that mean nothing: padding, or the payload of a variant that the value
   does not have. The backend tells LLVM that a word is fully defined only where all of it is.
4. A borrowed argument, `&x` or `&mut x`, stays an address, since a program may ask for that address.
   A borrowed slice is the address of its elements and its length, as in PR 646.
5. A zero-sized value takes nothing, as today.
6. When the registers for arguments run out, the remaining words go on the stack.

Which way a value travels follows from its type and layout alone. It does not depend on the body of
the function, on who calls it, or on how many registers are left. So a function pointer and a method
of a trait value use the same convention without an adapter, and a change to a body never
recompiles a caller for this reason. Callers depend on the layout already today, because they
reserve the space.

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

### Together with `jump` (RFC 0126)

RFC 0126 gives functions that jump, or are jumped to, the convention `tailcc`. On x86-64 LLVM
refuses such a jump if the result has four words, because it would need memory. With `swifttailcc`,
LLVM accepts it on both targets, and the words are the same as in this RFC. We propose that RFC 0126
uses `swifttailcc`. We checked that LLVM compiles such a jump, and did not run one.

### Copies

The backend copies a value of several fields as bytes. PR 646's thread found that LLVM then
sometimes cuts a pointer into two halves, which made seven of 46 loops 15 to 184 times slower when
inlining ran first. The words of rule 2 are what such a copy should move for a value of at most four
words. The build uses one function for both, so that calls and copies agree.

### The other backends

- **Cranelift**, which makes development builds, passes by address as well. Its convention `tail`
  returns up to eight words in registers on x86-64. All calls remain in a development build, so the
  gain may be larger there. We have not measured it, neither for running nor for compiling.
- **The C backend** passes structs by value, and the C compiler decides. It stays as it is.

## Measurements

One x86-64 machine with LLVM 23 at `-O3`. Each program calls one small function 200 or 400 million
times, and that function was kept from being inlined. Times are nanoseconds per round of the loop,
the best of three to five runs. The machine was shared, and the same program varied by up to 20%
between runs, so small differences mean nothing.

| What is passed | Today | Results in registers | Arguments too |
|---|---|---|---|
| Two `Fe` in, one out | 6.7 | 5.7 | 2.2 |
| Three `Fe` in, one out | 6.5 | 5.6 | 3.6 |
| Two `[u32; 8]` in, one out | 3.6 | 2.1 | 1.5 |
| One `Fe` in, one out, read from an array and written back | 6.5 | 0.9 | 1.1 |
| A struct of 24 bytes in and out | 1.0 | 0.8 | 0.8 |
| An enum of 24 bytes out | 1.2 | 1.0 | 1.2 |
| An enum of 16 bytes out | 1.5 | 1.4 | 1.3 |
| `(u64, u64)` out | 0.65 | 0.53 | 0.53 |

- **Large gains are at four words.** Part of the time today is a stall: the callee writes the result
  in pieces of one size, and the caller reads it back in larger ones, which the processor cannot
  serve from its store buffer.
- **Up to three words the gain is small**, 10 to 25%, and the enum of 24 bytes shows none once
  arguments change too.
- **These are calls that do almost nothing else.** In a whole program the gain is far smaller. Go
  reports [about 5%](https://go.dev/doc/go1.17) from its change, which replaced a convention that
  used no registers at all.
- **Passing by address when registers run out was worse** in the case with three `Fe`: 5.5 ns
  instead of 3.6. Hence rule 6.
- The 56 programs gave the same results as before. Their code grew by 1.2%, although no
  call was left in them. We have not found out why.
- For one small program, the time in LLVM's optimizer went from 4.3 to 3.2 ms. That is too little to
  say anything about compile time.

## Rules

None: process only. The existing rule `trust.abi.foreign` leaves the convention of ordinary functions
to the implementation, and `trust.abi` fixes that of extern functions. Neither changes.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. The convention is not part of a type and cannot be named |
| Contracts, logic and proofs | None |
| Ownership and permissions | None. `&` and `&mut` still pass an address |
| Erasure and runtime behavior | Same results. Erasure and the runtime IR stay as they are; the change is in `backend_llvm/src/abi.rs` and `lower.rs` |
| Modules, compilation and caching | A caller depends on the signature and the layouts of its types, as today. Objects built before and after the change cannot be linked together, so the cache key gets a new version |
| C interoperability | None. The small functions between C and Proverb convert, as today |
| Diagnostics | None |
| Trust model and Lean model | No new entry. `trusted.backend` covers how calls are made. Lean's model ends at the erased program |
| PR 646 | A borrowed slice becomes one case of rule 4. Its `noalias` stays on the address of the elements |
| RFC 0126 | Should use `swifttailcc` in place of `tailcc` |

## Alternatives

- **Keep it, and rely on inlining.** This costs nothing, and is right for all programs we have today.
  Large programs keep calls, and development builds keep all of them.
- **Three words, with the C convention.** This covers 96% of the results of three or four
  words counted above, and works the same with any LLVM convention. The values it leaves out are the ones
  that gained most: 256-bit numbers and digests.
- **More than four words.** On x86-64 only `x86_regcallcc` can, and it exists only there. With more
  results in registers, the caller has fewer left for its own values.
- **Results only.** Simpler, but the caller then writes each result to memory for the next call. Two
  `Fe` in and one out went from 6.7 to 5.7 ns, instead of to 2.2.
- **Choose for each function**, from its body or from its callers. LLVM does some of this itself
  for functions that it sees whole. In our own convention it would make callers depend on bodies.
- **An attribute on a function or type.** The programmer would have to know the target's registers.

## Prior art

- **Rust** does this up to two words. We compiled examples with Rust 1.101 on x86-64: `(u64, u64)` and
  `Option<u64>` come back in two registers, and three words or `[u64; 4]` go through memory. An
  argument of three words goes by address. Rust used to pass more small structs in registers and
  stopped, because LLVM then vectorized some functions less well
  ([issue 97540](https://github.com/rust-lang/rust/issues/97540)). In our one test of this kind,
  `[u32; 8]`, registers were faster. A build must test more of them.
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

The choices V1 to V4 are on [values-in-registers](../../issues/values-in-registers.md), and block
acceptance.

Order of the build, if it is accepted, after PR 646:

1. One function that gives the words of a type, with tests for padding, enums whose variants differ,
   nested structs and arrays.
2. Results and arguments in the LLVM backend, with LLVM 19 and 23. The measurements above run again,
   along with the loops of `runtime-perf` and functions that take small arrays and should vectorize.
3. Copies of small values by the same words.
4. Cranelift, if it makes edit, compile and run faster in total.

Each step runs `cargo xtask diff-run --fuzz` against Lean, with types of zero to five words, and
`bench-backends` before and after. Function pointers, trait values and callbacks from C get a test
at three, four and five words.
