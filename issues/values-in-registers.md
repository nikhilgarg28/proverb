# Which values travel in registers between Proverb functions

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0129 with option (a) of V1 to V5 (PR #687)
- **Blocks:** the build of RFC 0129
- **Rules:** `trust.abi.foreign`

## Question

[RFC 0129](../design/rfcs/0129-values-in-registers.md) passes and returns small structs, tuples, enums,
arrays and slices in registers. No program changes its meaning. A word is 8 bytes.

### V1. What is the largest value that travels in registers?

- **(a) Four words (recommended).** Covers 256-bit numbers and digests. A small call with two of them
  went from 6.2 to 2.1 ns. Such values are rare: in this compiler's own checker, 96 calls return four
  words through memory and 2,238 return three. Needs LLVM's `swiftcc` on x86-64.
- (b) Three words. Covers a slice in an `Option` and most other results, and works with the C
  convention. Gains there were 10 to 25%.
- (c) Two words, as in Rust.

### V2. Do arguments travel this way too, or only results?

- **(a) Both (recommended).** With results alone, a result that is the next call's argument is
  written to memory again. A call with two 32-byte arguments then loses most of the gain.
- (b) Results only. Rust limits arguments because some functions vectorized less well. We saw one such
  case: adding two `[u32; 8]` with AVX2 got 6% slower with words. We did not measure results
  alone for it.

### V3. How are functions that `jump` called?

- **(a) Jumps use `swifttailcc` with the same words, and ordinary calls go to a small function in
  front (recommended).** Adding a `jump` to a body then recompiles no caller. An ordinary call of such
  a function costs one more call, unless LLVM inlines it.
- (b) Every function uses `swifttailcc`. One convention and no second entry, but most calls in our
  measurements took 0.1 to 0.2 ns longer than with `swiftcc`.
- (c) As RFC 0126 has it, with `tailcc`. On x86-64 LLVM refuses a jump with a result of four words, so
  such results go through memory in these functions.

### V4. Do development builds with Cranelift change too?

The LLVM backend changes in both its profiles.

- **(a) Later, if measurements show that edit, compile and run gets faster in total (recommended).**
- (b) Together with LLVM, so that all builds pass values alike from the start.
- (c) Never.

### V5. How do arrays of small numbers travel?

Asked after the first measurements of the build. The numbers are in the RFC, under "Arrays of small
numbers".

- **(a) In vector registers (recommended)**, for `u8`, `u16` and `u32` arrays of 9 to 32 bytes. Four to
  six times faster than today if a function works on the whole array, and up to five times slower in
  a test that touched only two bytes.
- (b) `u8` and `u16` arrays over 8 bytes stay in memory, as today.
- (c) In integer registers like other values. Computing on all bytes is up to three times slower
  than today.

## Log

### 2026-12-25, project thread "Pass bigger values in registers"
The owner asked for a separate RFC on the calling convention of bigger values between Proverb
functions. Drafted with measurements from a throwaway change to the LLVM backend. The four choices
were open.

### 2026-12-25 04:16Z, same thread
The owner accepted the RFC on a decision card, with the recommended option (a) of each choice.

### 2026-12-25 05:26Z, same thread
The owner chose V5 (a), vector registers, on a decision card. RFC 0129 had not landed, so it states
the choice directly.
