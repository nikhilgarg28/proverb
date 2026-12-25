# Which values travel in registers between Proverb functions

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0129, and its build
- **Rules:** `trust.abi.foreign`

## Question

[RFC 0129](../design/rfcs/0129-values-in-registers.md) passes and returns small structs, tuples, enums,
arrays and slices in registers. No program changes its meaning. A word is 8 bytes.

### V1. What is the largest value that travels in registers?

- **(a) Four words (recommended).** Covers 256-bit numbers and digests, which gained most: 6.7 to
  2.2 ns for a small call. Needs LLVM's `swiftcc` on x86-64.
- (b) Three words. Covers slices in an `Option` and most other results, and works with the C
  convention. Gains were 10 to 25% there.
- (c) Two words, as in Rust.

### V2. Do arguments travel this way too, or only results?

- **(a) Both (recommended).** With results alone, each result is written to memory again for the next
  call, and most of the gain is lost.
- (b) Results only. Rust limits arguments because some functions vectorized less well. We saw no such
  case, but tried only one function that vectorizes.

### V3. Do functions that `jump` use the same words?

- **(a) Yes (recommended).** RFC 0126 then uses `swifttailcc` in place of `tailcc`. LLVM refuses a
  jump with a result of four words under `tailcc` on x86-64.
- (b) No. Then a jump returns more than three words through memory, and a function that jumps needs
  a second form of its signature.

### V4. Do development builds change too?

- **(a) Later, if measurements show that edit, compile and run gets faster in total (recommended).**
- (b) Together with release builds, so that both have one convention from the start.
- (c) Never.

## Log

### 2026-12-25, project thread "Pass bigger values in registers"
The owner asked for a separate RFC on the calling convention of bigger values between Proverb
functions. Drafted with measurements from a throwaway change to the LLVM backend. The four choices
are open.
