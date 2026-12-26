# RFC 0167: Tiles, SIMD code as ordinary code for one lane

- **Status:** draft
- **Issue:** issues/tiles.md
- **Supersedes:** none

## Summary

A vector is an ordinary array. A `tile` block runs ordinary code once per lane, fills an array with the results, and
is refused if it can't become vector instructions:

```
let upper = tile [k < 32] {
    let c = text[i + k];
    if c >= 97 && c <= 122 { c - 32 } else { c }
};                                                            // [u8; 32]
```

What needs several lanes at once, such as "which lane matched first", is a function of `std::lanes`. A function that
lists `@Has(F)` is compiled for CPUs that have `F`, with the proof that asm code already uses.

The RFC adds one keyword, one attribute, one form of the core, two rules about generated code and a small library. It
adds one item to what is trusted: that the instructions chosen for a function of `std::lanes` do what its body does.
It changes no accepted decision. Nothing of it is implemented. A prototype of the code generation has run, and
"What was measured" says how far it went.

The owner decided the main points in the design thread on 2026-12-26. They are listed in
[tiles](../../issues/tiles.md), with those that are still open.

## Motivation

Vector instructions made loops over bytes up to 20 times faster in our kernels. There are three ways to get them
today, and each has a known problem.

- **The compiler finds them in plain loops.** It often does and sometimes doesn't, and nobody is told. The upper-case
  loop above took 112 ns for 4 KB in the prototype of a tile, and 2,304 ns as the same loop in plain C.
- **CPU intrinsics.** They are exact, and the kernel is written again for each CPU and width.
- **Vector types**, as in Rust's `std::simd` or C++26. `a + b` works on whole vectors, but an `if` becomes a mask and a
  `select`. Every operation needs a contract over whole vectors, and proofs carry a `forall` at every step.

Proverb has a problem of its own on top. A kernel that isn't proved correct can't be called from proved code. So the
form should keep proofs as short as those of the plain loop.

## Design

**A vector is an array.** `[u8; 32]` can be loaded, indexed, compared, passed to asm code and spoken of in proofs
today. RFC 0129 already passes such arrays in vector registers. A new type would need conversions at every edge and a
second set of contracts.

**A tile is a loop whose passes can't see each other.** The array that it fills has no name before the block ends, and
the body writes nothing outside. These two rules alone make the lanes independent (`tile.value`, `tile.body`).

**The body is checked once, for one `k`.** Bounds, overflow and the lane's own facts are those of scalar code. In the
example `c - 32` needs `32 <= c`, which the `if` gives. A lane states what the code after the block should know:

```
let next = tile [k < 32] -> (n: u8) gives(@(n <= part[k] + 1)) {
    if xs[i + k] == b { part[k] + 1 } else { part[k] }
};
// known here: forall |k: Nat| k < 32 ==> next[k] <= part[k] + 1
```

**The block looks like an asm block.** Both are a word that says which kind of code follows, brackets that introduce
the block's own names, and a body where only that kind of code may stand. Both use the variables around them without a
list, run on the spot, and are left only at their end.

**The rules say what is fast enough to promise.** A lane may read its own place, a neighbour's, a fixed pattern or a
small table, since each of these is a load, a shuffle or a table instruction. A read of an arbitrary place is an error
that names `lanes::gather`, because it costs one memory access per lane on most CPUs and the source should show it. A
read of a slice under a test that differs per lane is an error, because a vector load reads for all lanes and could
run past the end. These rules go by the source text, not by what an optimizer finds. So a program that is accepted
in one build is accepted in every build.

**Rules may be relaxed later.** Everything that they refuse is an error today. Loops inside a lane, for example, can
be allowed one day without changing a program.

**Two indexes.** `tile [i < 4, j < 8] { acc[i][j] + a[i][t] * b[t][j] }` is the inner step of a matrix multiply. The
last index runs along memory, and the rules on reads go by it. The loop over `t` stands outside the block.

**A tile may be larger than a register.** The compiler computes it in pieces. This matters because one LLVM vector for
a big tile is slow to compile and to run (see below).

**Functions for tiles carry `#[tile]`.** The attribute promises that the body follows the rules, and nothing more: it
is no new kind of function, and `open`, which shows a body to proofs, is something else. The error for a loop in such
a function is reported where the loop is, not in the packages that call it.

**CPU features go through `Has`.** `needs(@Has(Avx2))` gives a function the right to the wider instructions, and its
callers prove it with a test, once, outside the loop. The number of lanes can come from the feature:

```
fn find<F: Vectors<u8>>(xs: &[u8], b: u8) -> (r: usize) needs(@Has(F)) {
    ..
    let hit = tile [k < F::LANES] { xs[i + k] == b };         // 32 for Avx2, 16 for Baseline
```

or from a `const N`, where the author wants to tune it. A width that the CPU lacks is slower and still right.

**With asm code.** A tile gives an array, and an `asm` block takes one as an input and gives one back
(`asm.input`, `asm.block`). A kernel can have its hard part in asm code and the rest in tiles, under one contract.

**In the core** a tile is one statement. Its rule is the rule of a function body that yields once per lane, and what
it adds to the context is one `forall`. The Lean model gets the rule first, with a proof that the statement can be
replaced by the loop that fills the array element by element.

### What was measured

These numbers are from a scratch change to the LLVM backend, on one x86-64 machine with AVX2. It widens the body of an
ordinary function over 32 lanes. It has no parser, no type rules and no core form, and it checked only the reads. The
kernels were checked by the compiler, except that the functions standing in for blocks had no body.

| Question | Result |
|---|---|
| Seven kernels as lane code, against C intrinsics compiled by clang | Five within about 10%. Blending pixels was a third slower, and hex digits half slower |
| Hex, and five other kernels, with functions like those of `std::lanes` | All within about 10% |
| The matrix step above, 256 steps | 400 ns, C intrinsics 390 to 400, plain C 552 to 881 |
| ChaCha as 64 small tiles per pass, against the same code as loops that LLVM must find | About 6 times faster |
| Lines of the scratch change that widen a body | About 330 |
| One LLVM vector of 4,096 `u32` lanes, against pieces of 8, both from clang | 619 ms against 59 ms to compile, 4,027 ns against 1,760 ns to run |

A byte counter with 8-bit counters was proved in the form of lane code, with the meaning of the block assumed. Each
lane proves that its counter doesn't overflow.

## Rules

`tile.code` says how code is generated and refuses nothing, and `core.tile.syntax` lists forms of the core. Neither
has a rejected example.

| Rule | Examples |
|---|---|
| `syntax.tile` | `litmus-packages/tile/sum-of-two-arrays.accept.json`, `litmus-packages/tile/tile-as-a-name.reject.json`, `litmus-packages/tile/tile-in-logic.reject.json`, `litmus-packages/tile/matrix-step.accept.json`, `litmus-packages/tile/each-lane-gives.accept.json` |
| `tile.value` | `litmus-packages/tile/sum-of-two-arrays.accept.json`, `litmus-packages/tile/own-result.reject.json`, `litmus-packages/tile/running-sum-in-steps.accept.json`, `litmus-packages/tile/matrix-step.accept.json`, `litmus-packages/tile/rows-and-columns-swapped.reject.json` |
| `tile.index` | `litmus-packages/tile/sum-of-two-arrays.accept.json`, `litmus-packages/tile/length-of-a-parameter.accept.json`, `litmus-packages/tile/length-at-run-time.reject.json`, `litmus-packages/tile/larger-than-a-register.accept.json`, `litmus-packages/tile/width-from-the-feature.accept.json` |
| `tile.facts` | `litmus-packages/tile/each-lane-gives.accept.json`, `litmus-packages/tile/fact-not-given.reject.json`, `litmus-packages/tile/lane-breaks-its-promise.reject.json` |
| `tile.body` | `litmus-packages/tile/upper-case.accept.json`, `litmus-packages/tile/loop-in-a-lane.reject.json`, `litmus-packages/tile/write-outside.reject.json`, `litmus-packages/tile/return-from-a-lane.reject.json`, `litmus-packages/tile/divide-by-a-lane.reject.json`, `litmus-packages/tile/pair-as-a-lane.reject.json`, `litmus-packages/tile/loop-in-a-tile-function.reject.json` |
| `tile.read` | `litmus-packages/tile/running-sum-in-steps.accept.json`, `litmus-packages/tile/matrix-step.accept.json`, `litmus-packages/tile/upper-case.accept.json`, `litmus-packages/tile/neighbour.accept.json`, `litmus-packages/tile/every-fourth.accept.json`, `litmus-packages/tile/small-table.accept.json`, `litmus-packages/tile/transpose.accept.json`, `litmus-packages/tile/scattered-read.reject.json`, `litmus-packages/tile/field-of-each-element.reject.json`, `litmus-packages/tile/same-test-in-every-lane.accept.json` |
| `tile.reach` | `litmus-packages/tile/running-sum-in-steps.accept.json`, `litmus-packages/tile/upper-case.accept.json`, `litmus-packages/tile/same-test-in-every-lane.accept.json`, `litmus-packages/tile/read-past-the-end.reject.json` |
| `tile.fn` | `litmus-packages/tile/tile-function.accept.json`, `litmus-packages/tile/function-without-the-attribute.reject.json`, `litmus-packages/tile/loop-in-a-tile-function.reject.json`, `litmus-packages/tile/tile-function-that-takes-a-slice.reject.json`, `litmus-packages/tile/method-of-a-type-parameter.accept.json`, `litmus-packages/tile/implementation-without-the-attribute.reject.json` |
| `tile.code` | `litmus-packages/tile/larger-than-a-register.accept.json`, `litmus-packages/tile/function-for-a-feature.accept.json` |
| `fn.features` | `litmus-packages/tile/function-for-a-feature.accept.json`, `litmus-packages/tile/feature-not-tested.reject.json`, `litmus-packages/tile/width-from-the-feature.accept.json` |
| `lanes.type` | `litmus-packages/tile/pair-as-a-lane.reject.json`, `litmus-packages/tile/method-of-a-type-parameter.accept.json`, `litmus-packages/tile/generic-lanes.accept.json`, `litmus-packages/tile/lane-type-of-ones-own.reject.json` |
| `lanes.width` | `litmus-packages/tile/width-from-the-feature.accept.json`, `litmus-packages/tile/width-taken-for-granted.reject.json` |
| `lanes.fn` | `litmus-packages/tile/first-match.accept.json`, `litmus-packages/tile/last-is-not-first.reject.json`, `litmus-packages/tile/gather-out-of-bounds.reject.json` |
| `core.tile.syntax` | `litmus-packages/tile/sum-of-two-arrays.accept.json`, `litmus-packages/tile/matrix-step.accept.json` |
| `core.tile.check` | `litmus-packages/tile/sum-of-two-arrays.accept.json`, `litmus-packages/tile/each-lane-gives.accept.json`, `litmus-packages/tile/lane-breaks-its-promise.reject.json`, `litmus-packages/tile/write-outside.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | No new type. `Lane` and `Number` are sealed traits of `foundation`. Array lengths follow `types.arg.const` |
| Contracts, logic and proofs | `gives` of a lane becomes a `forall`. The body sees the facts around it. No new search |
| Ownership and permissions | A lane reads, and writes only its own locals. No permission is in reach, so it can't abort, allocate or wait |
| Erasure and runtime behavior | Proofs in a body erase as elsewhere. The order of lanes can't be seen |
| Modules, compilation and caching | `#[tile]` is part of a function's signature. Its body is not, so changing it re-checks no caller |
| C interoperability | None. An exported function may contain tiles |
| Diagnostics | Each form that `tile.body` leaves out is named in the error, with what to write instead |
| Asm code (RFC 0121) | Arrays go in and out. `Has` is shared. No tile stands in asm code, and no `asm` block in a tile |
| Constants (RFC 0138) | `F::LANES` is a constant of a trait used as a length. A tile is no constant expression |
| Closures (RFCs 0123, 0133) | A tile in a closure reads what the closure lists. A tile itself lists nothing |
| Calling convention (RFC 0129) | Unchanged, and it doesn't depend on features |
| Threads (RFC 0134) | A lane reads only what no other thread can change (`types.borrow.still`). Atomics have no lane type |
| Floats (RFC 0060) | A lane computes as `ops.float.exact` says. Sums add in a fixed order. Both wait for floats to be built |
| Conversions (RFC 0111, not accepted) | Regrouping lanes, `[u8; 32]` as `[u32; 8]`, needs its `transmute`. Nothing here depends on it |
| Trust model and Lean model | `trusted.lanes` joins the list. The core gains one statement, in the model first |

## Alternatives

- **A type `Simd<T, N>`, as in Rust and C++26.** `a + b` on whole vectors is short. But an `if` turns into masks, the
  type needs conversions to and from arrays, and each operation needs a contract over all lanes. The owner chose
  arrays.
- **Vector functions over arrays and no block.** No new syntax. In the trial, proofs were longer than with lane code,
  and every function was one more trusted contract.
- **A std function that takes a closure**, `lanes::each<32>([&xs, i] |k| ..)`. We proved one, with a hand-written
  struct for the closure. A closure's type says nothing of its result, so this needs closures with contracts first,
  and the rules about reads would become part of closure types. The owner prefers the shape of an asm block for now,
  and called the choice between the two sugar that can be settled later.
- **A warning in place of the errors.** Then a kernel gets slow when somebody edits it, as with plain loops.
- **`open fn` or a new qualifier, or no mark at all, for functions that a tile calls.** `open` promises more than is
  needed. Without a mark, editing a function's body could break callers in other packages.
- **The compiler makes one version per CPU and picks at start**, as Go's experiment does. It is shorter, and it hides
  the test, multiplies code and leaves no fact for asm code.
- **A desugaring to a loop, and no core form.** It needs no new core rule. But each block then costs a loop's proof,
  about 1.5 times the checking time of a function in our trial, and the backend would have to find the lanes again.
- **More than two indexes.** Nothing speaks against it but the lack of a kernel that needs one. It can be added.

## Prior art

- **ISPC** runs [scalar code once per lane](https://ispc.github.io/perfguide.html), and warns about gathers. A tile
  takes the idea, for one expression in place of a whole program, and makes the warnings errors.
- **Rust** has `std::simd` [on nightly only](https://doc.rust-lang.org/std/simd/). fearless_simd
  [proves CPU support with a token](https://linebender.org/blog/fearless-simd-0-7/), as `Has` does with an erased
  fact. How to write [several versions of a function](https://goals.rust-lang.org/2025h1/simd-multiversioning.html)
  is an open goal.
- **C++26** has `std::simd`, and [a critique](https://lucisqr.substack.com/p/c26-shipped-a-simd-library-nobody)
  names masks and unclear costs.
- **Go** tries [fixed types per CPU and a portable type](https://go.dev/blog/simd-experiment).
- **Triton and [CUDA Tile](https://docs.nvidia.com/cuda/archive/13.4.1/cuda-programming-guide/02-basics/writing-tile-kernels.html)**
  write GPU kernels as programs over tiles. We took the word from there.

## Unresolved questions

[tiles](../../issues/tiles.md) has the questions for the owner. This text takes the recommended answer in each:

1. Two indexes in a block, and tiles larger than a register.
2. `tile` is a keyword, as `asm` is.
3. The code after a tile knows only what `gives` states, also for a simple body.
4. The core gets a statement for a tile.
5. `Lane` and `Number` are sealed traits.

**Left for later:** vector code for whole loops with their remainder, operators on whole arrays, vector code in
development builds, AVX-512 and SVE in `for_cpu!`, loops in lanes, scatter, and a bound that asks a type parameter's
method for `#[tile]` where the trait doesn't.

**GPU kernels** are a separate RFC. A study for this one found that they fit: a launch can be a tile of tiles, where
each program returns its tile and so owns its output. It would add the launch, GPU memory and a second target, and
later loops in lanes, atomics and barriers. It needs no change to the rules here. No kernel has run on a GPU.

**Implementation**, each step a build PR after acceptance:

1. The core statement in the Lean model, with the proof against the loop and random tests, then in the Rust checker.
2. The block and `#[tile]` in the parser, the type checker and elaboration. Every backend compiles it as a loop.
3. Widening in the LLVM backend, with each form of `tile.body` tested against the plain loop on random inputs.
4. `std::lanes`, each function tested against its own body on random and edge inputs.
5. `fn.features`, `Vectors` and `for_cpu!`, after `Has` from RFC 0121 is built.
6. Uses in std: byte search, UTF-8, hex, base64 and checksums, each measured before and after.
