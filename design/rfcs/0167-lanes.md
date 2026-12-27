# RFC 0167: Loops across lanes, SIMD code as an ordinary loop

- **Status:** draft
- **Issue:** issues/lanes.md
- **Supersedes:** none

## Summary

A vector is an ordinary array. `across lanes` after a `for` promises that no step sees what another writes, so all
steps can run at once in vector registers. A body that can't become vector instructions is an error. `pack` before a
`for` collects what every step gives:

```
#[lane]
fn upper(c: u8) -> u8 { if c >= 97 && c <= 122 { c - 32 } else { c } }

let up = pack for k in 0..32 across lanes { upper(text[i + k]) };       // [u8; 32]
for k in 0..text.len() across lanes { text[k] = upper(text[k]); }       // in place, any length
```

What needs several lanes at once, such as "which lane matched first", is a function of `std::lanes`. A function that
lists `@Has(F)` is compiled for CPUs that have `F`, with the proof that asm code already uses.

The RFC adds three contextual words, one attribute, one form of the core and a small library. It adds one item to
what is trusted: that the instructions chosen for a function of `std::lanes` do what its body does. It changes one
earlier decision: an array of `Copy` elements may stand in the head of a `for` (`ops.for.consume`, RFC 0092). The end
of the spec chapter lists every rule that it revises. Nothing of it is implemented. A prototype of the code generation
has run, and "What was measured" says how far it went.

The owner decided the main points in the design thread on 2026-12-26 and 2026-12-27. They are listed in
[lanes](../../issues/lanes.md).

## Motivation

Vector instructions made loops over bytes up to 20 times faster in our kernels. There are three ways to get them
today, and each has a known problem.

- **The compiler finds them in plain loops.** It often does and sometimes doesn't, and nobody is told. The upper-case
  loop above took 112 ns for 4 KB in the prototype of a lane body, and 2,304 ns as the same loop in plain C.
- **CPU intrinsics.** They are exact, and the kernel is written again for each CPU and width.
- **Vector types**, as in Rust's `std::simd` or C++26. `a + b` works on whole vectors, but an `if` becomes a mask and a
  `select`. Every operation needs a contract over whole vectors, and proofs carry a `forall` at every step.

Proverb has a problem of its own on top. A kernel that isn't proved correct can't be called from proved code. So the
form should keep proofs as short as those of the plain loop.

## Design

**Three words, three meanings.** Each can be used without the others, and each means the same wherever it stands:

| Part | What it promises or asks |
|---|---|
| `for k in 0..32` | Which steps there are. No limit on the body |
| `across lanes` | No step sees another's writes, and the body becomes vector code |
| `pack` | Every step gives a value or a proof. If it gives values, their number is known when the program is compiled |

Everything means what it means in a plain `for`, or it is an error. So taking `across lanes` away never changes a
result, and we can test the compiler by comparing the two. The plain loop may need more proofs, though: it forgets what
was known of an array that it writes, while a step across lanes knows that its own element is still untouched.

**`pack` is useful by itself.** `pack for k in 0..256 { slow_entry(k) }` builds an array without a first value for each
element, from any code. Today that takes a dummy array, which needs `Copy` elements, and a proof carried through the
loop for each fact about all elements.

**Values become arrays, proofs become a `forall`.** A step that gives a tuple gives one array for each part, since each
then fills whole registers. For one array of pairs, a step of a plain `pack for` gives a struct with two fields.

```
let (low, h) = pack for k in 0..32 across lanes { digit(xs[k]) };
// digit gives (r: u8, @(r < 16)), so h is a proof of `forall |j: Nat| j < 32 ==> low[j] < 16`
let h3 = h(3, _);                       // low[3] < 16
```

As anywhere, the search for proofs doesn't pick an element out of a `forall` by itself.

**A step changes its own element.** `a[i + k] = a[i + k].wrapping_add(b[k])` is one load, one addition and one store. No
two steps share an element, so the order can't show. A write under an `if` becomes a blend and a store in every lane.
A compiler for C or Rust may not do that by itself, because another thread might use an element that the program didn't
write. It needs masked stores, which AVX2 has only for numbers of 32 and 64 bits. Our `&mut` rules the other thread out.

Facts about new elements can speak of the old ones, through a value from before the loop:

```
let before = model!(xs);
let h = pack for k in 0..n across lanes { xs[k] = xs[k] ^ key; let e: @(xs[k] === before[k] ^ key) = _; e };
```

**Totals.** `total = total.wrapping_add(xs[k])` is allowed if the steps do nothing else with `total`, because the
order of such steps doesn't change the result. This holds for integers and not for floats.

**The body is checked once, for one `k`.** Bounds, overflow and the step's own facts are those of scalar code. In the
example `c - 32` needs `32 <= c`, which the `if` gives.

**The rules say what is fast enough to promise.** A lane may read its own place, a neighbour's, a fixed pattern or a
table of up to 64 entries. Each of these is a load or a few shuffles, but for unusual patterns over a big array,
which the build report lists. A read of an arbitrary place is an error that names `lanes::gather`, because it costs
one memory access per lane on most CPUs and the source should show it. These rules go by the source text, not by what
an optimizer finds. So a program that is accepted in one build is accepted in every build.

**Reads under an `if`.** A vector load reads for all lanes, also those whose `if` was false, and could run past the end.
So the index must be in bounds in every lane without help from the `if` (`lanes.reach`). Such a read stands before the
test in the core, with its proof, and the backend widens no read that stands in a branch (`lanes.code`).

**Loops of any length.** `for k in 0..n across lanes` with an `n` that only the running program knows is cut into pieces
of a register, and the plain body does the rest. Rust's and C++'s vector types leave both to the programmer.

**Two dimensions are nested loops.** This is the inner step of a matrix multiply, with one register for each row:

```
pack for i in 0..4 { pack for j in 0..8 across lanes { acc[i][j].wrapping_add(a[i][t].wrapping_mul(b[t][j])) } }
```

**Functions for lanes carry `#[lane]`.** The attribute promises that the body follows the rules, and nothing more: it
is no new kind of function, and `open`, which shows a body to proofs, is something else. The error for a loop in such
a function is reported where the loop is, not in the packages that call it.

**CPU features go through `Has`.** `needs(@Has(Avx2))` gives a function the right to the wider instructions, and its
callers prove it with a test, once, outside the loop (RFCs 0121 and 0171). As with asm code, nothing but the test
proves it, and code that every CPU of the architecture can run needs no proof. To write a kernel once for both, each
width says what it needs, `@Has(Avx2)` for `Avx2` and `()` for `Baseline`. It also says how many lanes it has:

```
fn find<F: Vectors<u8>>(xs: &[u8], b: u8) -> usize needs(F::Needs) {
    ..
    let hit = pack for k in 0..F::LANES across lanes { xs[i + k] == b };     // 32 for Avx2, 16 for Baseline
```

or from a `const N`, where the author wants to tune it. A width that the CPU lacks is slower and still right.

**Operators on arrays.** `a * b + c` on three arrays works through std's traits, each written with a loop across
lanes. `+` needs a proof that no lane overflows. That is a `forall`, which `_` finds only if it is already known in
this form, so most code will say `a.wrapping_add(b)` or use a loop. For big arrays one loop is faster, since each
operator makes a whole array first.

**With asm code.** A loop gives an array, and an `asm` block takes one as an input and gives one back
(`asm.input`, `asm.block`). A kernel can have its hard part in asm code and the rest in loops, under one contract.
Instructions that no loop is recognized as, such as those for AES and CRC, are reached this way. For that the list of
instructions in `foundation::arch` has to become complete, which is a project of its own.

**`across` is ready for more than lanes.** The rule about writes doesn't depend on who runs the steps. A thread pool
can follow `across` one day, also one that a user wrote ([parallel loops](../../issues/parallel-loops.md)). `lanes`
is a word that the language knows, because it changes how the body is compiled. Until then anything else there is an
error.

**In the core** a packed loop, or one across lanes, is one statement. Its rule is the rule of a function body that
yields once per step, and what it adds to the context is one `forall` for each fact. The Lean model gets the rule
first, with a proof that the statement can be replaced by the plain loop.

### What was measured

The first table is from a scratch change to the LLVM backend, on one x86-64 machine with AVX2. It widens the body of
an ordinary function over 32 lanes. It has no parser, no type rules and no core form, and it checked only the reads. The
kernels were checked by the compiler, except that the functions standing in for loops had no body.

| Question | Result |
|---|---|
| Seven kernels as lane code, against C intrinsics compiled by clang | Five within about 10%. Blending pixels was a third slower, and hex digits half slower |
| Hex, and five other kernels, with functions like those of `std::lanes` | All within about 10% |
| ChaCha as 64 small bodies per pass, against the same code as loops that LLVM must find | About 6 times faster |
| Lines of the scratch change that widen a body | About 330 |

A byte counter with 8-bit counters was proved in the form of lane code, with the meaning of the loop assumed. Each
lane proves that its counter doesn't overflow.

The second table is from C code that has the shape our compiler would emit, on the same machine. No Proverb program
was involved.

| Question | Result |
|---|---|
| The matrix step above, 256 steps: nested loops against hand-written registers | 376 ns and 377 ns |
| Sum of 4,096 `u32`: one at a time, one register, four registers | 1,223 ns, 143 ns, 80 ns |
| `a * b + c` over 4,096 `u32`: an operator at a time, one loop | 1,145 ns, 566 ns |
| A write under an `if` in a plain loop over bytes, clang 18 and GCC 13 | No vector stores from either. For `u32` and a run-time length, both use masked stores |
| One LLVM vector of 4,096 `u32` lanes, against pieces of 8 | 619 ms against 59 ms to compile, 4,027 ns against 1,760 ns to run |

We also counted the vector intrinsics in 35 Rust crates, 27,365 uses, and sorted them by name. About 95% are
operations that a lane body has: 59% work lane by lane, 32% are fixed shuffles and 5% look something up. Regrouping
lanes, such as `u8` as `u32`, is 3% and waits for RFC 0111. `std::lanes` covers about 1%, and 0.3% need asm code. No
crate was rewritten.

## Rules

`lanes.code` says how code is generated and refuses nothing, and `core.pack.syntax` lists forms of the core. Neither
has a rejected example.

| Rule | Examples |
|---|---|
| `syntax.pack` | `litmus-packages/lanes/sum-of-two-arrays.accept.json`, `litmus-packages/lanes/words-as-names.accept.json`, `litmus-packages/lanes/pack-in-logic.reject.json`, `litmus-packages/lanes/across-a-pool.reject.json`, `litmus-packages/lanes/pack-with-gives.reject.json` |
| `ops.for.array` | `litmus-packages/lanes/over-an-array.accept.json`, `litmus-packages/lanes/over-an-array-of-vectors.reject.json`, `litmus-packages/lanes/array-that-changes.accept.json`, `litmus-packages/lanes/map-an-array.accept.json`, `litmus-packages/lanes/table-over-an-array.reject.json` |
| `pack.steps` | `litmus-packages/lanes/sum-of-two-arrays.accept.json`, `litmus-packages/lanes/map-an-array.accept.json`, `litmus-packages/lanes/length-of-a-parameter.accept.json`, `litmus-packages/lanes/from-five-to-sixteen.accept.json`, `litmus-packages/lanes/length-at-run-time.reject.json`, `litmus-packages/lanes/upper-in-place.accept.json`, `litmus-packages/lanes/larger-than-a-register.accept.json`, `litmus-packages/lanes/width-from-the-feature.accept.json`, `litmus-packages/lanes/head-with-structs.reject.json` |
| `pack.value` | `litmus-packages/lanes/sum-of-two-arrays.accept.json`, `litmus-packages/lanes/map-an-array.accept.json`, `litmus-packages/lanes/from-five-to-sixteen.accept.json`, `litmus-packages/lanes/pack-nothing.reject.json`, `litmus-packages/lanes/two-arrays.accept.json`, `litmus-packages/lanes/one-array-of-pairs.reject.json`, `litmus-packages/lanes/proof-of-each-lane.accept.json`, `litmus-packages/lanes/fact-not-given.reject.json`, `litmus-packages/lanes/step-breaks-its-promise.reject.json`, `litmus-packages/lanes/fact-about-the-loop-before.accept.json`, `litmus-packages/lanes/fact-that-no-longer-holds.reject.json`, `litmus-packages/lanes/fact-about-a-local.reject.json`, `litmus-packages/lanes/counter-of-the-loop-outside.accept.json`, `litmus-packages/lanes/matrix-step.accept.json`, `litmus-packages/lanes/fact-about-every-element.accept.json`, `litmus-packages/lanes/first-match.accept.json` |
| `pack.body` | `litmus-packages/lanes/table-from-any-code.accept.json`, `litmus-packages/lanes/break-in-pack.reject.json`, `litmus-packages/lanes/matrix-step.accept.json` |
| `across.apart` | `litmus-packages/lanes/sum-of-two-arrays.accept.json`, `litmus-packages/lanes/running-sum-in-steps.accept.json`, `litmus-packages/lanes/last-seen.reject.json` |
| `across.own` | `litmus-packages/lanes/fact-about-the-loop-before.accept.json`, `litmus-packages/lanes/upper-in-place.accept.json`, `litmus-packages/lanes/fact-about-every-element.accept.json`, `litmus-packages/lanes/diagonal.reject.json`, `litmus-packages/lanes/neighbour-that-changes.reject.json`, `litmus-packages/lanes/scattered-write.reject.json`, `litmus-packages/lanes/index-and-its-number.reject.json`, `litmus-packages/lanes/two-rows.accept.json`, `litmus-packages/lanes/element-that-may-be-missing.reject.json` |
| `across.total` | `litmus-packages/lanes/wrapping-total.accept.json`, `litmus-packages/lanes/total-that-is-read.reject.json`, `litmus-packages/lanes/total-that-saturates.reject.json` |
| `lanes.body` | `litmus-packages/lanes/counter-of-the-loop-outside.accept.json`, `litmus-packages/lanes/upper-case.accept.json`, `litmus-packages/lanes/eight-rounds.accept.json`, `litmus-packages/lanes/loops-of-different-length.reject.json`, `litmus-packages/lanes/return-from-a-lane.reject.json`, `litmus-packages/lanes/divide-by-a-lane.reject.json`, `litmus-packages/lanes/struct-in-a-lane.accept.json`, `litmus-packages/lanes/struct-from-a-lane.reject.json`, `litmus-packages/lanes/loop-in-a-lane-function.reject.json` |
| `lanes.read` | `litmus-packages/lanes/matrix-step.accept.json`, `litmus-packages/lanes/running-sum-in-steps.accept.json`, `litmus-packages/lanes/upper-case.accept.json`, `litmus-packages/lanes/neighbour.accept.json`, `litmus-packages/lanes/every-fourth.accept.json`, `litmus-packages/lanes/table-of-64.accept.json`, `litmus-packages/lanes/table-of-256.reject.json`, `litmus-packages/lanes/table-over-an-array.reject.json`, `litmus-packages/lanes/array-of-structs.reject.json`, `litmus-packages/lanes/scattered-read.reject.json`, `litmus-packages/lanes/field-of-each-element.reject.json`, `litmus-packages/lanes/same-test-in-every-lane.accept.json` |
| `lanes.reach` | `litmus-packages/lanes/running-sum-in-steps.accept.json`, `litmus-packages/lanes/upper-case.accept.json`, `litmus-packages/lanes/same-test-in-every-lane.accept.json`, `litmus-packages/lanes/read-under-an-if.accept.json`, `litmus-packages/lanes/read-past-the-end.reject.json`, `litmus-packages/lanes/read-before-the-start.reject.json`, `litmus-packages/lanes/inner-loop-under-a-test.reject.json` |
| `lanes.mark` | `litmus-packages/lanes/proof-of-each-lane.accept.json`, `litmus-packages/lanes/struct-in-a-lane.accept.json`, `litmus-packages/lanes/lane-function.accept.json`, `litmus-packages/lanes/early-return.accept.json`, `litmus-packages/lanes/function-without-the-attribute.reject.json`, `litmus-packages/lanes/loop-in-a-lane-function.reject.json`, `litmus-packages/lanes/lane-function-that-takes-a-slice.reject.json`, `litmus-packages/lanes/method-of-a-type-parameter.accept.json`, `litmus-packages/lanes/implementation-without-the-attribute.reject.json` |
| `lanes.code` | `litmus-packages/lanes/upper-in-place.accept.json`, `litmus-packages/lanes/larger-than-a-register.accept.json`, `litmus-packages/lanes/function-for-a-feature.accept.json` |
| `fn.features` | `litmus-packages/lanes/function-for-a-feature.accept.json`, `litmus-packages/lanes/feature-not-tested.reject.json`, `litmus-packages/lanes/width-from-the-feature.accept.json`, `litmus-packages/lanes/baseline-needs-no-proof.accept.json`, `litmus-packages/lanes/width-without-its-proof.reject.json` |
| `lanes.type` | `litmus-packages/lanes/struct-from-a-lane.reject.json`, `litmus-packages/lanes/array-of-structs.reject.json`, `litmus-packages/lanes/method-of-a-type-parameter.accept.json`, `litmus-packages/lanes/generic-lanes.accept.json`, `litmus-packages/lanes/lane-type-of-ones-own.reject.json`, `litmus-packages/lanes/head-with-structs.reject.json` |
| `lanes.width` | `litmus-packages/lanes/width-from-the-feature.accept.json`, `litmus-packages/lanes/width-taken-for-granted.reject.json`, `litmus-packages/lanes/baseline-needs-no-proof.accept.json`, `litmus-packages/lanes/width-without-its-proof.reject.json`, `litmus-packages/lanes/two-element-types.accept.json` |
| `lanes.fn` | `litmus-packages/lanes/first-match.accept.json`, `litmus-packages/lanes/last-has-matched.accept.json`, `litmus-packages/lanes/gather-out-of-bounds.reject.json`, `litmus-packages/lanes/operators-on-arrays.accept.json` |
| `lanes.ops` | `litmus-packages/lanes/operators-on-arrays.accept.json`, `litmus-packages/lanes/sum-that-may-overflow.reject.json`, `litmus-packages/lanes/array-times-a-number.reject.json` |
| `core.pack.syntax` | `litmus-packages/lanes/sum-of-two-arrays.accept.json`, `litmus-packages/lanes/two-arrays.accept.json`, `litmus-packages/lanes/table-from-any-code.accept.json`, `litmus-packages/lanes/matrix-step.accept.json`, `litmus-packages/lanes/wrapping-total.accept.json` |
| `core.pack.check` | `litmus-packages/lanes/sum-of-two-arrays.accept.json`, `litmus-packages/lanes/proof-of-each-lane.accept.json`, `litmus-packages/lanes/step-breaks-its-promise.reject.json`, `litmus-packages/lanes/fact-that-no-longer-holds.reject.json`, `litmus-packages/lanes/table-from-any-code.accept.json`, `litmus-packages/lanes/last-seen.reject.json`, `litmus-packages/lanes/upper-in-place.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | No new type. `Lane`, `Number` and `Bits` are sealed traits of `foundation`. Array lengths follow `types.arg.const` |
| Contracts, logic and proofs | A proof that each step gives becomes a `forall`. The body sees the facts around it. No new search |
| Ownership and permissions | A lane changes its own locals, its own elements and totals. No permission is in reach, so it can't abort, allocate or wait |
| Erasure and runtime behavior | Proofs in a body erase as elsewhere. The order of lanes can't be seen |
| Modules, compilation and caching | `#[lane]` is part of a function's signature. Its body is not, so changing it re-checks no caller |
| C interoperability | None. An exported function may contain such loops |
| Diagnostics | Each form that `lanes.body` leaves out is named in the error, with what to write instead |
| Loops (RFCs 0040, 0041, 0155) | A plain `for` is unchanged, but for arrays of `Copy` elements as its head |
| Asm code (RFC 0121) | Arrays go in and out. `Has` is shared. No such loop stands in asm code, and no `asm` block in a lane |
| Constants (RFC 0138) | `F::LANES` is a constant of a trait used as a length. A packed loop is no constant expression |
| Closures (RFCs 0123, 0133) | A loop in a closure uses what the closure lists. The loop itself lists nothing |
| Calling convention (RFC 0129) | Unchanged, and it doesn't depend on features |
| Threads (RFC 0134) | A lane reads only what no other thread can change (`types.borrow.still`). Atomics have no lane type |
| Floats (RFC 0060) | A lane computes as `ops.float.exact` says. Sums add in a fixed order. Both wait for floats to be built |
| Conversions (RFC 0111) | Regrouping lanes, `[u8; 32]` as `[u32; 8]`, needs its `transmute`. Nothing here depends on it |
| Trust model and Lean model | `trusted.lanes` joins the list. The core gains one statement, in the model first |

## Alternatives

- **A type `Simd<T, N>`, as in Rust and C++26.** An `if` turns into masks, the type needs conversions to and from
  arrays, and each operation needs a contract over all lanes. In Rust an `if` on two vectors even compiles and compares
  them as wholes. The owner chose arrays. A library can still offer such a type on top.
- **A block of its own**, such as `tile [k < 32] { .. }`, `vectorize<32> |k| { .. }`, `warp k of 32 { .. }` or
  `pack lanes<32> as k { .. }`. Each repeats what a `for` has already, and mixes collecting with running at once. The
  owner went through these on the way to this form.
- **`lanes<32>` as the thing that a `for` goes over.** It hides a rule about the body in what looks like an iterator.
- **A std function that takes a closure**, like Rust's `array::from_fn`. A closure's type says nothing of its result, so
  facts about the elements would be lost, and the rules about reads would become part of closure types.
- **A warning in place of the errors.** Then a kernel gets slow when somebody edits it, as with plain loops.
- **No mark on functions that lanes call, or a list of allowed ones.** Without a mark, editing a function's body could
  break callers in other packages. With a list, users couldn't write helpers.
- **The compiler makes one version per CPU and picks at start**, as Go's experiment does. It is shorter, and it hides
  the test, multiplies code and leaves no fact for asm code.
- **A trusted `has_baseline()` for the version that every CPU can run**, so that every kernel lists `@Has(F)`. It would
  be the one `Has` that no test proves, and it isn't needed: each width can say what it needs.
- **A desugaring to a loop, and no core form.** It needs no new core rule. But each use then costs a loop's proof, about
  1.5 times the checking time of a function in our trial, and the backend would have to find the lanes again.
- **One array of tuples from a step that gives a tuple.** Its fields would be interleaved in memory, which costs
  shuffles, and most uses want one array each.

## Prior art

- **ISPC** runs [scalar code once per lane](https://ispc.github.io/perfguide.html), and warns about gathers. A loop
  across lanes takes the idea, for one loop in place of a whole program, and makes the warnings errors.
- **OpenMP** marks loops with `omp simd` and functions with `omp declare simd`. There the programmer promises that the
  steps are independent. Here the compiler checks it.
- **Rust** has `std::simd` [on nightly only](https://doc.rust-lang.org/std/simd/). fearless_simd
  [proves CPU support with a token](https://linebender.org/blog/fearless-simd-0-7/), as `Has` does with an erased
  fact. How to write [several versions of a function](https://goals.rust-lang.org/2025h1/simd-multiversioning.html)
  is an open goal.
- **C++26** has `std::simd`, and [a critique](https://lucisqr.substack.com/p/c26-shipped-a-simd-library-nobody)
  names masks and unclear costs.
- **Go** tries [fixed types per CPU and a portable type](https://go.dev/blog/simd-experiment).
- **Rayon** runs the steps of an iterator on several threads. The types of its closures keep a step from writing
  shared variables, as `across.apart` does here.

## Unresolved questions

None for the owner. On 2026-12-27 they answered the six questions of [lanes](../../issues/lanes.md), and this text
says what they chose:

1. Nothing is known of a total after the loop, at first.
2. `return` and `?` cannot leave a packed loop, at first, also without `across`.
3. The core gets a statement for these loops, with a proof in Lean.
4. `Lane`, `Number` and `Bits` are sealed traits.
5. An array of `Copy` elements may stand in the head of any `for`.
6. CPU features are proved as asm code proves them. Code for every CPU needs no proof.

Three points are for the build:

- `type Needs = @Has(Avx2);` needs an associated type that is a proof type, which the compiler of today cannot take. A
  program with an empty struct in place of the proof is accepted, and refused where the proof is missing.
- The operator traits state their result with the logic's `+` on the models, which arrays don't have yet.
- The loop outside needs groups of a fixed size, for which `chunks_exact(32)` proves too little today.

**Left for later:** `break` out of a loop across lanes, as a search; arrays of structs from lanes; writes at places
that a proof keeps apart; other things after `across`; a bound that asks a type parameter's method for `#[lane]` where
the trait doesn't; vector code in development builds; AVX-512 and SVE in `for_cpu!`.

**GPU kernels** are a separate RFC. A study for this one found that they fit: a launch can be a packed loop whose steps
are programs, where each gives its part of the output and so owns it. That would add the launch, GPU memory and a
second target, and later loops that end at different times, atomics and barriers. No kernel has run on a GPU.

**Implementation**, each step a build PR after acceptance:

1. The core statement in the Lean model, with the proof against the loop and random tests, then in the Rust checker.
2. `pack`, `across lanes` and `#[lane]` in the parser, the type checker and elaboration. Every backend compiles them
   as plain loops.
3. Widening in the LLVM backend, with each form of `lanes.body` tested against the plain loop on random inputs.
4. `std::lanes` and the operators on arrays, each function tested against its own body on random and edge inputs.
5. `fn.features`, `Width`, `Vectors` and `for_cpu!`, after `Has` from RFC 0121 is built.
6. Uses in std: byte search, UTF-8, hex, base64 and checksums, each measured before and after.
