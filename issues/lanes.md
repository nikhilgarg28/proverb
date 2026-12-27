# Loops across lanes

- **Kind:** decision
- **Status:** open
- **Blocks:** SIMD code in std, such as byte search, UTF-8 and checksums; the design of GPU kernels
- **Rules:** `syntax.pack`, `ops.for.array`, `pack.steps`, `pack.value`, `pack.body`, `across.apart`, `across.own`,
  `across.total`, `lanes.body`, `lanes.read`, `lanes.reach`, `lanes.mark`, `lanes.code`, `fn.features`, `lanes.type`,
  `lanes.width`, `lanes.fn`, `lanes.ops`, `core.pack.syntax`, `core.pack.check`

## Question

How does a program use the vector instructions of a CPU, and still prove what it does? [RFC
0167](../design/rfcs/0167-lanes.md) proposes `pack for k in 0..32 across lanes { .. }`. In the discussion of 2026-12-26
and 2026-12-27 the owner chose these:

- a vector is an ordinary array, and there is no vector type;
- `pack` collects what the steps give, with lanes or without: values become arrays, one for each part of a tuple, and
  proofs become a `forall`. A loop without `pack` changes its own elements in place;
- `across` says that no step sees another's writes, and `lanes` is what runs the steps. The word leaves room for thread
  pools ([parallel-loops](parallel-loops.md));
- code that can't become vector instructions is an error. Code that a CPU is only slow at is accepted, and a build can
  list it;
- a loop across lanes may have any length, and two dimensions are nested loops;
- a slice is read under an `if` only if the index is in bounds in every lane without help from the `if`. An inner loop
  must be equally long in every lane. A table has up to 64 entries;
- the steps may add to a variable outside with an integer operation whose order doesn't show;
- a function that a lane calls has the attribute `#[lane]`, also within one package. It takes and gives numbers,
  `bool`s, tuples or simple structs of them, and proofs;
- the number of lanes comes from the CPU feature by default, `F::LANES`, and from a `const N` where the author wants
  to tune it. A macro writes the tests of the CPU;
- `std::lanes` has a checked body for each function, and an optimizing build may use chosen instructions in its place.
  `bits` and `scatter` are among them;
- operators work on whole arrays, `==` compares whole arrays, and `lanes::eq` compares lane by lane;
- GPUs are studied before this is locked in. The study is done.

The owner answered the last six on 2026-12-27:

1. **What is known of a total after the loop?** Nothing at first. A program that has to prove its sum adds up groups
   with `lanes::sum`, whose contract says what the sum is. A fact that the total equals a sum over all steps would need
   one such function in the logic for each operation.
2. **May a step of a `pack for` without lanes leave the function with `return` or `?`?** Not at first. The elements
   made so far would have to be dropped, which the core has no form for. It can be allowed later.
3. **What does such a loop become in the core?** A statement of its own, with a proof in Lean that it equals the plain
   loop. The alternative, a loop with its proof, adds nothing to the core, and costs more checking time per use.
4. **Which types can lanes have?** Integers of up to 64 bits, floats and `bool`, through traits that only
   `foundation` implements. A step across lanes that gives a struct is an error at first.
5. **May an array stand in the head of a `for`?** Yes, for `Copy` elements, so that `pack for x in a` and `for x in a`
   both work. This is the one exception to the decision of 2026-12-20 on [loop
   heads](../design/decisions/explicit-lending.md), which asks for an `Iterator` there.
6. **How does code for every CPU of an architecture prove its `Has`?** It doesn't, as in asm code, where only a call of
   `has_f()` proves `Has(F)` and an instruction that every CPU has asks for none. The draft had a trusted
   `has_baseline()`, which the owner turned down. Each width now has `type Needs`: `@Has(Avx2)` for `Avx2` and `()` for
   `Baseline`. A kernel for all widths lists `needs(F::Needs)`.

## Log

### 2026-12-26, thread on native SIMD types
Raised with the draft of RFC 0167, as `tile` blocks.

### 2026-12-27, thread on native SIMD types
The draft now has the form that the owner chose, `pack for .. across lanes`. Two questions of the first draft are
settled by it: two indexes are nested loops, and there is no new keyword.

A review of the draft by a fresh reader found errors in the rules on own elements, partial reads, facts and the core
statement, and several wrong examples. They are corrected. Questions 5 and 6 come from it.

The owner answered questions 1 to 6 in the thread: "For decision 4 - maybe we should do what asm is doing for detecting
cpu features and passing that as proofs? Rest all look good". Their decision 4 is question 6 here. The draft now says
so. `Needs` is in a trait of its own, `Width`, because a kernel with lanes of two types has two `Vectors` bounds, and
`F::Needs` would be ambiguous.
