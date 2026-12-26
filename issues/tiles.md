# Tiles

- **Kind:** decision
- **Status:** open
- **Blocks:** SIMD code in std, such as byte search, UTF-8 and checksums; the design of GPU kernels
- **Rules:** `syntax.tile`, `tile.value`, `tile.index`, `tile.facts`, `tile.body`, `tile.read`, `tile.reach`,
  `tile.fn`, `tile.code`, `fn.features`, `lanes.type`, `lanes.width`, `lanes.fn`, `core.tile.syntax`,
  `core.tile.check`

## Question

How does a program use the vector instructions of a CPU, and still prove what it does? [RFC
0167](../design/rfcs/0167-tiles.md) proposes `tile` blocks. In the discussion of 2026-12-26 the owner chose these:

- a vector is an ordinary array, and there is no vector type;
- a block runs ordinary code once per lane. It looks like an asm block, and may turn out to be sugar for a closure
  or not, which can be settled later;
- the block and the attribute are called `tile`, a more general word than lane;
- a lane can't see the result of another lane;
- code that can't become vector instructions is a compile error. Code that a CPU is only slow at is accepted, and a
  build can list it;
- a function that a tile calls has `#[tile]`, also within one package. It is an attribute, and not a word such as
  `open`, because it only puts a limit on the body;
- the number of lanes comes from the CPU feature by default, `F::LANES`, and from a `const N` where the author wants
  to tune it. A macro writes the tests of the CPU;
- `std::lanes` has a checked body for each function, and an optimizing build may use chosen instructions in its place;
- GPUs are studied before this is locked in. The study is done.

These are open. RFC 0167 takes the recommended answer in each:

1. **Two indexes, and tiles larger than a register.** The GPU study asks for both, and they help CPU code too.
   Recommended: both, with the last index running along memory. Without them, matrix code writes `k / 8` and `k % 8`,
   and a big tile has to be cut up by hand.
2. **Is `tile` a keyword?** Recommended: yes, as `asm` is. Otherwise `tile [k < n] { .. }` starts like an index into a
   variable `tile`, and the parser has to look ahead. The cost is that no variable can be called `tile`.
3. **What is known after a tile without `gives`?** Recommended: nothing about its elements. The alternative is that
   a simple body, such as `xs[i + k] == b`, is known by itself. That saves a line, and makes what is known depend on
   which forms count as simple.
4. **What does a tile become in the core?** Recommended: a statement of its own, with a proof in Lean that it equals
   the loop. The alternative, a loop with its proof, adds nothing to the core, and costs more checking time per block.
5. **Which types can lanes have?** Recommended: integers of up to 64 bits, floats and `bool`, through a sealed trait
   `Lane`. Pairs and structs can be added later, as one array per field.

## Log

### 2026-12-26
Raised with the draft of RFC 0167.
