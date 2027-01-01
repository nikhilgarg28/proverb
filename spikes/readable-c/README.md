# Readable C from the C backend

**Question.** The C backend prints one file in which every name is a number.
Can it print C that a person can follow, with the source's names, a `.c` and
`.h` for each module, and the comments, without a second way of compiling to C?

**Answer.** Yes, for reading, debugging and review. All it needs is in the
backend's input already, except for comments, which come from the sources.
`sample/block_builder.c` is LevelDB's `table/block_builder.prvb`. One line of it:

```c
b->counter = b->counter + 1;                          // now
pv_l25 = pv_f70((*pv_l0).f1, UINT64_C(1));            // before
```

LevelDB's 13 files go from 7,005 lines to about 3,500 in release mode, of
which the module files are about 1,000 and `std` 1,655. In debug mode they go
from 19,943 to about 6,100.

## What was tried

`compiler.patch` makes the backend write its names to the file that
`PROVERB_C_NAMES` gives, and nothing else. `readable.py` reads those names and
the usual C, and prints it again:

- **Names** of functions, types, fields, variants and variables. A function is
  `module_name`, a generic one also has its types: `vec_push_u8`.
- **Files**: one `.c` and `.h` for each module; `std.h` for the parts of `std`
  that are used, `types.h`, and `proverb.h` for the backend's own helpers.
  A function that no other module uses is `static`.
- **Statements**: a temporary goes into the statement that uses it, if that is
  the next one and no effect changes place. Jumps become `while`, `break` and
  `continue`. Helpers that are one C operator are printed as that operator.
- **Comments**, `needs` and `gives` above each function.

## Checks

`check.sh` builds LevelDB's functions both ways, and `tests/leveldb.c` compares
them: values of LevelDB's own tests, 200,000 rounds of made input for every
exported function, and 8,000 blocks written and read back. Both print the same
sum, in release and in debug mode, also with the address and undefined
behaviour sanitizers. Of 60 random changes to the C, the test finds 54; the
other six change nothing that can be seen (a branch never taken, or the CRC
computed a slower way).

`corpus.py` does the same for the 1,214 accepted programs of `litmus/`. The
result is the same in both modes:

| | programs |
|---|---|
| Both programs do the same | 547 |
| Builds, but has no `main` to run | 460 |
| The compiler makes no C yet, with or without this | 207 |

With `-` printed as `+`, `corpus.py` reports three programs of the 303 it was
given.

## Limits

- **A script over text is not how to ship this.** It shows what the output can
  be. The compiler should print this from its own tree, where the order of
  effects and the types are known and need no guessing.
- Nothing proves that the printed C means the same. The checks above are tests.
- Comments inside functions are not brought over; only those above them.
- It is not C as written by hand: a `match` is a `switch` over a tag, slices
  are structs, and `(uint8_t)` casts stand where Proverb has an 8-bit value.
- Only LevelDB's files were read closely. Programs with threads run in
  `corpus.py` but nobody looked at how they read.
- The exported functions stand in `exports.c`, as wrappers of functions that
  end in `_inner`. They should be in their module's file.
