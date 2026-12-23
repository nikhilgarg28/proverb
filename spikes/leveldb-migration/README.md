# Spike: moving part of LevelDB from C++ to Proverb

## Question

How much of LevelDB can move to Proverb today, one file at a time, with the
rest staying in C++? What is each step like, and what does the compiler catch
that C++ did not?

## How it works

`leveldb/` holds the files of LevelDB that are being moved, at their usual
paths. Everything else comes from LevelDB itself, at commit `29465588`.
`build.sh` lays these files over that checkout, has Proverb write its half as
one C++ file, builds LevelDB and runs LevelDB's own tests.

Headers never change, so no other file of LevelDB can tell that anything moved.

## Running it

The compiler is the one of pull request #472 (`3cc2a657c`, slices in `std`)
with [compiler.patch](compiler.patch):

```
git apply compiler.patch && cargo build --release --bin proverb && proverb std build
PROVERB=.../proverb ./build.sh         # build, then LevelDB's 211 tests
compare/compare.sh                     # prints a program; run it with `compare` or `time`
compare/broken.sh                      # damaged files, under the address sanitizer
PROVERB=.../proverb compare/rejected.py
```

`compiler.patch` is a trial and not meant for merging. It does two things, for
the C backend only:

- An `extern fn` may take slices of integers, as a pointer and a length, and
  every integer type. Today's rule allows `u32`, `bool` and structs of them.
- The C that the compiler writes is also valid C++, so a C++ file can include
  it and the C++ compiler can inline across the two languages.
