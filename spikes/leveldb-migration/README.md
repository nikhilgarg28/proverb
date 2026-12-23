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

## Chunk 1: hashing, checksums, numbers

`util/hash.cc`, `util/crc32c.cc`, `util/coding.cc`, `util/logging.cc`.

**What it was like.** The easy case. Each function takes bytes and returns a
number, so the Proverb version reads like the C++ one, and what stays in C++ is
a line or two per function that turns a `Slice` or `std::string` into a slice.

- A loop that reads four bytes at a time needs its bound carried along by hand,
  because a `break` loses it. That is the `inside` line in `util/hash.prvb`.
- Proverb cannot emit constant tables yet, so the checksum tables stay in C++
  and are passed in.
- C++ creates the `std::string` and Proverb writes into it
  (`AppendEscapedStringTo`), so there is no extra copy.

**What the compiler now catches.** Every read, write and sum in these
functions is proved to be in range. The only check it adds at run time is where
C++ hands over a slice: Proverb slices hold less than 4 GiB today, and a longer
one ends the program. The compiler refuses the file if `ConsumeDecimalNumber`
loses its overflow test, or if a varint is read past the end of its buffer. In
C++ both depend on the author and on tests. I found no bug in the C++ version
of these four files.

**What it cannot catch.** `EncodeVarint32(char* dst, ..)` gets no length, so
C++ still promises that there is room. Decoding in `memtable.cc` passes `p + 5`
as the end of the buffer without knowing that five bytes are there.

## Chunk 2: keys and Bloom filters

`util/comparator.cc`, `util/bloom.cc`, `db/dbformat.cc`,
`table/filter_block.cc`.

**What it was like.** These are C++ classes with virtual functions. The class
stays in C++ and its methods call Proverb.

- A proof does not survive being stored in a C++ object.
  `FilterBlockReader` checks its block once, keeps the numbers in its fields,
  and has to have them checked again on each lookup.
- `InternalKeyComparator::Compare` calls the user's comparator, which is C++.
  Proverb cannot call it yet, so C++ makes that call and Proverb does the
  parts before and after it.

**What the compiler now catches.** Two mistakes in the C++ version, which
`compare/broken.sh` shows:

- **A read past the end.** An internal key ends in eight bytes of LevelDB's
  own. The only check for that is an `assert`, which a release build leaves
  out. A damaged table with a shorter key makes `Seek` read past the block.
  Proverb refuses `fixed64(&key, n - 8)` until the short key is handled.
- **A shift by up to 255 bits.** The last byte of a filter block is used as a
  shift count. C++ leaves shifts of 64 and more undefined, and Proverb gives 0.

**A decision for the owner.** `Compare` has no way to report a bad key, so the
port treats a key that is too short as an empty user key. It sorts first and
the lookup goes on. Reporting corruption would mean changing the interface.
