# Spike: moving part of LevelDB from C++ to Proverb

## Question

How much of LevelDB can move to Proverb today, one file at a time, with the
rest staying in C++? What is each step like, and what does the compiler catch
that C++ did not?

## Answer

Ten of LevelDB's 38 source files (1,537 of 10,519 lines) moved, or rather the
part of each that works on bytes and numbers. LevelDB's 211 tests pass after
every chunk, and the ported functions give the same results as the original ones
on 100,000 rounds of random, valid and damaged input. That leaves out the input
for which the C++ version is undefined.

| File | C++ before | C++ after | Proverb |
|---|---|---|---|
| `util/hash` | 53 | 15 | 36 |
| `util/crc32c` | 380 | 267, of which 220 are tables | 62 |
| `util/coding` | 156 | 93 | 126 |
| `util/logging` | 82 | 47 | 102 |
| `util/comparator` | 75 | 54 | 44 |
| `util/bloom` | 92 | 59 | 68 |
| `db/dbformat` | 136 | 140 | 34 |
| `table/filter_block` | 106 | 101 | 90 |
| `table/block` | 293 | 254 | 206 |
| `table/format` | 164 | 163 | 42 |

**Safety.** Chunks 2 and 3 gained the most, because they read data from disk.
`compare/broken.sh` shows three mistakes in the C++ version, two of them reads
outside a buffer, that the Proverb version cannot contain. `compare/rejected.py`
takes one check at a time out of the Proverb files, and the compiler refuses
all 15 results.

**What is not proved.** That the answers are right. The compiler would accept
a wrong constant in the hash, and only the tests would find it. One such
mistake was made here, in `format_get_handle`, and the comparison with the
original found it. The C++ side also has to pass true lengths and use the
ranges that it gets back.

**Speed**, at `-O3` as in a Release build, in nanoseconds:

| | C++ | Proverb |
|---|---|---|
| Hash a 16-byte key | 5.1 | 5.2 |
| Checksum 4 KiB | 1,113 | 1,281 |
| Read 1,000 varints | 3,800 | 2,970 |
| Compare two internal keys | 8.4 | 8.4 |
| Walk a block of 100 entries | 1,517 | 1,617 |
| Seek in a block of 100 entries | 277 | 322 |

These are the best of six runs on a shared machine. The two block rows moved a
lot between runs: Proverb was between 1% faster and 28% slower.

The hash was 40% slower at first. Proverb read `s[at]`, `s[at + 1]` and so on,
which GCC does not turn into one load. Taking the four bytes as a slice first
does. At `-O2`, walking and seeking in blocks are about 1.5 times slower than
C++, because GCC no longer inlines the function that reads an entry.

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

## Chunk 3: table blocks

`table/block.cc`, `table/format.cc`.

**What it was like.** The part most worth moving, because it does arithmetic
on numbers that come straight from a file. It also took the most proof: four
`prove` lines to show that an entry's key and value end inside the block.

- The iterator stays a C++ class. It holds a `std::string` and a `Status` and
  calls the comparator inside its binary search. Proverb finds and checks each
  entry, and C++ copies the key out of the range that it gets back.
- `ReadBlock` stays in C++, because it owns a buffer and calls a virtual
  `Read`. Only the sum that decides how much to read moved.

**What the compiler now catches.** One more mistake in the C++ version:

- **A read outside a buffer when a table is opened.** `ReadBlock` adds 5 to a
  block size from the file. For a size close to 2^64 the sum wraps around, a
  tiny buffer is allocated, and the code reads in front of it. Proverb refuses
  `size + 5` until the size is checked, and `Table::Open` now reports
  corruption.

Every range that the iterator takes a key or value from is also proved to lie
inside the block, whatever the file says. The C++ version gets this right today, by
pointer arithmetic that nothing checks.

## What stopped the rest

- **Calling C++ from Proverb.** The iterator, the comparator and `ReadBlock`
  mix arithmetic with virtual calls, so only their arithmetic moved.
- **Holding C++ values.** Proverb cannot keep a `std::string`, `Slice` or
  `Status`, so every class stays in C++, with its proofs lost between calls.
- **Growing memory.** Builders need `Vec`, which is in pull request #463.
- **Threads, locks and atomics.** Six files, with 45% of the code, need them.

## What Proverb lacked

- `extern fn` takes no slices and few integer types (patched here).
- No constant tables: `static T: [u32; 4] = [..]` stops with P0300.
- `checked_add` and `checked_mul` have no body, so `logging_get_decimal` tests
  for overflow by hand. The compiler checks that the test is right.
- An `extern fn` cannot state what it needs, so each one tests its input again.
- Exported names are global in C++. `Handle` or `Varint32` could clash with a
  name in a larger codebase.

## A test that fails now and then

`DBTest.HiddenValuesAreRemoved` depends on timing. On a busy machine it failed
4 times in 1,843 runs of the original LevelDB and 2 times in 1,836 of this one.
