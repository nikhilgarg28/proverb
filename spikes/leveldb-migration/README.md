# Spike: moving part of LevelDB from C++ to Proverb

## Question

How much of LevelDB can move to Proverb today, one file at a time, with the
rest staying in C++? What is each step like, and what does the compiler catch
that C++ did not?

## Answer

The first four chunks moved the parts of 15 of LevelDB's 38 source files that
work on bytes, numbers and memory, covering 2,320 of 10,519 lines. The later
chunks add the LRU cache, manifest decoder and version file selection.
Across 100,000 rounds of random, valid and damaged input with defined C++
behavior, the original and ported functions gave the same results.

| File | C++ before | C++ after | Proverb |
|---|---|---|---|
| `util/hash` | 53 | 15 | 36 |
| `util/crc32c` | 380 | 267, of which 220 are tables | 62 |
| `util/coding` | 156 | 93 | 126 |
| `util/logging` | 82 | 47 | 102 |
| `util/comparator` | 75 | 54 | 44 |
| `util/bloom` | 92 | 59 | 68 |
| `db/dbformat` | 136 | 140 | 34 |
| `db/filename` | 141 | 106 | 94 |
| `db/log_reader` | 274 | 273 | 27 |
| `db/log_writer` | 111 | 57 | 102 |
| `db/write_batch` | 150 | 154 | 74 |
| `table/filter_block` | 106 | 98 | 229 |
| `table/block_builder` | 107 | 68 | 129 |
| `table/block` | 293 | 254 | 206 |
| `table/format` | 164 | 163 | 42 |

Chunk 4 below, the last six files moved, is the first that owns memory and the
first in which Proverb calls C++.

**Safety.** Chunks 2 and 3 gained the most, because they read data from disk.
`compare/broken.sh` shows three mistakes in the C++ version, two of them reads
outside a buffer, that the Proverb version cannot contain. `compare/rejected.py`
takes one check at a time out of the Proverb files, and the compiler refuses
all 25 results. Forgetting to free a `Vec` used to be one of them. A `Vec` frees
itself now.

**What is not proved.** That the answers are right. The compiler would accept
a wrong constant in the hash, and only the tests would find it. One such
mistake was made here, in `format_get_handle`, and the comparison with the
original found it. The C++ side also has to pass true lengths and use the
ranges that it gets back.

**Speed**, C++ at `-O3` against Proverb's LLVM release build, in nanoseconds:

| | C++ | Proverb |
|---|---|---|
| Hash a 16-byte key | 4.3 | 5.2 |
| Checksum 4 KiB | 951 | 1,221 |
| Read 1,000 varints | 2,742 | 3,140 |
| Compare two internal keys | 7.1 | 9.7 |
| Walk a block of 100 entries | 1,396 | 1,839 |
| Seek in a block of 100 entries | 244 | 382 |
| Build a block of 100 entries, 20-byte values | 4,295 | 3,445 |
| Build a block of 100 entries, 1,000-byte values | 4,766 | 4,097 |
| Build a filter for 100 keys | 3,132 | 2,732 |
| Log a 100-byte record | 88 | 95 |
| Log a 100 KB record | 29,896 | 35,291 |
| Read a batch of 100 changes | 695 | 726 |

These are the best of 200 runs on a busy machine, so expect some noise. Code
that owns its data is faster in Proverb. Small functions that C++ calls once
per key or entry are slower. The Proverb half is an object file now, so the C++
compiler cannot inline them, as it could when Proverb wrote them as C++.

## How it works

`leveldb/` holds the files of LevelDB that are being moved, at their usual
paths. Everything else comes from LevelDB itself, at commit `29465588`.
`build.sh` lays these files over that checkout, has Proverb compile its half to
an object file and a C header, builds LevelDB and runs LevelDB's own tests.

Only the private part of three headers changes (`block_builder.h`,
`filter_block.h`, `log_writer.h`), so no other file of LevelDB can tell that
anything moved.

## Running it

The compiler is the one of this branch: `extern fn` with slices, `import c` and
`Box` come from the build of RFC 0115.

```
cargo build --release --bin proverb       # in compiler/
export PROVERB=.../proverb                # PROVERB_LLVM_LIBRARY if LLVM 23 isn't installed
./build.sh                                # build, then LevelDB's 211 tests
compare/compare.sh                        # prints a program; run it with `compare` or `time`
compare/broken.sh                         # damaged files, under the address sanitizer
compare/rejected.py
```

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
C++ hands over a slice: a length that no slice can have ends the program. The compiler refuses the file if `ConsumeDecimalNumber`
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

## Chunk 4: builders, logs and batches

`table/block_builder.cc`, the builder in `table/filter_block.cc`,
`db/log_writer.cc`, `db/log_reader.cc`, `db/write_batch.cc`, `db/filename.cc`.

**What it was like.** Two things are new, and both directions work.

- **C++ holds Proverb objects.** `BlockBuilder` in C++ has one pointer to a
  Proverb struct with three `Vec`s in it. Proverb gets it back as `&mut` or, to
  free it, as a `Box`. The finished block goes to C++ as a slice of the
  `Vec` itself, without a copy.
- **Proverb holds and calls C++.** The filter builder owns a `std::string`
  (`Foreign<cxx_string>`), and passes it to the C++ filter policy, whose
  method is virtual and may be a user's. The log writer calls the file that
  it writes to, and `write_batch_iterate` calls the memtable's
  handler. Each class needs a small C header and a few lines that turn a
  pointer into the C++ class. There are ten such declarations, each with a
  sentence that says what is trusted.

**Threads.** Proverb has no tie between a C++ object and a thread, so it
keeps one on its thread unless its declaration says otherwise. `cxx_string`
says so, with a `trusted` claim, because the filter builder holds one and C++
holds the builder.

A `Vec` could not go to C++ to be filled, even inside a struct. Only
`std::vec` may say when a `Vec` changes, so the compiler refuses the
declaration. That is why the filter's bytes are in a `std::string`.

**What the compiler now catches.** Forgetting to delete the `std::string`,
deleting it twice, and adding to a block while its bytes are in
use are all compile errors. So is a length read from a log or batch that is
used without a check, and a log record that would cross the end of its block,
which C++ only has an `assert` for. I found no bug in the C++ version of these
files.

**One difference.** The log reader takes a record's type from a signed `char`, so its
message for type 129 says "unknown record type 4294967169". The port says 129.

## Chunk 5: the LRU cache

`util/cache.cc`. The hash table, the two lists and the reference counts are in
`util/cache.prvb`. C++ owns the keys, values, deleters and public handles and
holds each shard's `port::Mutex` around every call. Proverb returns slot
numbers, and C++ uses them to find its own handles. The Proverb lists link
slot numbers and check them against the vector length on each use.

LevelDB's tests pass. `compare/cache_trace.cc`, run against LevelDB with and
without the change, does 1.5 million random inserts, lookups, releases, erases
and capacity changes. It compares deletion counts and order-sensitive hashes
and checks that handles remain usable when their entry is replaced or erased.
The pointer-owning version measured about 120 ns against 100 ns for lookup
and release, and 195 ns against 160 ns for insert and release in one thread
with 20,000 keys. The slot interface uses a separate C++ payload table.

The cache crosses the C boundary with these explicit trust claims:

- The shard owns `cache_entries` and its mutex serializes concurrent calls.
  The constructor and destructor have exclusive access.
- `cache_entry_matches` reads the live payload at the supplied slot and
  compares its key with the borrowed bytes. It aborts if the payload is absent.
- `cache_entry_delete` clears the C++ slot, invokes its deleter and frees
  the C++ payload.

C++ installs each inserted payload in the returned slot before releasing the
lock. Proverb increments the slot's reference count on a lookup and asks C++
to delete the payload when the last reference goes away.

Not proved: that the lists and counts are right. A wrong slot number stops the
program instead of reading freed memory. Releasing a handle twice is still C++'s
mistake to make.

## Chunk 6: decoding manifest records

`db/version_edit.cc`. `VersionEdit::DecodeFrom` reads a record of the manifest,
which comes from disk. The decoder is now in `db/version_edit.prvb` and calls the
public setters of `VersionEdit`. Every index into the record is proven in bounds.
Encoding stays in C++.

LevelDB's tests pass. `compare/edit_trace.cc` writes length-delimited input,
status, and re-encoded output for each record. Run it against the two libraries
and compare the binary outputs with `cmp`. It exercises one million random,
damaged and truncated records, plus two structured edits whose debug
renderings are identical.

The manifest decoder trusts eight C++ setters. `edit_set_comparator` sets the
comparator name. `edit_set_log_number`, `edit_set_prev_log_number`,
`edit_set_next_file`, and `edit_set_last_sequence` set their respective
counters. `edit_add_compact_pointer` copies the key for the level,
`edit_remove_file` records a deletion, and `edit_add_file` records the new
file with copies of both keys.

## Chunk 7: version and compaction file selection

Proverb selects files for version lookups and compaction. It implements the
binary search over sorted levels, range overlap tests, the level-zero scan
that widens and restarts, the scan past the saved compaction cursor, and
selection of boundary files with the same user key.

C++ lends the existing file vector and invokes the configured comparator. It
owns the metadata, writes out the selected pointers, computes compaction
scores, and manages version lifetimes and locks. Proverb carries expanded
bounds and selected files as indices. C++ reads key slices during an individual
comparison and resolves the final indices after the call. A file index used
by a comparison must be proved to lie inside the borrowed list.

`version_set.patch` wires the selection into the pinned upstream version set.
The C++ adapter is in `db/version_picker.cc`, next to the Proverb module.
`compare/version_trace.cc` drives both libraries through the same random
version queries and compaction operations and records the sets they select.
After `build.sh` and `compare/compare.sh`, build the library in the
`original` checkout with CMake. Compile the trace once per library with
`-DLEVELDB_PLATFORM_POSIX=1`, `-fno-rtti`, the corresponding source and
include paths, and `-pthread`. Compare the two programs' output with `cmp`.

The version trace matched byte-for-byte across 100,000 operations with
bytewise and reverse comparators. LevelDB reported 211 passing tests and
two skipped compression cases. All 28 weakened programs were rejected,
including three checks of file indices used during selection.

## Language and interop gaps

Status on `main` at `92f9f2b0a3`. See [the small programs and results](language-gaps.md).
A work item in the last column identifies the public effort. Where no active
work is listed, there is no public assignment for that gap.

| Area | Status on main | Work |
| --- | --- | --- |
| Constant tables | Fixed. Static arrays compile and run. | Landed in the static-data implementation. |
| Byte literals and string bytes | `b"LOG"` works as a static byte slice. Converting `str` with `as_bytes()` remains missing. | Sol's work on string bytes and equality. |
| Borrow from an `if` | Returning a borrow from either arm works. Binding the conditional as a local value still gives P0211. | Astra's [references implementation](../../design/rfcs/0227-references-with-lifetimes.md). |
| Checked integer arithmetic | On `2d7da28b3e`, unsigned `checked_mul` works. `u64::checked_add` and signed `checked_mul` have pending bodies. | [PR 1395](https://github.com/nikhilgarg28/proverb/pull/1395) supplies the addition and [PR 1401](https://github.com/nikhilgarg28/proverb/pull/1401) supplies signed multiplication. |
| Vector length with foreign fields | Fixed. The proof search retains the length fact for elements with their own models. | [PR 1107](https://github.com/nikhilgarg28/proverb/pull/1107) merged. |
| Vector length in a proposition | Fixed in the probe. `needs(@(i < v.len()))` now checks. | Present on main. |
| Empty vector after a drain loop | On `2d7da28b3e`, consuming each ticket and deinitializing in the empty arm checks. Deinitializing after the loop gives P0312 for the emptiness proof. | No public assignment for this case. |
| Proofs at the C boundary | Exports can borrow allowed permissions. C callers cannot supply a proof precondition. C++ storage does not preserve a Proverb proof. Trusted imports can state contracts about declared logical fields. | RFC 0115 defines this boundary. |
| Borrowed slice returned by C | Hand-written C imports cannot return a borrowed slice or text. Proverb exports can return them. | RFC 0115 defines the C boundary. [RFC 0228](../../design/rfcs/0228-rust-crates.md) covers the Rust boundary. |
| Letting C++ fill a `Vec` | A Proverb vector can lend its elements for an allowed borrow. C++ cannot update the vector's private length or allocation through an opaque pointer. | No public assignment for C. The Rust ownership design is [PR 1378](https://github.com/nikhilgarg28/proverb/pull/1378). |
| Holding a foreign object | `Foreign<T>` can own an imported object. Ownership transfer is different from retaining a borrowed pointer from a call. The log writer still leaves its borrowed file with C++. Thread-tied values follow the `Current` rules. | RFC 0115 defines these forms. No public assignment for the log writer's borrowed file. |
| C++ names and `Status` | Generated names enter the global C scope and can collide with C++ names. Opaque C++ classes still cross behind a pointer, so the wrappers construct `Status` from the result code. | No public assignment for these C++ ABI limits. |
| Threads, cells, locks, and atomic links | Threads, cells, and primitive atomics are on main. `Mutex`, `lock_when`, and atomic reference links are absent. | The concurrency work has branches for [Mutex](https://github.com/nikhilgarg28/proverb/tree/claude/std-mutex), [lock_when](https://github.com/nikhilgarg28/proverb/tree/claude/lock-when), and [atomic links](https://github.com/nikhilgarg28/proverb/tree/claude/atomic-links). |
| LLVM verification and abort paths | Release builds skip verification after each optimization pass. LLVM uses a shared cold abort function. | [PR 1092](https://github.com/nikhilgarg28/proverb/pull/1092) and [PR 1108](https://github.com/nikhilgarg28/proverb/pull/1108) merged. The port has not measured their effects again. |

## A test that fails now and then

`DBTest.HiddenValuesAreRemoved` depends on timing. In 80 runs each on a busy
machine it failed 18 times in the original LevelDB and 20 times in this one.
