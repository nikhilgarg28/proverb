# Spike: Proverb inside real C, Rust, Zig, Python, JavaScript and Lean packages

## Question

RFC 0115 has one set of rules for every other language. Do they hold up outside
C and C++? Can a package that people use, in each of these languages, hand part
of its work to Proverb and still pass its own tests?

The spike tests **exports**: the other language calls Proverb. It uses the C
that today's compiler already emits, with glue that a script writes in the form
the RFC describes. For **imports** it only measures how many real C functions
the rules can declare, because no compiler reads `import c` yet.

## Answer

Yes for functions that work on numbers and slices. One set of Proverb functions
went into seven packages, and each package gives the same test results as before.

| Package | What moved | Its own tests |
|---|---|---|
| [zlib](https://github.com/madler/zlib) (C) | Adler-32 | `make test` passes |
| [adler2](https://github.com/oyvindln/adler2) (Rust) | the whole checksum | 10 pass; the crate keeps `forbid(unsafe_code)` |
| [websocket.zig](https://github.com/karlseguin/websocket.zig) (Zig) | the WebSocket mask | 39 pass |
| [websockets](https://github.com/python-websockets/websockets) (Python) | the same mask | 768 pass, 7 are skipped |
| [MarkupSafe](https://github.com/pallets/markupsafe) (Python) | HTML escaping | 78 pass |
| [bufferutil](https://github.com/websockets/bufferutil) (Node) | the same mask | 6 pass |
| [lean-zip](https://github.com/kim-em/lean-zip) (Lean) | the copy behind back-references | all pass |

[ws](https://github.com/websockets/ws), the WebSocket library that uses
bufferutil, passes 426 of its tests on the port and fails 2. It fails the same
2 with the original bufferutil. A WebAssembly build of the same Proverb code
gives the same result.

### What the rules had to change

Objects and threads broke the first draft, not these functions.

- **Threads.** The draft said that two threads may not be inside Proverb at the
  same time. Ordinary programs are: with four threads that each use only their
  own objects, most calls overlapped another one in Node and in Python without
  its global lock (`objects/`). With the lock none did, but some objects were
  destroyed on another thread than the one that made them. The RFC now lets
  different objects be used at the same time (`foreign.thread`).
- **C strings.** They are the largest group of C functions that the draft could
  not declare. The RFC now has `&CStr`.

| Forms that may cross | Public functions of ten C libraries that fit |
|---|---|
| slices, numbers, objects, callbacks | 73% of 3,292 |
| and C strings | 85% |
| and lengths that are not `size_t` | 89% |
| and out-pointers | 93% |

This reads only names and types (`headers/survey.py`). It says that a function
can be declared, not that its contract is easy to write.

### Safety

- **bufferutil** trusts the length that its caller passes to `mask`. ws always
  passes one that fits. The Proverb function takes slices, so it needs the true
  length of each buffer, and the glue compares the two and throws a `RangeError`.
- **websocket.zig** had turned Zig's run-time checks off for the mask. In the
  Proverb version the compiler proved each index, so none are left to turn off.
- **lean-zip** trusts a C function to do what a Lean definition says. That is
  still trusted: Proverb proves that it stays inside the array, and not that it
  writes the right bytes.

The glue is trusted too. It has to pass true lengths, and memory that nothing
else uses during the call. JavaScript, Python and C callers can hand over the
same buffer twice, so their glue checks for that. Rust's borrow checker does it
at compile time, and the generated Zig checks it in safe builds.

### Speed

The best of several runs on a shared machine, in nanoseconds for one call.
Expect 20% either way. `compare.sh` measures these again.

| | Original | Proverb |
|---|---|---|
| zlib, 16 bytes | 12.5 | 11.2 |
| zlib, 64 KiB | 23,800 | 25,600 |
| escape 1,320 characters of HTML | 4,660 | 3,340 |
| escape 1,200 characters with nothing to escape | 1,170 | 1,130 |
| mask 1 KiB in place, Node | 80 | 106 |
| mask 64 KiB in place, Node | 1,610 | 2,960 |
| mask 64 KiB, Python | 1,950 | 5,960 |
| mask 1 KiB in place, WebAssembly | | 495 |

- **The mask is 1.3 to 3 times slower on long messages.** The originals use
  SIMD or eight bytes at a time. The first Proverb version went byte by byte and
  was 23 times slower. The unrolled one in `hosted/mask.prvb` is what GCC turns
  into SIMD.
- **adler2 is faster than the port on long input**: 10 µs against 26 µs for
  64 KiB, because it computes four sums at once. This one was measured by hand.
- **Checking the unrolled mask takes about 19 seconds.** Each of its 16 writes
  makes the next one slower to check.

### What was not tried

- **Exported objects in a real package.** `objects/` uses a small C stand-in for
  a Proverb object, because today's compiler cannot export one.
- **Calling these languages from Proverb**, and callbacks.
- **Contracts at the boundary.** What the functions compute is only tested, by
  the packages' tests and by random comparison with the originals.
- **32-bit targets**, apart from the mask on WebAssembly. `hosted/escape.prvb`
  has a constant that only fits 64 bits, and the compiler refuses it there.

## Files

- `hosted/`: the Proverb package. Every host calls these `extern fn`s.
- `hosts.py`: writes the C header and the Rust and Zig glue from the signatures,
  and Node and Python modules that show the whole form.
- `patches/`: what changes in each package.
- `rust-crate/`, `lean/`, `wasm/`: what those three builds need besides.
- `compare/`, `objects/`, `headers/`: the measurements above.

## Running it

It needs a trial compiler: the slices of pull request 472 on a `main` that has
540, with `../leveldb-migration/compiler.patch`.

```sh
export PROVERB=<that compiler>
for p in zlib adler2 websocket.zig websockets markupsafe bufferutil ws lean-zip; do
  ./run.sh $p
done
./compare.sh        # after run.sh; PYTHONS=python3.13t adds a Python without the lock
./headers/run.sh
```

`run.sh` fetches each package at a fixed commit into `/tmp/interop-languages`
and never touches an installed copy. `ORIGINAL=1 ./run.sh <package>` tests the
package without the patch. websocket.zig needs Zig 0.17.1, lean-zip needs Lean
4.38.0-rc2 and takes the longest, and the WebAssembly build and the header
survey need clang.
