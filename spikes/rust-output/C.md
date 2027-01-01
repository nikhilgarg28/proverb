# C and native builds on the Mac

The most serious failure was a successful link. A C program called two
different Proverb libraries and got `11 11` instead of `11 22`.
[The order of the archives determined the answer](#two-archives).
This and the panic override below can be addressed independently of
printing Rust. I recommend a separate RFC for publishing linkable artifacts.

## Three ways to build each program

[The complete sources](c_matrix.py) are short strings written by `setup`.
Each case has its own package, `pub extern fn probe() -> u32` and a
`main` that exits 0 for 42, 1 otherwise. For the Rust cases `probe`
borrows the five roots that `main` takes. The C host includes `api.h`
and calls `probe`. In each case directory, with the [setup in the
README](README.md#reproduce-on-this-mac), the commands are equivalent to

```sh
proverb build pkg --offline --backend c --no-cache -o app
./app
proverb build pkg --offline --backend c --no-cache --emit header -o api.h
proverb build pkg --offline --backend c --no-cache --emit c -o single.c
proverb build pkg --offline --backend c --no-cache --emit c -o modules
cc -std=c11 single.c caller.c -o app
cc -std=c11 modules/*.c caller.c -o app
```

Each `cc` was also tried with the inputs in the table appended, then
`./app` on success. The two emissions are libraries. No host `main`
is expected in them. Module headers are internal. Here `L` means
**bare link failed** with undefined symbols, then the number is the
status with the inputs supplied. `A` means SIGABRT (Python status −6).
`P` means P0903 and exit 1. All permitted emits and their public headers
succeeded, including for the loose C file.

| Case and body of `probe` | Driver | Single | Modules | Additional inputs and expected result |
|---|---:|---:|---:|---|
| `system`, nonzero `zlibCompileFlags()` selects 42 | 0 | L → 0 | L → 0 | `-lz`, 0 |
| `dynamic`, `native_answer()` | 0 | L → 0 | L → 0 | `pkg/libanswer.dylib`, 0 with that provider present |
| `source`, `native_answer()` with adjacent C source only | P | L → 0 | L → 0 | `pkg/src/answer.c`, 0 if explicitly supplied. No automatic discovery |
| `static`, same call | 0 | L → 0 | L → 0 | `pkg/libanswer.a`, 0 |
| `cpp`, same C ABI, C++ string of length 42 | 0 | L → 0 | L → 0 | `pkg/libanswer.a -lc++`, 0 |
| `rust`, `answer(0)` | 0 | L → 0 | L → 0 | Rust inputs below, 0 |
| `callback_ok`, `via(&q)` calls back, `q.n = 0` | 0 | L → 0 | L → 0 | Rust inputs, 0 |
| `panic`, `answer(1)` | A | L → A | L → A | Rust inputs, abort |
| `callback`, `via(&q)` calls back, `q.n = 1` | A | L → A | L → A | Rust inputs, abort |
| `thread`, `answer(3)` ignores a failed join | A | L → A | L → A | Rust inputs, abort |
| `override`, same worker with `CARGO_PROFILE_RELEASE_PANIC=unwind` | **0** | L → **0** | L → **0** | Rust inputs, should refuse the override or abort |
| `c_sources`, `cpp_sources`, `sources = […]` | P | P | P | unknown key `native.answer.sources`, keep refusing until specified |
| `headers`, `headers = ["src"]` | P | P | P | unsupported on this base, implement RFC 0115 header search |

The Rust input here is `pkg/target/proverb-cache/rust/bridge/target/release/libproverb_rust_shim.a`
followed by the contents of `bridge/native.txt` (`-lSystem -lc -lm`).
The linker warned that it ignored duplicate `-lSystem`. [cold.py](cold.py)
also tried each emission first, with no executable build. Both populated
the cache, neither provided the consumer a complete recipe or an archive
beside the output. Undefined symbols included `_rs1_answer`, or
`_rs2_answer` and `_rs3_via` for the callback. Module builds also needed
`_bytes_view`. The other missing symbols were `_zlibCompileFlags` and
`_native_answer`. Supplying a library is normal for C. The problem is that
a consumer must reverse engineer **which** inputs, flags and versions.

For the archives, `cc` or `c++ -c pkg/src/answer.cc -o answer.o`
(with `answer.c` for C) and `ar rcs pkg/libanswer.a answer.o` ran
before Proverb. The dynamic case used `cc -dynamiclib`. The packages
set `link = "answer"`, `search = ["."]` and explicit `kind`. The system
case set `link = "z"`. The C++ case also set `link = "c++"` for the
runtime. [The manifest reader](../../compiler/crates/driver/src/native.rs)
has no C or C++ source form. The loose source failed the driver's link
on `_native_answer`. The invalid key cases also failed header emission.

The callback path was Rust `via(&dyn Ask)` → Proverb `Question::ask`
→ Rust `answer`. On this base `use rust::Rust` worked and
`use rust::prelude::Rust` gave P0903. The direct and callback failures
printed `dependency panic`. Both worker cases printed `thread panic`.
The override was set while building the shim, including for both emits.
The worker panic never reached the ABI. The narrower
[bridge guarantee](../../spec/228-proposed-rust-crates.md) alone
cannot deliver the [process policy](../../design/decisions/an-abort-ends-the-process.md).

## Who can call what

[boundary.py](boundary.py) adds an explicit `pub extern fn pick`
to [the proof library](tests/proof/src/lib.prvb). The same header and
single-file commands, then `cc -std=c11 bounds.c host.c -o host`,
gave just `uint32_t pick(size_t i);` as a function prototype.
`pick(0)` returned 42. `pick(1)` and `pick(SIZE_MAX)` returned 999.
The wrapper tested the index. Neither ordinary `pub fn byte` nor
`pub fn at` was exported. Changing `at` to `pub extern fn` got P0221,
“foreign code cannot give a proof, so test the condition in the body”,
and no header. [RFC 0115](../../spec/115-proposed-foreign-boundary.md)
still assumes values, borrowed memory, objects, rights, threads and
process promises of C callers. The compiler inserts no general check.
A safe Rust API cannot assume those extra promises.

## What a Rust call costs today

[Runtime experiment](runtime.py), `python3 runtime.py`. The Proverb
program compares `answer()` with 42 and exits. It either defines that
constant function, calls it in a `#![no_std]` Rust crate or calls a Rust
function that also evaluates `black_box(std::thread::current())`.
For each combination I used `proverb build bench --offline --backend
c|llvm --profile release --emit exe -o app`, `nm app`, `otool -L app`,
`strip app` and ran the stripped file. Times in milliseconds are from
before spawning through exit, including the Python subprocess overhead
and the tiny call. Ten warmups per file, then 100 fresh processes per
file, interleaved in shuffled order on a shared Mac. [Raw timings in
microseconds](launch-us.csv) are in run order within each column.

| Rust dependency | C bytes | C p10 / median / p90 ms | LLVM bytes | LLVM p10 / median / p90 ms |
|---|---:|---|---:|---|
| None | 16,840 | 4.327 / 5.549 / 8.226 | 16,840 | 4.312 / 5.659 / 7.334 |
| Tiny `no_std` | 1,050,696 | 5.103 / 6.435 / 11.268 | 1,050,696 | 5.062 / 6.511 / 7.658 |
| Uses `std` | 1,050,744 | 5.191 / 6.390 / 10.232 | 1,050,744 | 5.203 / 6.668 / 10.359 |

`otool` showed only libSystem in every case. Before stripping, `nm`
lines containing `rust_` or `3std` went from zero to 1,394 in **both**
Rust cases, including actual std symbols. The bridge today pulls in std
even for the tiny crate. The size increase is about 1.03 MB. The launch
medians rose by about 0.8–1.0 ms, with overlapping distributions.
These are warm launch costs, not isolated loader measurements or
portable latency claims. No option-only build was possible on this base.
Use pending RFC 0249 for native selection. Keep the measured zero-Rust
path. A smaller no-std bridge would be separate work requiring an
allocator, panic and ABI audit where applicable.

## Two archives

`python3 runtime.py pair` builds each side separately with `--backend c
--profile release --emit obj` and `--emit header`. There is no driver
archive emit here. I used `libtool -static -o left.a program.o
libproverb_rust_shim.a` and likewise for `right`. Each has its own
local crate called `helpers`. `value_left()` should return 11 and
`value_right()` 22. The [C host](runtime.py) checks both.

| `cc call.c … -lSystem -lc -lm -Wl,-map,link.map -o host` | Link | `./host` |
|---|---|---|
| Each alone, other call replaced with its constant | 0 | `11 22`, exit 0 for each |
| `left.a right.a` | 0 | `11 11`, exit 1 |
| `right.a left.a` | 0 | `22 22`, exit 1 |
| `-Wl,-all_load left.a right.a` | 1 | duplicate symbols, no run |

Both objects request `_rs1_answer`. The link map and `nm` showed one
selected definition, one `rust_begin_unwind` and one `__rust_alloc`
entry in each successful link. Forced loading diagnosed duplicates
including all three and core symbols. These observations do not establish
that every part of the runtime is unique in other links. There were no
custom allocators in this pair.

## Independent fixes to consider

1. **One final link.** Give C consumers thin objects plus a target-specific
   description of the locked dependencies. Resolve both roots together,
   use unique names for package, declaration and instance, build one Rust
   graph and hand out one final archive with one panic runtime and allocator.
   Reject conflicting providers and incompatible prebundled runtimes before
   linking. Prefixing shim names alone leaves the runtime problem. A simpler
   first release could refuse multiple Rust-bearing roots explicitly.
2. **Enforce abort when building the target shim.** Set the strategy and
   compile a guard in the actual target. Test overrides and worker failures
   in the driver and both publications. Host tools have a different profile.
3. **Publish both C forms with a link recipe.** Include the public header,
   selected target, compiler flags (including stack protection where needed),
   ordered native and runtime arguments, provider origins, archive hashes
   and redistributable inputs, all relocatable. Name external system libraries
   and loader requirements. Fail on missing inputs. Check prototypes and
   layouts against headers. Keep arbitrary source discovery off. A new
   manifest form for compiling sources would be another decision.

No fix here needs generated Rust. A checked provider list and target link
plan could later serve both outputs.
