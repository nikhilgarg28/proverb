# Spike: build integration of Rust crates

Exploratory. These experiments test the risks in the proposed build pipeline
(`[rust-dependencies]` in `Proverb.toml`, cargo for dependencies, one
generated shim per program, Proverb's driver doing the final link). Nothing
here is a decision. `run.sh` reproduces all of it (x86_64 Linux, rustc 1.97
stable, rustdoc JSON format 57 through `RUSTC_BOOTSTRAP=1`).

## R1. Are crate APIs additive in their features?

The proposal type-checks a library package against the features it asks for,
then links it into a program whose unified features may be larger. That is
sound only if more features never remove or change an item. `features.py`
generates rustdoc JSON for 14 popular crates at a smaller and a larger feature
set and compares every public item, after erasing rustdoc ids.

| Crate | Items (small → large) | Missing or changed |
|---|---|---|
| tokio, regex, indexmap, uuid, chrono, bytes, itertools, log, url, rand | grow | 0 |
| serde_json | 702 → 769 | 1: `value::ser::SerializeMap` gains a variant (private module, unreachable) |
| time | 879 → 1875 | 1: `error::Error` gains variants (`#[non_exhaustive]`, so matches already need a wildcard) |
| hashbrown | 452 → 621 | 350: `DefaultHashBuilder` is an empty enum without `default-hasher` and an alias of `foldhash::RandomState` with it; `Equivalent` is hashbrown's own trait without `equivalent` and a re-export of `equivalent::Equivalent` with it. Every `HashMap<K, V, S = DefaultHashBuilder>` impl changes |
| smallvec | 217 → 118 | 106: `const_generics` replaces one `Array` impl per size with a single const-generic impl (more general, but different items) |

Mostly additive, not always. Consequences:

- Bindings must be generated for the program's unified feature set, and every
  package type-checked against those bindings at program build. A package's
  own feature set is a convenience for editing it alone, not a guarantee.
  Since Proverb compiles packages from source, a non-additive crate shows up as
  a compile error in the dependent package, never as a wrong binary, provided
  nothing is cached across feature sets.
- `#[non_exhaustive]` must be honoured by the bridge (a Proverb `match` on such
  an enum needs a wildcard). Features add variants in practice.
- Inline layouts depend on features too (R4 runs per program).

## R2. One staticlib, linked by Proverb's driver

`link/shim_a` is a generated-style shim: `crate-type = ["staticlib"]`,
`panic = "abort"`, thin LTO, depending on `regex` and `zstd` (whose build
script compiles C through `cc` and declares `links = "zstd"`).
`cargo rustc -- --print native-static-libs` gives the system libraries;
then a plain `cc main.c libshim_a.a <libs>` links it with no cargo involved.

- Works. The C code from `zstd-sys` is inside the archive; nothing else is
  needed on the link line beyond what rustc prints.
- A Rust panic aborts the process (exit 134), as the profile asks.
- Cold build of the shim with both dependencies: ~34 s.

## R3. Why one shim per program

`link/shim_b` is a second staticlib, also depending on `regex` (other
features). Linking both archives succeeds here, but they share 646 duplicate
global function symbols (std, alloc, gimli, miniz). The link works only
because the archive linker happens to pull each symbol from the first
archive. A different member split, or two shims built with different flags,
gives "multiple definition" errors or silently mixes code from two builds.
The binary also carries two copies of `regex` (+0.45 MB here), and a
`Regex` made by one shim is a different type to the other.

So all of a program's Rust dependencies go into one shim at the final build,
including those that other Proverb packages bring. This is forced by Rust's
linking model, not a style choice.

## R4. Layout probe without running anything

`probe/` is the generated probe: one `#[used]` static holding size and
alignment of every type Proverb holds inline. `read.py` extracts it from the
object file with binutils (`nm`, `ar`, `objdump`, `objcopy`). Nothing runs on
the target, so cross-compilation is not an obstacle. Results match Rust's
layouts (e.g. `Uuid` 16/1, `Regex` 32/8, `(u8, u128)` 32/16), and replace
the checked-in `layout.lock`.

Not tested: another target. The sandbox could not download a second
target's std (see R6), so cross-compilation is argued, not shown.

## R5. Lazy shim and error mapping

`diag/gen.py` generates a shim with one function per instance the program
uses, each preceded by `// @pv <Proverb span>`, builds it with
`--message-format=json`, and maps each error's primary span to the nearest
preceding marker. An instance that fails a Rust bound (`IndexMap<f64, u32>`:
`f64` is not `Hash`) reports as

    app/src/index.prvb:40:9: error: the method `insert` exists for mutable reference `&mut IndexMap<f64, u32>`, but its trait bounds were not satisfied

An error outside the shim's source would be a bridge bug and is reported as
one. The message is rustc's; a real implementation rewrites it in Proverb
terms (the bound, the type argument, the use site).

## R6. Costs and environment

| Step | Time |
|---|---|
| rustdoc JSON, cold, including checking dependencies | regex 3.9 s, serde_json 2.2 s, tokio (`full`) 5.7 s |
| rustdoc JSON size | regex 1.4 MB, serde_json 1.5 MB, tokio 5.2 MB |
| shim rebuild after adding a function, dependencies cached | 0.6 s without LTO, 6.3–6.8 s with thin LTO and one codegen unit |
| shim with only indexmap, rebuild | 0.1–0.25 s |

- rustdoc JSON works on stable with `RUSTC_BOOTSTRAP=1`. The format is
  versioned (57 here) and changes between releases, so the generator must
  support exactly the toolchain it pins.
- Thin LTO dominates incremental builds. Debug builds should link the shim
  without LTO, and LTO should only be enabled for release builds.
- `rustup target add` failed here: the sandbox's proxy refuses
  `static.rust-lang.org`. Toolchain pinning that downloads on first use
  fails in locked-down networks (corporate proxies, CI without egress). The
  tool needs an offline path: use an installed toolchain whose rustdoc format
  it supports, and say exactly what is missing otherwise.

## R7. What the Proverb linker would face

The development linker (PR #91) links static PIE executables from plain
relocatable objects and sends archives, dynamic imports, TLS, unwind/debug
records and BSS to the system linker. The shim archive has all of them: 373
objects; 67 symbols from libc and libgcc_s (`malloc`, `pthread_key_create`,
`dl_iterate_phdr`, `_Unwind_*`, `__tls_get_addr`); TLS relocations (GD, LD,
DTPOFF); `.eh_frame` and `.gcc_except_table`; 22 COMDAT groups; 221 weak or
IFUNC symbols; GOT and absolute relocations. A program that uses any Rust
crate falls back on every link: about 80 ms with GNU ld (47 ms with lld after
stripping debug info from the archive), against single-digit ms for the
native path.

Built as a shared library instead (`cdylib`), the shim is linked by the system
linker only when the shim changes, and keeps all of that inside it. It exports
only the shim's `#[no_mangle]` functions (3 here). A program with a
freestanding `_start` (as Proverb's startup object: no `__libc_start_main`)
linked against it runs, panics abort as before, and needs only `PT_INTERP`,
one `DT_NEEDED`, and one `R_X86_64_JUMP_SLOT` per shim function. Linking
the program against the `.so` takes ~20 ms through `cc` (mostly driver
overhead); run time is unchanged within noise. Release builds can still link
the shim statically.

## Not tested

- Cargo resolution recorded in `Proverb.lock` and restored with `--locked`
  (low risk: it is a copy of `Cargo.lock`).
- Two semver-incompatible versions of one crate in a program (cargo supports
  it; the bridge must name types by crate and version).
- Proc-macros and `build.rs` outputs that generate public API
  (`include!(concat!(env!("OUT_DIR"), ...))`): rustdoc sees the generated
  items, so they should bridge like others.
- The language server running the binding steps (1–4) on every edit.
