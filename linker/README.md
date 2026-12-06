# Proverb development linker

This independent package links executables from ordinary relocatable objects. The Proverb library operates on slices, slot bitmaps and integer addresses. A Rust host reads objects, places sections, resolves names, emits the image and publishes the executable. The host uses the compiled Proverb library for size classes and independent relocation checks.

## Build and run

From the repository root on Linux x86-64, with Rust and GNU binutils installed, run the following. These paths assume Cargo's default target directories.

```sh
(cd compiler && cargo build --locked --release -p proverb-driver)
export PROVERB="$PWD/compiler/target/release/proverb"
cargo build --locked --release --manifest-path linker/host/Cargo.toml
export PROVERB_LINK="$PWD/linker/host/target/release/proverb-link"
"$PROVERB" test --manifest-path linker/Proverb.toml --lib
python3 linker/tests/native.py "$PROVERB" "$PROVERB_LINK"
```

On Apple Silicon, use the same compiler and host build commands with Xcode Command Line Tools installed. The host bootstraps the Proverb library through C and defaults to the ARM64 Mach-O target. Run `python3 linker/tests/macho_native.py "$PROVERB_LINK"` to verify signing, execution and generation recovery on macOS.

Use `proverb build --dev-linker auto`, `proverb run --dev-linker auto` or `proverb test --dev-linker auto` for eligible Cranelift development executables on Linux x86-64 and Apple Silicon. The system linker is the default and handles release and C codegen, as well as macOS builds with an explicit `MACOSX_DEPLOYMENT_TARGET`. A missing linker or unsupported input uses the system path. A verification disagreement fails the build before publication.

For a freestanding entry, give the standalone tool the ordered object files. An optional `--cache-dir` retains generation images, module extents and canonical stub slots. `--previous` allows reuse of relocated sections and filesystem cloning. `--stats` reports reused objects and publication bytes. Use the same cache for an audit of a generation built with persistent stub slots.

```sh
"$PROVERB_LINK" --audit --stats --cache-dir .link-state --previous demo -o demo start.o app.o
"$PROVERB_LINK" --check-image demo --cache-dir .link-state start.o app.o
```

## Supported inputs and reuse

The current writer supports static PIE, local and strong symbols, ordinary text, read-only and initialized data, and signed PC-relative 32-bit relocations. A small startup object calls the Proverb entry when invoked by the driver. Dynamic imports, archives, TLS, unwind/debug records, nonempty BSS and unknown section semantics use the platform link path. The standalone `--fallback LD` supports freestanding static links. The driver retains its original hosted link command.

Compiler-generated fatal checks use a private direct call in the standalone executable. On Linux the startup object writes the shared diagnostic and raises `SIGABRT`. The hosted fallback links a small adapter for that same call. Its symbol includes the diagnostic table digest so a stale standalone linker falls back through ordinary symbol resolution.

A generation's module index maps relocation inputs to the sections' offsets in that executable. The inputs cover the original object bytes, the actual linker/verifier executable, the sections' virtual addresses and the addresses of imported or canonical symbols. Reusing sections from the previous executable still requires an independent image audit. One shared executable arena provides stable canonical addresses. Internal direct calls use a local body symbol. Candidate images publish by renaming a fresh inode on the destination filesystem. Existing processes can finish on the previous inode.

The x86-64 ELF writer preserves virtual extents by module identity, section spelling and permission class. Each executable digest identifies its placement and stub-slot snapshots. A growing section can move into a hole or extend its arena while neighboring sections retain their addresses. An invalid placement snapshot or excessive fragmentation triggers fresh placement. A changed link materializes the full candidate image. The driver identifies manifest modules by crate route and logical module path in a versioned, non-loadable ELF section. Ordinary objects without this section use the input ordinal. Reordering those objects can cause extra misses.

The driver can request an ordered list of objects by their BLAKE3 digests. An exact match to an audited executable satisfies that request without opening its backing objects in the linker. The driver still validates cached module blobs before making the request. On a body edit it can stream newly emitted module objects from memory. Each stream names the previous executable by digest. At a full link, the linker records the ranges of compiler-indexed sections that are at least 32 bytes. When preparing a delta, the driver hashes candidate ranges from the edited module to find matches in the predecessor. Other section data, relocations, symbols and object headers travel literally. Each reconstructed object must match the requested content digest. Missing base, damaged frame, or invalid order triggers the ordinary file path. An explicit audit rechecks the candidate against all current inputs. System linking continues to use the normal ELF objects.

An audited ELF generation can also retain a recipe bound to its exact input digests and image. For compiler-indexed objects, the linker copies edited payload bytes when headers, section metadata and relocation fields agree. For ordinal-identified objects without canonical stubs, the linker can also handle growth or shrinkage within an existing section slot. It preserves the executable's loader mappings and exported addresses, resolves imports against the recorded bindings, and independently verifies the changed sections and relocation sites. Digest-addressed replay opens only edited objects or reads them from the delta stream. Changes outside those conditions and unavailable evidence use the full linker. `--audit` rebuilds and checks every object and mapping.

The driver stores link generations under `target/proverb-cache/linked-v1` by selected root target and configuration. This preserves state across driver replacements and changes to the dependency graph. The linker still checks its own revision, startup, entry and input objects before restoring an audited image.

The standalone Linux host also has an explicit AMD64 PE clean-link path. Run `proverb-link --target x86_64-pc-windows-msvc --entry ENTRY -o OUTPUT.exe OBJECTS...` for freestanding code, read-only data, initialized and zero-filled writable data, image-base relocations for data pointers, and version-one AMD64 unwind records using small or large stack allocations and nonvolatile-register pushes. The driver continues to use the system toolchain for Windows. Compare the emitted sections with lld-link using `python3 linker/tests/pe.py "$PROVERB_LINK"`.

Run `proverb-link audit-macho-pages IMAGE` to check the primary ad hoc SHA-256 code slots of a thin ARM64 Mach-O executable. This diagnostic checks complete coverage of the prefix before the embedded signature, including the last partial page. macOS checks signing policy and runs the result. The Mach-O writer handles ARM64 calls, range-extension islands, page-relative instructions, read-only literals, initialized data with pointer rebases, selected libSystem imports, and compact-unwind records for simple leaf and frame-pointer functions. Use `proverb-link --target aarch64-apple-darwin --entry _main -o OUTPUT OBJECTS...` to emit an ad hoc signed PIE for macOS 11 or later. Private Proverb function symbols remain available for LLDB breakpoints and backtraces.

Use `proverb-link --target aarch64-apple-darwin --entry _main --check-image OUTPUT OBJECTS...` to check an existing image without publishing anything. This verifies the signature and compares the image against a full audited link from the ordered objects.

## Trimming historical native images

Run `proverb-link gc-generations CACHE_DIR MAX_BYTES [IMAGE ...]` outside the build loop. The budget counts private generation files in one linker cache. Collection retains the newest stored generation and the digests of any image paths supplied, even when those files alone exceed the budget. It removes older private copies and their link receipts first. Public executables, placement records and cached objects survive collection. The driver shares these private images for native test runner reuse. Requesting an evicted generation again reconstructs it from the input objects.

## Measuring changes

`tests/profile.py` changes two objects and compares exact-hit, edited and clean links. It uses BLAKE3's portable C implementation or compiles a multi-module Proverb fixture with Cranelift. Every sample runs the executable and checks the digest or exit status. It finds mold and Wild on `PATH` or accepts explicit `--mold` and `--wild` paths. All clean competitors retain the same input sections. Use `--module-copies` to scale either workload and `--reference-linker` to interleave edited links from two Proverb revisions. The phase report separates I/O, placement, audit, publication and cache maintenance. `tests/profile_tests.py` measures cold, unchanged, edited and filtered runs in two repository packages through the public CLI. Use `--compare-system` to interleave the two driver policies and report link outcomes and cache sizes for each.

Use `--require-wild-parity` to require a clean median at or below Wild's and a two-object edited median at or below half of Wild's clean median on the same objects. The report also includes the cost of seeding incremental state from a clean link. `--wild-phases` collects Wild's own nested timings in separate runs. `--require-2x` runs the broader edited-link comparison against the fastest clean median and requires both mold and Wild. Keep the independent audit and runtime checks in the comparison.

Use `--b3sum /path/to/b3sum` to measure digest-addressed cached links on the same inputs. The benchmark checks byte equality with a full audit from the same predecessor before it records timings.

On Apple Silicon, `tests/profile.py` with `--proverb` takes the ordered, digest-named object list from the driver's Mach-O linker invocation. It measures clean, seeded, unchanged and two-module edits against Apple `ld` on those same objects. The Apple Silicon job records a small native sample and publishes the JSON report.

```sh
python3 linker/tests/profile.py "$PROVERB_LINK" /path/to/BLAKE3/c --module-copies 1024 --b3sum b3sum --require-wild-parity
python3 linker/tests/profile.py "$PROVERB_LINK" --proverb "$PROVERB" --module-copies 96 --b3sum b3sum --wild-phases --require-wild-parity
python3 linker/tests/profile_tests.py "$PROVERB" --compare-system
```

The [engineering log](LOG.md) records measurements, proof coverage, encountered limitations and candidate library models. The [development linker RFC](https://github.com/nikhilgarg28/proverb/pull/90) defines the milestone exit criteria.

The explicit Mach-O and PE targets accept `--cache-dir DIRECTORY`, `--previous IMAGE` and `--stats`. An exact prior request restores a digest-checked private image. With `--content-addressed`, the stem of every input `.o` is its BLAKE3 digest and a hit can run with the objects offline. Mach-O accepts the linker's object and section delta frames. For same-size text edits, an audited recipe preserves relocated instructions and fingerprints their original values, all non-text bytes and object metadata. The linker can apply this recipe, re-sign the image and skip opening unchanged objects. Changed layout, fixups, or invalid recipes use a full link. Apple Silicon test runners retain a link predecessor for the same test selection. APFS can clone a private Mach-O cache image into a fresh inode for publication.
