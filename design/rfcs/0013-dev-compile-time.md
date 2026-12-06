# RFC 0013: Development edit-loop compile time

- **Status:** draft
- **Issue:** issues/dev-compile-time.md
- **Supersedes:** none

## Summary

Make the development build and test loop do work in proportion to an edit.
The proposal covers eight areas:

- stable identities in cache keys;
- identities that survive renames and moves;
- recorded per-item dependencies in place of program-wide environment hashes;
- cache hits that cost much less than recomputation;
- a content-addressed build store that keeps earlier versions, with bounded
  retention, so undo and branch switches are cheap;
- removal of fixed per-build costs;
- development defaults for Cranelift verification and debug information;
- a test launcher that needs no C compiler;
- dependencies compiled once into signature artifacts, and code generated
  only for what is reachable from them;
- the front end of each file cached on its own;
- test results reused when nothing they depend on changed.

This is a toolchain proposal. It adds no trusted declaration, and changes
one rule: `test.cache`, for reused test results (W16). It brings the implementation in line with the accepted
[compile-time record](../performance.md) ("an item's results are stored under
a hash of its text and of the declarations it uses") and with the edit/run
loop of [RFC 0006](0006-code-organization.md). It complements RFC 0012 (PR
#90), which covers the link. This RFC covers everything before the link, the
store the link's generations can live in, and the test launcher. The
measurements below come from the
[edit-scenario spike](../../spikes/edit-scenarios/README.md); no compiler code
changes in this PR.

## Motivation

A generated package of 40 modules, each with one struct and 50 functions,
was built at `1bbdbd7` with the Cranelift backend. Each edit changed module
`m5`, and for the renames also the paths in `m6` and `main.prvb` that refer
to it. It was applied on a warm cache, measured, then reverted and measured
again. Totals are medians of three runs on a shared two-vCPU VM and moved by
about a fifth between runs; the counts of recomputed items were identical in
every run.

| Edit | Total | Typed bodies | Lowered bodies | Core checks | Module objects | Cranelift functions |
|---|---|---|---|---|---|---|
| Cold | 286 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 41 / 41 | 2,002 / 2,002 |
| None | 94 ms | – | – | 0 / 2,001 | 0 / 41 | 0 |
| One body | 194 ms | 1 / 2,014 | 1 / 2,001 | 1 / 2,001 | 1 / 41 | 1 / 50 |
| Add a private function | 353 ms | 2,015 / 2,015 | 2,002 / 2,002 | 1 / 2,002 | 41 / 41 | 1,702 / 2,003 |
| Add a private struct | 364 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 41 / 41 | 1,666 / 2,002 |
| Name one public result | 197 ms | 2 / 2,014 | 2 / 2,001 | 0 / 2,001 | 0 / 41 | 0 |
| Rename one public function | 273 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2 / 2,001 | 41 / 41 | 0 / 2,002 |
| Rename one module | 258 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 41 / 41 | 0 / 2,002 |

Each cell is recomputed over total. Reverting each edit, which returns to a
state the cache has already seen, cost:

| Revert of | Total | Typed bodies | Lowered bodies | Core checks | Module objects |
|---|---|---|---|---|---|
| One body | 205 ms | 1 / 2,014 | 1 / 2,001 | 1 / 2,001 | 0 / 41 |
| Add a private function | 245 ms | 1,976 / 2,014 | 1,967 / 2,001 | 0 / 2,001 | 0 / 41 |
| Add a private struct | 222 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 0 / 41 |
| Rename one module | 226 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 0 / 41 |

Six things follow.

1. **Adding, renaming or moving an item recomputes almost everything.**
   `Revisions::new` in `types/src/replay.rs` hashes every item's name, kind,
   visibility, module and file, plus the header of every declaration that is
   not a function, into one environment hash. Every body revision includes
   it. The module object key in `cranelift_objects` includes every function's
   name and signature and every type. The core-check memo in
   `core/src/check_memo.rs` includes every struct, enum, logical definition
   and static. Adding a private function or struct costs more than a cold
   build. The elaborator's proof cache chains every admitted logical
   definition in order, so an edit to one definition invalidates every proof
   admitted after it. Even with precise keys, a rename or move changes the
   path-based names that callers' objects and core declarations refer to.
2. **Reverting redoes the work.** The type-checking and elaboration archives
   keep one version per item, the core-check memo keeps only the receipts of
   the last build, and the whole-frontend memo is a single file. Returning to
   a state the cache has seen therefore recomputes it. Module objects are
   files named by their input key and are never overwritten, so every revert
   reused all 41. That is the behaviour this RFC wants from every stage.
3. **A cache hit costs about as much as recomputing.** With 2,000 of 2,001
   items reused, the one-body edit still spent 31 ms elaborating, 32 ms in
   source proof scopes and 12 ms type checking. A cold build spent 32, 37
   and 18 ms. The core-check memo computes each key by serializing the
   item's body to JSON, and the elaborator decodes JSON for every reused
   body. The one-body edit costs two thirds of a cold build.
4. **Some work runs on every build.** A build with no edit spent 26 ms
   linking, 14 ms in the core-check stage with every item reused, 12 ms
   reading the whole-program frontend memo (1.25 MB of JSON here), 7 ms
   identifying the compiler (which hashes the 25.6 MB `proverb` binary), and
   about 7 ms erasing and verifying the whole program. Module objects are
   emitted one module at a time; each module is parallel only within itself.
5. **Nothing is ever trimmed.** After the 16 builds of one scenario run the
   cache held 9.8 MB in 440 files, and no code deletes cache entries. Every
   rebuild of the compiler starts a new `v1/<context>` directory and orphans
   the previous one.
6. **Internal verification is on in every development build.** `native_isa`
   sets `enable_verifier=true`. In a separate comparison, a local build with
   it off cut the codegen stage on the cold build from 74.5 to 55.8 ms
   (median of three).

The test loop has its own costs. With the same modules and 20 `#[test]`
functions, `proverb test` compiled the C launcher with `cc` in 46 ms and
linked in 23 ms. Setting one unrelated environment variable compiled the
launcher again (18 ms) and relinked (25 ms), because
`testing_artifacts.rs` keys C artifacts on the whole environment. Off Linux
those artifacts are never cached. The 20 trivial tests spent 92 ms of worker
time executing, about 4.6 ms each, because `child()` polls the child process
with 5 ms sleeps.

## Design

### Stable identities

Cache keys and stored artifacts name items by a stable identity rather than
by numeric `ItemId`, `FnId` or type IDs, which remain per-process indices
mapped from identities when artifacts load. On first sight an identity
derives from the crate instance, module path, item name, and a disambiguator
for nested and anonymous items that does not number unrelated declarations.
This is the naming RFC 0012 uses for symbols. Adding an item then changes its
module's index and nothing else. The next section lets an identity outlive
its path.

### Identities that survive renames and moves

An item has three distinct names:

| | What it is | Used for |
|---|---|---|
| Symbol name | Path-based and readable | Debuggers, backtraces, exported and system-linked symbols |
| Persistent identity | Derived from the path on first sight, then inherited | Cache keys and RFC 0012's stubs and reverse references |
| Content key | Hash of the resolved, name-free form | Deciding whether an artifact can be reused |

The content key hashes the item after name resolution. Binders (parameters,
locals, pattern variables) are numbered by position, and each reference to
another item is that item's persistent identity plus its interface revision
(signature and contract, not body). Names go to a side table used only for
diagnostics, debug information and symbol tables.

When a declaration disappears and one with an identical content key appears
in the same build, anywhere in the program, the new one inherits the old
persistent identity. This is rename and move detection, as in git. A
caller's object refers to the callee through a hidden symbol derived from
the persistent identity; the defining object exports both that symbol and
the readable one, so system linkers still work. The change set given to RFC
0012's linker records "identity X is now named g" and keeps the stub.

Renaming a function with N callers then costs re-parsing and re-resolving
the N call sites and recomputing their keys. Every check, code generation
step and link step is a hit, and only the defining object's symbol table
changes. A module rename or move is the same, applied to every item in the
module.

Some names carry meaning and stay in keys: field names, which are accessed by
name; named results and `needs`/`gives` entries, normalised as binders where
they are binders; `extern` C names; and every name a macro reads, including
`$ident` splices, generated names and `attrs` checks. A rename combined with
an edit, or two declarations with the same content key, yields a new
identity, which is correct and only slower.

A hash of the definition's content is not used as its symbol. A body edit
would then rename the symbol, change every caller's object and churn RFC
0012's stubs; and since a caller's content includes its callees' identities,
the change would spread up the call graph. A hash of the signature alone is
not unique.

Persistent identities depend on the edit history of a warm cache. A clean
build derives every identity from its path, and release builds are always
clean, so released artifacts stay reproducible. Incremental layout under RFC
0012 already depends on history in the same way.

Keys whose collision could make the checker accept the wrong program, such
as check receipts and proof keys, keep 256-bit BLAKE3. Identity-derived
symbol suffixes may use 128 bits, because a collision there is a duplicate
symbol and fails the link.

### Recorded dependencies

Each item's key covers its own content key and the revisions of what it
actually consulted. Dependencies are recorded by the query that performs the
lookup, so a stage cannot consult something without depending on it.

| Stage | Today | Proposed dependency |
|---|---|---|
| Type checking | Program-wide layout and non-function headers | Headers of named items and types; name lookups including negative ones; traits in scope and impl selection |
| Elaboration | Body revision and callee names | As type checking, plus the lowered forms it embeds |
| Proof cache | All admitted definitions, in order | Definitions the proof opens. The explicit `unfold!` proposed in RFC 0008 makes these syntactic |
| Core-check memo | All structs, enums, logical definitions and statics | Core declarations the item references |
| Module objects | Every function signature and every type | The module's functions and the ABI of what they reference |

Non-function declarations get header revisions of their own, as functions
already do. A body depends on a struct's fields only when it uses them.

Under-invalidation is unsound in this language: a stale receipt could
accept a program that a clean build rejects. Two checks gate this work.
`--verify-incremental` recomputes every item, compares the result with the
cached artifact and reports any difference. A CI job applies random edit
sequences, including renames, moves and reverts, to generated packages and
requires warm and cold builds to agree on diagnostics, core and objects.

### Cheap cache hits

A hit must not rebuild the item to compute its key. Downstream keys derive
from upstream revisions (the content key, already computed after resolution)
instead of serializing intermediate forms. Reused items are not decoded
until a later stage needs them. Hit-path artifacts use binary encodings that
can be read in place, so a hit from the store's memory map needs no decoding.
Whole-program artifacts rewritten on every edit (`frontend.json`, `core.json`,
`source-core.json`) are replaced by per-item entries in the store. The timing
report gains the time spent on hits per stage, so hit cost is measured, not
inferred.

The recommended acceptance criterion (W4) is that, on the scenario package, a
one-body edit costs no more than 1.25 times a build with no edit.

### A content-addressed build store

Every stage's artifacts, and RFC 0012's generations, live in one store with
three parts:

- **Blobs**: `hash(bytes) → bytes`. A blob is written once and never changed.
- **Index**: `(stage, input key) → blob hash`. An item has one entry for each
  input state it has been built in, and nothing is overwritten.
- **Manifests**: each build writes a small manifest listing the index entries
  it used, then moves the `latest` pointer for its (package, target,
  profile, build or test) to it. An RFC 0012 generation is a manifest.

Writes go in that order: blob, index entry, manifest. A reader treats a
missing entry, or a blob that does not match its hash, as a miss.

This gives these protections:

- **Undo, revert and branch switches** find their earlier states indexed and
  cost about the same as a build with no edit.
- **Torn and corrupt writes** are detected, because the hash is the name.
- **Concurrent builds** (an editor's checker, a terminal build, test runs)
  share the store safely. Blobs are immutable and writing one twice is
  harmless, so only manifest pointers need an atomic update. Today two
  builds that rewrite `core.json` lose one build's receipts.
- **Crashes without fsync** leave only unreferenced blobs, since nothing is
  referenced before it exists. A fault in the store, including a fault in
  trimming, costs recomputation and never a wrong result.
- **Artifacts in use**, such as a running test executable or one open in a
  debugger, are never overwritten.
- **Artifacts from a faulty compiler** stay in that compiler's namespace and
  can be dropped by namespace or by stage.

It does not protect against a key that omits a dependency; the store returns
the stale artifact faithfully, which is why `--verify-incremental` gates the
dependency work. Stage outputs must be deterministic, or identical inputs
produce different blobs and verification reports differences. Verdicts, such
as check receipts, are only ever read from the local store. Only artifacts
the checker re-checks, such as proof terms, may later come from a store
shared across machines.

**Storage.** Large blobs (objects, executables, debug sidecars, RFC 0012
sidecars) are files named by their hash, so the linker reads them in place
and they can be cloned and mapped. Small artifacts, the index and manifests
go in one embedded key-value store. Files alone handle large blobs well but
thousands of small entries badly: each costs an open and a rename, slowest on
NTFS with scanning, and a 4 KiB block, and trimming must walk directories.
The current per-module archives already pack small entries; a store adds
versions and trimming. The backend is chosen by a benchmark of one file per
entry, packed append-only segments, LMDB, redb and SQLite, run with the edit
scenarios on ext4, APFS and NTFS. It must allow access from several
processes until a resident server owns the store, support reads in place,
survive crashes and run on Windows. The `SourceCache` trait becomes the
store's interface: get, put and roots.

**Retention and trimming.** The live set is everything reachable from the
last K manifests for each (package, target, profile, build or test), plus
generations pinned by running tests or debuggers under RFC 0012. K sets how
far back undo and branch switches stay cheap. An entry's last use is the
newest manifest that references it, so reads write nothing. Above a size
budget, the oldest manifests expire first and the latest never does. The
store keeps a running size total, so no build walks directories. Mark and
sweep runs off the critical path: after a test launches, when a resident
server is idle, or under `proverb cache gc`, in bounded slices. A sweep never
deletes entries created after it started. When the compiler identity
changes, the old namespace's manifests expire together and its storage is
deleted in one operation.

Stage outputs may be keyed by the version of the stage that produced them,
meaning a hash of the crates implementing it, instead of the whole compiler.
Changing the linker then leaves type-checking artifacts valid. This matters
most while the compiler itself is being developed.

### Fixed per-build costs

- **Compiler identity.** Identify the compiler by a build ID embedded at
  compile time, or by path, size, modification time and inode with a hash as
  fallback, instead of hashing the binary on every invocation.
- **Unchanged links.** When every object and link input is unchanged, reuse
  the previous executable instead of linking. RFC 0012 takes this over once its
  linker exists.
- **Parallel emission.** Schedule every function needing codegen, across all
  modules, on one pool, then assemble module objects.
- **Objects in place.** Link cached objects from their immutable store paths
  instead of copying them into scratch on every build.
- **Erasure and preparation per item.** Erase and verify only items whose
  inputs changed, as the core check already does.

### Verification and debug information in development builds

**Verifiers.** The Cranelift verifier is off by default in development
builds. It stays on in the compiler's own tests, `cargo xtask diff-run`, CI,
release builds, and under a `--verify-codegen` flag. The runtime IR verifier
in `codegen::verify` costs about 2 ms here and stays on until erasure is per
item, when it runs only on changed items. Both are internal consistency
checks. Neither appears in [the trust model](../TRUST.md); `trusted.backend`
already covers code generation.

**Debug information.** Development builds have frame pointers and no unwind
information today, and emit no DWARF. When debug information is added:

- The development default is line tables. Variable locations are opt-in.
- Cached code and debug artifacts store positions relative to their item, so
  inserting a line above a function does not regenerate it. Absolute positions
  are applied when the artifact is emitted.
- Debug information stays outside the executable image: split DWARF on ELF,
  a debug map to the cached objects on Mach-O, and the PDB policy RFC 0012
  sets for PE/COFF. The image stays small and the incremental linker never
  relocates debug sections.

### A test launcher without a C compiler

The test runner has two parts. The parent, in the driver, schedules tests,
spawns one process per test, enforces timeouts and captures output. It stays
in Rust. The child-side launcher is the generated C `main` in `testing.rs`.
It reads a test index, calls the test's entry through the table and writes a
result frame. It is compiled with `cc` and is the only C left on the
Cranelift test path.

**Stage A: an emitted launcher.** The compiler emits the launcher the way it
already emits the test table (`emit_address_table`). The C backend emits it
as part of the generated C. The frame protocol is unchanged. This removes the
`cc` compile and its environment-keyed cache. Until RFC 0012's linker exists,
the link still uses `cc`.

**Stage B: the launcher in Proverb.** The launcher becomes Proverb source in
`std::test`, compiled and cached like the rest of `std`. Every input to a
Proverb test executable is then a Proverb object or the C runtime, which RFC
0012's linker supports directly. This depends on two things not yet decided:

- an entry that receives the selected test and a way to report, which is the
  entry protocol proposed in RFC 0003 (PR #46);
- writing the frame, either through `std` I/O or through trusted C imports.
  Trusted imports need a C compiler under `trust.import.check` unless `std`'s
  import blocks are checked when the toolchain is built.

In both stages the parent passes a per-run nonce that the frame must echo.
The parent judges the outcome, and a missing or malformed frame is a
failure, as today. A miscompiled launcher therefore cannot report a pass by
accident.

**Waiting and keys.** The parent waits for each child with a blocking wait
and a timer instead of 5 ms polling. Until the launcher compile is gone and
RFC 0012 replaces `cc` linking, C artifacts are keyed by their dependency file
and a fixed list of the environment variables `cc` and `ld` read, and are
cached on macOS (with `ld64`'s `-dependency_info`) as well as Linux.

### Dependencies, files and test results

Ideas from Go and Zig that apply to every build, measured against what the
compiler does today.

- **W13: signature artifacts for dependencies.** Every compile resolves and
  type-checks `std` from source, about a thousand lines of declarations,
  before the package's first line; so does every dependency. A dependency
  checked once writes its crate signature (`mod.signature`): declarations,
  layouts, contracts and implementation-index entries, keyed by its inputs
  in the store. Importers read the signatures of their direct dependencies
  and of what those re-export, never the source. This is Go's export data.
  A build with no edit outside the package then does no work for its
  dependencies at all.
- **W14: code generated only for what is reachable from dependencies.** In a
  development build, a dependency's functions are lowered and generated only
  when reachable from the package's entry points, tests or exports, as
  Zig analyses lazily. The package's own items are still all checked: an
  error in unused code of the package is still reported. Dependencies are
  checked when they are built, so nothing goes unchecked; `std` then costs in
  proportion to what is used.
- **W15: each file's front end on its own.** Parsing, configuration
  selection and the lowering of syntax that needs no other file are cached
  per file, by the file's text and the configuration predicates it
  evaluates, and run in parallel before resolution, as Zig lowers each file
  to its intermediate form. Resolution and type checking then read cached
  per-file forms; with RFC 0014's group scheduling they proceed group by
  group of modules.
- **W16: test results reused.** `test.cache` today reuses checking and code
  but runs every test again. A test whose executable code, the code it
  reaches, its inputs and its configuration are unchanged reports its
  previous result, marked as cached; `--rerun` runs it anyway. A test that
  reads files, the environment or the clock declares those inputs or is
  never cached. This is Go's test cache. It revises the last sentence of
  `test.cache`.

RFC 0012's linker patches changed functions into the existing executable,
as Zig's incremental backend does; nothing more is needed here for that.

### Measurement

`cargo xtask bench` gains the edit scenarios: no edit, one body, add a
private function, add a private type, one public signature, rename a public
function, rename a module, a cfg flip, and a revert after each; and for
tests, an unrelated environment change. It records recomputed counts, hit
time, stage times and store size. The spike's scripts are rewritten as that
xtask in a build PR. These scenarios extend RFC 0006's acceptance list
without changing it.

## Rules

| Rule | Examples |
|---|---|
| `test.cache` | `litmus-packages/test-cache/pure-test.accept.json`. Reuse across invocations is not a property of one program's acceptance, so there is no rejected side; a driver test runs a test twice, then after editing a declared input, and checks which results are marked cached |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Impl selection and trait-in-scope lookups become recorded dependencies. Field names stay in content keys |
| Contracts, logic and proofs | Proof reuse depends on the definitions a proof opens. Stale reuse is a soundness bug, guarded by `--verify-incremental` and edit fuzzing. Check receipts are read only from the local store |
| Ownership and permissions | None |
| Erasure and runtime behavior | No change to what runs. Verifier policy changes where compiler bugs are caught |
| Modules, compilation and caching | The main effect. Enforces `design/performance.md` and RFC 0006's loop. Supplies RFC 0012 with persistent identities, renames in its change set, the changed-module set and a store for its generations |
| C interoperability | Stage A removes C from the Cranelift test path. Stage B's choice of I/O interacts with `trust.import.check`. `extern` names are never inherited or hidden |
| Diagnostics | Diagnostics use the names in the side table, which are the names the programmer wrote. Cached results never carry diagnostics, as today. Debug line tables improve backtraces |
| Trust model and Lean model | No change. A trusted import for stage B, or reading receipts from a shared store, would need an accepted record |

## Alternatives

- **Keep program-wide keys.** Sound and simple, but common edits cost more
  than a cold build.
- **Path identities only (W1 without W12).** Simpler and the same in warm
  and clean builds, but every rename or move recompiles and relinks its
  referencers.
- **A content hash of the definition as its symbol.** Unison identifies
  definitions this way and accepts that an edit makes a new definition. For
  an incremental compiler it turns every body edit into a rename that spreads
  up the call graph.
- **One version per item, as today.** Smaller, but undo and branch switches
  cost a rebuild.
- **Files only.** Workable with packed append-only segments, but that
  amounts to writing a storage engine: index rebuilds, compaction and
  coordination between processes.
- **A resident build server.** RFC 0006 anticipates a watch service. Keeping
  state in memory makes hits nearly free but does not fix invalidation, and
  every cold start still pays. Complementary; the store keeps artifacts
  memory-mappable so it can come later.
- **Verifiers always on.** About a quarter of Cranelift codegen time, paid on
  every edit to catch compiler bugs that CI and differential runs also catch.
- **Keep the C launcher with better keys.** Removes the spurious misses but
  keeps `cc` on the test path and a non-Proverb input for RFC 0012's linker.
- **Stage A only.** Removes `cc` without a language dependency but leaves test
  reporting outside the language and its tooling.

## Prior art

- rustc names definitions by stable path hashes across sessions, records
  query dependencies as queries run, and can verify cached results against
  recomputation:
  https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation-in-detail.html
- Salsa records dependencies at the query site: https://github.com/salsa-rs/salsa
- Unison identifies each definition by a hash of its syntax tree, keeps names
  as separate metadata and numbers variables by position, so renames are
  free: https://unison-lang.org/docs/the-big-idea
- Bazel's remote cache separates an action cache, from action hashes to
  results, from a content-addressable store of outputs:
  https://bazel.build/remote/caching
- Go embeds a build ID in its tools and binaries instead of hashing them for
  cache keys: https://pkg.go.dev/cmd/buildid
- Zig tracks dependencies per declaration for incremental compilation:
  https://mlugg.co.uk/posts/incremental-compilation-internals/
- Go compiles a package once into export data that importers read instead
  of its source, and caches test results by their inputs:
  https://pkg.go.dev/cmd/go#hdr-Build_and_test_caching
- Zig analyses only declarations reachable from the entry points, and lowers
  each file to its intermediate form independently of other files.

## Unresolved questions

The owner's choices are W1–W16 and W11a in
[the decision issue](../../issues/dev-compile-time.md), each with a
recommendation. W8 (the stage B launcher) also depends on the entry protocol
of RFC 0003.

Implementation sequence, each a build PR measured with
`cargo xtask bench --record` before and after:

1. Edit scenarios, reverts, hit time and store size in `cargo xtask bench`.
2. Fixed costs: compiler identity, unchanged-link reuse, parallel emission,
   objects in place, blocking test waits, environment keys, verifier policy.
3. A spike comparing store backends, then the store with retention and
   trimming.
4. Stable and persistent identities: types, then elaboration, core memo and
   objects.
5. `--verify-incremental` and edit fuzzing in CI, before any dependency
   narrowing ships.
6. Recorded dependencies, stage by stage, each gated by step 5.
7. Cheap hits: derived keys and in-place binary artifacts in the store.
8. The emitted launcher (stage A).
9. Signature artifacts for `std` and dependencies (W13), then code
   generation by reachability (W14).
10. Per-file front-end caching (W15); test results reused (W16), with
    declared test inputs.
11. Debug information, together with RFC 0012's milestones.

Verification is by the recomputed counts in the scenarios, which are
deterministic, and by the verification mode and fuzzing in step 5.
