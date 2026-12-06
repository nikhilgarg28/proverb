# RFC 0013: Development edit-loop compile time

- **Status:** draft
- **Issue:** issues/dev-compile-time.md
- **Supersedes:** none

## Summary

Make the development build and test loop do work in proportion to an edit.
The proposal covers six areas: stable identities in cache keys, recorded
per-item dependencies in place of program-wide environment hashes, cache hits
that cost much less than recomputation, removal of fixed per-build costs,
development defaults for Cranelift verification and debug information, and a
test launcher that needs no C compiler.

This is a toolchain proposal. It adds no language rule or trusted
declaration. It brings the implementation in line with the accepted
[compile-time record](../performance.md) ("an item's results are stored under
a hash of its text and of the declarations it uses") and with the edit/run
loop of [RFC 0006](0006-code-organization.md). It complements RFC 0012 (PR
#90), which covers the link. This RFC covers everything before the link and
the test launcher. The measurements below come from the
[edit-scenario spike](../../spikes/edit-scenarios/README.md); no compiler code
changes in this PR.

## Motivation

A generated package of 40 modules, each with one struct and 50 functions,
was built at `1bbdbd7` with the Cranelift backend. Each edit was applied to
module `m5` on a warm cache. Totals are medians of three runs on a shared
two-vCPU VM and moved by about a fifth between runs; the counts of
recomputed items were identical in every run.

| Edit | Total | Typed bodies | Lowered bodies | Core checks | Module objects | Cranelift functions |
|---|---|---|---|---|---|---|
| Cold | 258 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 41 / 41 | 2,002 / 2,002 |
| None | 86 ms | – | – | 0 / 2,001 | 0 / 41 | 0 |
| One body | 196 ms | 1 / 2,014 | 1 / 2,001 | 1 / 2,001 | 1 / 41 | 1 / 50 |
| Add a private function | 287 ms | 2,015 / 2,015 | 2,002 / 2,002 | 1 / 2,002 | 41 / 41 | 1,702 / 2,003 |
| Add a private struct | 353 ms | 2,014 / 2,014 | 2,001 / 2,001 | 2,001 / 2,001 | 41 / 41 | 1,666 / 2,002 |
| Name one public result | 234 ms | 2 / 2,014 | 2 / 2,001 | 0 / 2,001 | 0 / 41 | 0 |

Each cell is recomputed over total. Four things follow.

1. **Adding an item recomputes almost everything.** `Revisions::new` in
   `types/src/replay.rs` hashes every item's name, kind, visibility, module
   and file, plus the header of every declaration that is not a function, into
   one environment hash. Every body revision includes it. The module object
   key in `cranelift_objects` includes every function's name and signature and
   every type. The core-check memo in `core/src/check_memo.rs` includes every
   struct, enum, logical definition and static. Adding a private function or
   struct therefore costs more than a cold build. The elaborator's proof cache
   chains every admitted logical definition in order, so an edit to one
   definition invalidates every proof admitted after it.
2. **A cache hit costs about as much as recomputing.** With 2,000 of 2,001
   items reused, the one-body edit still spent 33 ms elaborating, 32 ms in
   source proof scopes and 13 ms type checking. A cold build spent 30, 33
   and 17 ms. The core-check memo computes each key by serializing the
   item's body to JSON, and the elaborator decodes JSON for every reused
   body. The one-body edit costs three quarters of a cold build.
3. **Some work runs on every build.** A build with no edit spent 21 ms
   linking, 14 ms in the core-check stage with every item reused, 12 ms
   reading the whole-program frontend memo (1.25 MB of JSON here), 6.5 ms
   identifying the compiler (which hashes the 25.6 MB `proverb` binary), and
   about 6 ms erasing and verifying the whole program. Module objects are
   emitted one module at a time; each module is parallel only within itself.
4. **Internal verification is on in every development build.** `native_isa`
   sets `enable_verifier=true`. A local build with it off cut the codegen stage
   on the cold build from 74.5 to 55.8 ms (median of three).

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

Cache keys and stored artifacts name items by a stable identity: crate
instance, module path, item name, and a disambiguator for nested and
anonymous items that does not number unrelated declarations. This is the
identity scheme RFC 0012 uses for symbols. Numeric `ItemId`, `FnId` and type
IDs remain per-process indices, mapped from stable identities when artifacts
load. Adding an item then changes its module's index and nothing else.

### Recorded dependencies

Each item's key covers its own text and the revisions of what it actually
consulted. Dependencies are recorded by the query that performs the lookup,
so a stage cannot consult something without depending on it.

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
sequences to generated packages and requires warm and cold builds to agree
on diagnostics, core and objects.

### Cheap cache hits

A hit must not rebuild the item to compute its key. Downstream keys derive
from upstream revisions (the body revision, already computed from source
text) instead of serializing intermediate forms. Reused items are not decoded
until a later stage needs them. Hit-path artifacts use binary encodings, as
typed bodies already do. Whole-program artifacts rewritten on every edit
(`frontend.json`, `core.json`, `source-core.json`) become per-module archives,
like the existing source archives. The timing report gains the time spent on
hits per stage, so hit cost is measured, not inferred.

The recommended acceptance criterion (W4) is that, on the scenario package, a
one-body edit costs no more than 1.25 times a build with no edit.

### Fixed per-build costs

- **Compiler identity.** Identify the compiler by a build ID embedded at
  compile time, or by path, size, modification time and inode with a hash as
  fallback, instead of hashing the binary on every invocation.
- **Unchanged links.** When every object and link input is unchanged, reuse
  the previous executable instead of linking. RFC 0012 takes this over once its
  linker exists.
- **Parallel emission.** Schedule every function needing codegen, across all
  modules, on one pool, then assemble module objects.
- **Objects in place.** Link cached objects from their immutable cache paths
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

### Measurement

`cargo xtask bench` gains the edit scenarios: no edit, one body, add a
private function, add a private type, one public signature, a cfg flip, and
for tests, an unrelated environment change. It records recomputed counts,
hit time and stage times. The spike's scripts are rewritten as that xtask in
a build PR. These scenarios extend RFC 0006's acceptance list without
changing it.

## Rules

None: process only.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Impl selection and trait-in-scope lookups become recorded dependencies |
| Contracts, logic and proofs | Proof reuse depends on the definitions a proof opens. Stale reuse is a soundness bug, guarded by `--verify-incremental` and edit fuzzing |
| Ownership and permissions | None |
| Erasure and runtime behavior | No change to what runs. Verifier policy changes where compiler bugs are caught |
| Modules, compilation and caching | The main effect. Enforces `design/performance.md` and RFC 0006's loop. Supplies RFC 0012 with stable identities and the changed-module set |
| C interoperability | Stage A removes C from the Cranelift test path. Stage B's choice of I/O interacts with `trust.import.check` |
| Diagnostics | Cached results never carry diagnostics, as today. Debug line tables improve backtraces |
| Trust model and Lean model | No change. A trusted import for stage B would need an accepted record |

## Alternatives

- **Keep program-wide keys.** Sound and simple, but common edits cost more
  than a cold build.
- **A resident build server.** RFC 0006 anticipates a watch service. Keeping
  state in memory makes hits nearly free but does not fix invalidation, and
  every cold start still pays. Complementary; artifacts should stay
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
- Go embeds a build ID in its tools and binaries instead of hashing them for
  cache keys: https://pkg.go.dev/cmd/buildid
- Zig tracks dependencies per declaration for incremental compilation:
  https://mlugg.co.uk/posts/incremental-compilation-internals/

## Unresolved questions

The owner's choices are W1–W10 in
[the decision issue](../../issues/dev-compile-time.md), each with a
recommendation. W8 (the stage B launcher) also depends on the entry protocol
of RFC 0003.

Implementation sequence, each a build PR measured with
`cargo xtask bench --record` before and after:

1. Edit scenarios and hit time in `cargo xtask bench`.
2. Fixed costs: compiler identity, unchanged-link reuse, parallel emission,
   objects in place, blocking test waits, environment keys, verifier policy.
3. Stable identities: types, then elaboration, core memo and objects.
4. `--verify-incremental` and edit fuzzing in CI, before any dependency
   narrowing ships.
5. Recorded dependencies, stage by stage, each gated by step 4.
6. Cheap hits: derived keys, binary artifacts, per-module archives.
7. The emitted launcher (stage A).
8. Debug information, together with RFC 0012's milestones.

Verification is by the recomputed counts in the scenarios, which are
deterministic, and by the verification mode and fuzzing in step 4.
