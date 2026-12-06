# Development build and linker checklist

This is the shared implementation order for [RFC 0012](https://github.com/nikhilgarg28/proverb/pull/90) and [RFC 0013](https://github.com/nikhilgarg28/proverb/pull/92). Check an item when its exit test runs. The engineering log holds measurements and proof limitations.

- [x] Bootstrap the Proverb byte kernel, check the scalar write contract, exercise range and slab edges, independently audit ELF PC32 fields, and run a cached-object workload against system linkers.
- [x] Build and warm-link freestanding x86-64 Linux programs. Move a callee, execute both generations, and reject corrupted output. Retain platform fallback.
- [x] Measure cold, unchanged, body, private function/type, public header and source-line edits. Compare warm and clean executables for a repeatable edit sequence.
- [x] W10: record edit costs, recomputations and source-stage hit work in versioned JSONL. CI retains the history record, including cfg flips and hosted-test environment changes.
- [x] Replace 5 ms test-child polling with timed blocking waits and bind each child outcome to its invocation with a nonce (W8/W9).
- [x] W3: recompute package source artifacts, core-check outcomes and partitioned native objects. CI compares diagnostics on rejected edits, executable bytes and behavior on accepted edits, plus a wrong-object receipt mutation.
- [x] W5: link checked native module objects directly from content-addressed cache paths.
- [x] W5: use the executing Linux inode and boot identity in local cache keys, retaining the content hash fallback.
- [x] W5: reuse dependency-checked hosted development executables and share one codegen pool across cached-object modules and their functions.
- [x] W9: isolate the standard host tool environment, preserve custom CC wrapper environments, and track GNU and Apple linker dependency records including ld64 negative lookups. Native macOS cache performance qualification remains in the target milestone.
- [x] Emit a logical module identity in each partitioned ELF development object. Insert a module before two others in a separate checkout and verify three of four module receipts hit and the executable still runs.
- [ ] W1: share stable crate/module/item identities across types, elaboration, core and native caches, with insertion and anonymous-item tests.
- [ ] W2: record positive and negative queries, trait/impl selection, embedded lowerings, opened proof definitions, referenced core declarations and external ABI dependencies.
- [ ] W11a: version each stage by its implementing crates, schema, toolchain and dependencies. Change one implementing crate and verify only that stage and affected consumers miss.
- [x] Retain whole-frontend outputs across input revisions in a local hash-addressed blob store. Verify A → B → A → B frontend hits and recovery from a damaged blob.
- [x] Retain parsed source across edits, version test discovery by its existing input key, and reuse a previously built filtered executable after switching test selections. Exercise undo, focused tests and suite reuse through the CLI.
- [x] Retain versioned local runtime and source-overlay core-check receipts. Reuse historical receipts on undo, and validate them against current definitions through the ordinary checker.
- [ ] W11: benchmark small-entry backends, move stage artifacts and linker generations into an immutable store, and retain multiple input-key revisions. Exercise edit/undo and branch switches, namespace deletion, pinned generations, off-path size-budget trimming and local-only proof receipts.
- [ ] W12: canonicalize resolved binders and references, retain semantically relevant names, transfer identities for unambiguous exact-content renames/moves, and expose hidden identity symbols alongside readable names. Test ambiguity, changed bodies, private and external names and module moves.
- [x] W10 extension: measure undo, branches, renames and moves alongside store size and recomputation counts in the benchmark history.
- [x] Store lowered bodies and structural match-proof paths in a binary module archive, compare decoded lowerings structurally in the warm oracle, and open independent module archives concurrently.
- [ ] W4/W5: derive downstream revisions without rebuilding, decode on demand, use per-module binary archives, and erase and prepare per item. Measure the 1.25× single-body/no-edit target.
- [x] W6: expose codegen verification, retain it in CI, differential tests and release, and qualify the development default. Retain runtime IR verification until per-item erasure has qualified.
- [x] Prove sorted-extent bounds and pairwise disjointness, equal-width slot alignment, empty-page reclassification and bounded byte-patch framing in Lean. Compare the native snapshot reader and compiled Proverb predicate against 400 model cases.
- [ ] ELF storage: prove disjoint ownership, reclassification, alignment, bounded plan framing and safe reconstruction of permissions from serialized state. Mutate stale slots and overlapping placements.
- [x] Force code and data moves with 24 independent referrers and validate receipt counts and execution.
- [x] Preserve unchanged module virtual extents on growth, reuse holes, reject corrupt placement and independently audit earlier stub generations after the set of canonical symbols changes.
- [ ] ELF warm link: deterministic persistent section placement, indexed reverse dependencies, versioned generation-bound metadata, crash/concurrency tests, large sections and stub overflow. Force high-fanout code/data moves and reachability changes.
- [x] Independently check ELF section file mappings, canonical reference placement, fixed header fields and padding. Reject mutations to the header, a page gap and the unused tail of a forwarding stub.
- [ ] Compiler handoff: deterministic object index and compiler delta input. Compare each path byte-for-byte from the same base. Complete verifier mutation coverage of synthesized bytes, permissions and missing dependencies.
- [x] W8 stage A on Linux x86-64: supply a native launcher and emit its relative dispatch table. Validate the nonce and numeric report through the existing process harness.
- [ ] W8: emit native child launcher and selection table, qualify hosted filtered tests and standalone report-channel behavior. Move the launcher to std::test after the entry/report protocol and I/O trust boundary are settled.
- [ ] W7: item-relative line positions, line tables by default, opt-in variable locations, split DWARF, Mach-O debug map and Windows PDB policy. Exercise backtraces and debugger launch.
- [x] Run the Apple Silicon clone/patch/sign/execute spike in native CI with overlapping generations.
- [ ] Target qualification: Mach-O arm64 unwind/fixups/veneers and PE/COFF relocations, unwind and executable sharing. Test overlapping generations on each OS.
- [ ] Driver policy and qualification: time clean/incremental/platform paths, copy vs clone, startup, teardown, bytes and disk usage on growing applications, branch switches, proof-only edits and filtered tests. Log fallback rate and reasons. Tune selection with hysteresis and promote defaults only on qualifying targets.
