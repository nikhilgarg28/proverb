# RFC 0012: Incremental native development linking

- **Status:** proposed
- **Issue:** issues/incremental-dev-linker.md
- **Supersedes:** none

## Summary

Build a development linker and an independently checked verifier in the repository. Bootstrap the verifier using the system linker. Use the existing Cranelift per-module object cache. Target Linux x86-64 ELF first, then Mach-O and PE/COFF, enabling each configuration only after native execution tests. Release and C-backend builds retain their current link policy. This is a toolchain implementation proposal. It adds no language rule or trusted declaration.

## Motivation

Edit one function in module B while testing a caller in A. Today a cached A object can still participate in a fresh system link. If the edit changes only an erased proof, verification should suffice to run the previous executable. If B grows, we want the next test process to use new code while the previous generation continues running, with A's existing call instructions intact.

## Design

### Objects and identities

Use the defining crate instance and canonical module path plus item identity, generated role and applicable specialization. Disambiguate closures without numbering unrelated declarations. Preserve exported C names. A canonical function symbol denotes its stable entry. Its local body symbol permits direct calls within a module. Under ordinary system linking both can denote the same definition. Every address-taking reference uses the canonical symbol. Validate module ownership before accepting a body reference. ABI changes invalidate callers.

Use conventional objects and an optional versioned object index. Fingerprints cover contents, alignment, section attributes, definitions, binding, offsets, references and addends, and dependencies on associated debug and unwind contributions. The object remains independently linkable. The driver can also pass an exact delta against a named base, including deleted sections. Verify its base and digests or reconstruct from objects. Select objects from requested roots. Initially retain all sections of selected modules. A new reference may bring additional objects into the closure.

### Bytes, slots and addresses

The Proverb verifier models an immutable byte sequence and checked half-open regions. Successful writes preserve all bytes outside the destination. Failure discards the candidate generation. Separate parsing, choosing a symbol definition, encoding a relocation, and installing bytes. An input parser or OS wrapper has an explicit contract. Materializing a ghost model of the entire file is unnecessary.

The slab manages file space with stable page numbers, fixed-size slots per page, occupancy bitmaps and contiguous page runs for indivisible oversized sections. Only empty pages change size class. A live slot has an aligned bounded range. Free consumes its ownership. Start with 1 MiB allocator pages and a tunable 4 KiB packing target. Object sections are split only at independently relocatable boundaries. Section placement can span many slots per module. Format backends choose virtual mappings and permissions. OS mapping alignment is independent of packing size.

### Validity and publication

A retained range must equal what the inputs and all declared transformations require at the new placement. Track source and target locations, bindings, ABI, relocation kind, addend, generated tables and other layout dependencies. A reverse index identifies referrers to repair from the original objects. Compute bytes again when dependencies change and skip writes when the result agrees. Disable optional relaxation initially. Reject unsupported mandatory transformations. Allocate shared stable entry slots for cross-module calls and escaping addresses. Grow the entry arena by chunks and check branch reach. Data references use stable storage or explicit repair.

The verifier independently reconstructs definition selection and reference coverage from original objects, including generated entries. Test an omitted reverse edge in a sidecar with valid recomputed checksums. A supported mode must validate its reuse dependencies before publication; full image verification also runs in CI.

Each backend owns its loader structures, symbols, debug information, unwind tables, init arrays, TLS and dynamic fixups. A requested mode is either fully supported or uses the platform linker with the original inputs. Avoid cross-module pooling in v1. Validate format-specific permissions, alignment, signing and branch limits.

Publish immutable generation-named executables and a generation-bound versioned sidecar. Include input digests, lineage, toolchain/configuration, extents, allocation and symbol maps, reverse references, and integrity checks. Validate bounds, overlap, slot ownership and fingerprints before trusting reused state. Clone to a private file using the platform clone primitive or ordinary copy. Under a per-output lock publish an atomic manifest for a completed generation. Old processes retain their image. Deferred sidecar publication identifies its writer and generation; wait for an active writer, rebuild on abandonment. Missing or corrupt state permits a clean link. Unsynced caches after restart or a boot change require validation or reconstruction. Pin a generation before launch or opening it for debugging. Cleanup honors those pins. An explicit build -o path receives the finished standalone executable by atomic replacement where supported, and an unsuccessful publication preserves the previous output. Test direct launch of that path alongside concurrent cleanup. Cleanup runs off the launch path.

### Selection and measurement

Keep system linking as the default during rollout. A development-only auto policy chooses a warm incremental link, a clean link that seeds state, or a platform link. Fingerprint the complete ordered link command and resolved host inputs, including CRT, runner, libraries and archive selection, linker scripts, tool identity, search paths and sysroot. Refuse executable reuse when these dependencies cannot be established. Replacing a host input with unchanged Proverb objects must invalidate the image. Select by supported features, measured copy or clone cost, size of edits and referrer set, recent clean timings and image fragmentation. Include hysteresis and record the reason, including every unsupported input. Reuse an executable with identical inputs only after current verification succeeds. Cache lineages by roots, target/profile and link options, and update them lazily with bounded retention.

## Rules

None: process only.

## Interactions

The build driver owns roots, verification, selection and cache retention. The compiler owns stable declarations and the optional object index. The narrow linker owns layout and binding. System bootstrap and native fallback receive the same ordinary objects. Core, source-language acceptance, proof erasure and the Lean reference semantics are unchanged. No experimental proof can use an unchecked assumption to establish linker correctness.

## Implementation milestones

| Milestone | Deliverable and exit test |
|---|---|
| 1. Checked kernel and baseline | Independent Proverb crate, positional writes with a frame condition, nonoverlapping patch plans and signed-displacement encoding. Move caller, target and both, test range boundaries and corrupt a real relocation. Log checked guarantees, trusted inputs and missing library/model machinery separately. Profile a real cached-object executable and a repository test package. |
| 2. Portable storage and verification | Prove slot disjointness, alignment, ownership and reclassification. Validate generation state from bytes before reconstructing permissions. Independent verifier resolves symbols and evaluates relocations from original objects and candidate placement. Include corruption, overlap and stale-slot mutations. |
| 3. Compiler and ELF clean link | Stable canonical/local symbols, per-function sections and deterministic object index, reproducible clean layout, static entries and selected test roots. Run an actual Cranelift test binary including its supported runtime and driver. Differentially check behavior and relocations against a system link. |
| 4. ELF warm link | Module relink, deterministic section packing, reverse dependencies, byte-equal write skipping, stubs, generation cloning, atomic publication and crash recovery. Force moves of high-fanout functions and data, change reachability and compare different edit histories. Require identical unsigned bytes for object and delta paths starting from the same generation. |
| 5. Driver and performance | Integrate build, run and filtered tests. Measure proof-only, no-op, one function, branch switch and growing untouched program. Profile startup to test main, bytes read/written, sidecar load/teardown, clone vs copy, fallbacks, and peak space. Compare the same objects with lld, mold or platform linker. Tune packing, copy strategy and auto crossover before any default change. |
| 6. Native portability | Early Apple Silicon clone/patch/sign/run spike. Gate Mach-O arm64 on signing, debug maps, unwind, veneers and execution of overlapping generations. Gate PE/COFF on loader relocations, pdata, PDB policy and Windows sharing. Record target-specific unsupported cases, interop fallback rate and debugger launch timings. |
| 7. Qualification | CI mutation oracle, native executions, deterministic deltas, concurrency and restart tests. Keep a running engineering log in the crate. Promote auto per target only with repeatable edit-to-main improvement and correctness evidence; publish the baseline and crossover. |

## Alternatives

Full platform links are the baseline. Lazy forwarding pins slots in otherwise reclaimable pages. Dynamic libraries per crate change loading and export behavior. Defer A/B file reuse, persistent servers and prelinked native hosts until workload measurements justify them. Test-result caching needs a separate soundness argument.

## Prior art

Go's compiler-indexed object references reduce linker lookup work. MSVC incremental linking demonstrates padding and thunks. Compare with a fast clean linker and record end-to-end timing, including first execution.

- https://go.dev/src/cmd/internal/goobj/objfile.go
- https://learn.microsoft.com/en-us/cpp/build/reference/incremental-link-incrementally
- https://github.com/rui314/mold

## Unresolved questions

The architecture is authorized for development. Per-target enablement and default changes depend on the milestone evidence. Incremental image layout depends on its base generation. Verification compares the image with the specification at its chosen layout, independently of that history.
