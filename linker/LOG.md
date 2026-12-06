# Linker engineering log

Add an entry when an attempted proof, target port, optimization or workload reveals a limitation. Record the operation, observed behavior, workaround, verification evidence and remaining obligation.

## First Linux x86-64 build

| Operation | Observation | Current treatment and next obligation |
|---|---|---|
| Write a patch to a caller-owned image | The single-byte writer's `final(destination) === value` postcondition checks. A conditional slice-wide frame contract and an arithmetic return contract did not elaborate in the forms tried. | Executable Proverb checks validate bounds, preflight the complete ordered plan and exercise unaffected neighboring bytes. A reusable byte-sequence model with range replacement, extensional equality and a disjoint-write lemma would support a whole-plan proof. That proof remains open. |
| Convert the displacement to and from little-endian bytes | The checked extern interface accepts scalar words. The mixed-width conversions needed here were awkward to express in compilable source. | The oracle rebuilds a wide value from words and compares the result against the four emitted bytes. A checked integer conversion and endian reader/writer with round-trip laws would eliminate bit loops on the verification path. |
| Forward a slice to a helper | Re-slicing the full mutable slice in the forwarding function produced P0312. | Passing the existing slice with `&mut image` compiled. Keep the forwarding example in the relocation test. |
| Reuse bitmap slots | A partially occupied final bitmap word can otherwise allocate past the logical slot count. A freed slot can be claimed again. | Exercise the partial word and double release. The next proof should connect a live slot's linear ownership to a disjoint byte interval and permit changing its class only when empty. |
| Reuse linked bytes | Object contents alone cannot distinguish a moved caller or an import bound at a different address. | Receipts include placements and external binding values. The audit independently resolves definitions and checks PC-relative fields with Proverb. Native tests damage both a receipt and an output relocation, and keep an old executable running while its callee moves in the new build. A missing-dependency mutation and a general reverse dependency index remain milestone work. |
| Publish a new executable | File identity and the path of the current generation serve different purposes, especially when the earlier generation is still running. | Link into a fresh private inode and rename it after validation. A useful library model would expose an immutable snapshot, positioned reads and writes, independent clones and atomic name replacement. The byte kernel can already be exercised without any filesystem model. Crash durability, signed macOS generations and Windows sharing need separate target tests. |
| Bootstrap the implementation | The current source kernel can enforce byte operations, while reading an object, managing an inode and invoking platform APIs require host support. | The Rust adapter bootstraps the Proverb crate as an ordinary native object. Its parser, ELF headers, process start and publication are outside the Proverb proof boundary. CI executes the generated binary and tests a verifier rejection. |

## First performance baseline

Linux x86-64, kernel 6.18.64, GCC 14.2, release-built linker. The BLAKE3 test interleaved 31 links per tool from two cached objects and checked the reference empty-input digest after every link. Startup below includes process launch, compression, writing the digest and exit. LLD was available via the Rust toolchain. Mold was unavailable.

| BLAKE3 mode | Median link | Median launch through exit | Executable bytes |
|---|---:|---:|---:|
| Proverb clean | 1.13 ms | 0.27 ms | 19,557 |
| Proverb warm, unchanged objects | 1.52 ms | 0.22 ms | 19,557 |
| GNU ld, static | 2.40 ms | 0.27 ms | 13,352 |
| LLD, static | 6.22 ms | 0.22 ms | 8,888 |

The clean writer won on this small workload. Receipt lookup, whole-input processing and re-audit leave the warm path slower than our own clean link. The custom image also includes packing slack. This run establishes neither a large-image crossover nor a reason to enable automatic selection by default.

Nine runs per test package measured the public CLI. On the current hosted runtime, these measurements include system linking. The edited case inserts a passing assertion into one test. Times are median wall-clock milliseconds.

| Proverb package | Cold | Unchanged | One test edited | Link stage after edit |
|---|---:|---:|---:|---:|
| Linker kernel | 119.3 | 41.9 | 81.3 | 17.4 |
| Code organization example | 82.8 | 26.7 | 52.2 | 16.1 |

Next measure a supported multi-module application with high function and data fan-out, report bytes reprocessed and fallback frequency, and repeat the hosted test workload once that runner can use the custom linker.

## Edit-loop qualification

The ordered [combined checklist](CHECKLIST.md) tracks RFCs 0012 and 0013. Run `cargo xtask bench --edits --proverb /absolute/path/to/proverb` from the compiler workspace. Add `--verify-incremental` to re-elaborate from uncached source and compare core. The runner compares the final executable bytes and process result after each edit against an independent cold build.

Module object cache files previously contained an appended checksum and had to be copied to scratch before linking. The checksum-protected build receipt now names a raw object by content digest. Reuse verifies the digest and passes the immutable path directly to the linker. An unavailable cache still permits a scratch build.

The test child protocol now echoes a fresh per-invocation nonce. Updating the spooled-stream fixture exposed its fake launcher's dependence on the old five-byte protocol. Apple Silicon publication has a dedicated native CI experiment that times cloning, patching, signing and launching while a process still uses the old executable.

On Linux x86-64 the driver now supplies a preassembled SysV test launcher and emits a table of signed 32-bit offsets. Building a test no longer compiles the launcher with cc on that path. The same object has a normal main and a freestanding entry. Even an empty source test currently pulls in dictionary reporting code with GOTPCREL references to stderr, fputs and abort. The custom linker detects this and delegates to the system link. The eight kernel tests run through that fallback. This gives the ELF runtime milestone a concrete acceptance fixture.

The Apple Silicon generation publication spike passed on GitHub's macos-15 runner, including ad hoc signing, launch, and continued execution of the old inode. Linux driver integration passed all 67 build-command tests after bringing the implementation branch up to main. The host tool cache now supplies the same bounded environment it hashes for standard system tools and preserves the complete environment for custom CC wrappers. An unrelated environment change reused the test executable.

A single eight-module, 12-functions-per-module run measured 25.7 ms unchanged, 35.4 ms after a body edit, and 48.9 ms after adding a private function. The body edit was 1.38 times unchanged in this sample. The test package took 12.9 ms unchanged and 12.2 ms with the unrelated environment variable. Both recorded one executable hit and zero relinks. These measurements use the default system linker; use the separate verifier run to check warm/cold equivalence without including verifier overhead in the latency sample.

## Validating per-item reuse

The verification build recomputes source shards, typed and lowered bodies and proof-cache entries. It compares the core-check verdict with an empty memo and regenerates each reused native module without machine-code stencils. The mutation fixture redirects a valid build-key receipt to another valid object. The verifier detects the disagreement before publication.

The first line-shift case exposed two representation differences. Untyped lexical scope identifiers depended on absolute block positions, and serialization assigned local type indices in hash-bucket order. Untyped scope IDs now use the containing function body's root. Typed-body serialization visits nodes in source order. The oracle relocates applicable stored lowerings before comparing their contents.

Native functions and modules now share one bounded work-stealing pool per target. The system-link path for cached Cranelift development executables uses the host dependency receipt, including the ordered object inputs. No-edit builds report a link hit. Source-stage hit measurements sum the elapsed work of individual hits, including decoding. They can exceed wall time when workers overlap.

A forced-move test with 24 referrers retained 25 of 26 object receipts when the callee moved and one of 26 when the static moved. Both new images ran and produced the updated result. The ELF verifier separately checks loader permissions, page alignment, disjoint ranges, and the stack header. The mutation corpus changes a segment to writable/executable and aliases a text mapping onto the file header.

Five release-driver runs after the shared pool and executable receipt changes gave medians of 48.42 ms cold, 12.03 ms unchanged, 43.19 ms for one body edit, and 51.36 ms for one private helper insertion on the eight-module workload. The unchanged test took 13.27 ms and the unrelated-environment test took 13.08 ms. The single-body/no-edit ratio is 3.59 on the default system-link path. In the last body-edit run the system link took 17.07 ms and native module work took 1.35 ms wall time. The 1.25× target remains open.

A verification run with seed 42 and 25 randomized edits exercised 45 scenarios including ten compiler rejections. Warm and clean builds agreed on the diagnostic code, primary and secondary locations, notes and help for missing names, incorrect types and false postconditions. Failed edits preserved the last published executable.

## Placement across ELF generations

Growing the middle of three objects from 16 to 8192 bytes retained both neighboring object receipts. The resulting executable and independently reconstructed image agreed. The placement reader checks the generation digest, snapshot checksum, permission classes, bounds and disjointness. Unit tests exercise hole reuse, compaction and a checksummed but overlapping plan. Stub slots now come from the selected base generation. The regression audits an older executable after adding a new canonical function to its successor.

This still scans all input headers and hashes the complete base executable. Input ordinals identify module extents, so reordering inputs can cause extra misses. A large extent reserves a contiguous virtual range. The allocation, publication and snapshot readers are Rust code outside the Proverb scalar proof.

The standalone linker was hashing its own executable on every cached invocation. It now shares the driver's local tool identity implementation. On Linux it reads metadata from the running inode with a boot-session key and falls back to hashing the executable when that identity is unavailable. The 31-sample BLAKE3 compression benchmark gave median warm links of 1.64 ms before and 1.25 ms after on this host. The clean link measured 1.00 ms and GNU ld 2.08 ms in the second run. Only GNU ld was available for this comparison. Every executable returned the published empty-message digest. This small input favors a clean link even after reducing cache overhead.

The ELF audit now checks the file offset of each mapped section, its input alignment and size, canonical references, fixed header fields, stack fields and synthesized padding. Alignment gaps and the ends of partially occupied slots have different fill rules. Stub tails and vacancies contain INT3; alignment before the stub mapping contains zeroes. The mutation corpus flips a byte in header-page padding, changes an ELF header field and alters a stub tail. All three are rejected independently of program execution.

## Inserting modules in a different checkout

A versioned, non-loadable ELF section carries a 32-byte module identity. The driver derives it from the root target, dependency alias route and logical module path. The shortest alias route wins, with lexical ordering for ties. This keeps absolute paths and graph indices out of the object. Changing the winning alias route can change the identity. The linker rejects duplicate identities and malformed identity sections, and keys placement by identity and permissions. Old placement snapshots miss once on the new schema.

A regression builds two copies of a real package in different directories. The second inserts alpha before beta and gamma. Linking the resulting compiler objects retained three of four receipts (entry, beta and gamma), passed independent audit and returned 9. Both packages also built through the hosted driver. This addresses module placement; type/core indices, native body content keys and rename inheritance have separate exit tests.

## Undo, rename and move costs

The frontend publishes its complete output blob before indexing the input state. Reads verify the input record and content digest. A → B → A → B now hits the frontend on both revisits. The integration test also damages stored payloads and checks that the compiler rebuilds successfully. This is the first stage using the multi-version blob index. Retention limits and a shared backend for small records remain open.

The edit harness now renames a called function, moves its module, switches a multi-file tree, and restores the original code. Each accepted edit is checked against a newly built executable and each rejection against fresh diagnostics. History version 2 reports logical cache file bytes outside the measured interval. A seed-42 verifier run completed 49 scenarios. In five release-driver runs on eight modules, medians were 12.53 ms unchanged, 43.22 ms body edit, 45.14 ms rename, 46.31 ms module move, 47.59 ms branch switch and 12.85 ms undo. The cache measured about 469 KB after the cold build and 1.14 MB after undo. The single-body ratio was 3.45×; the target is 1.25×.

Parsed artifacts now use the compiler identity and source bytes as their key. Physical path, target and cfg selection enter later stages. Both source files hit the parse cache after each undo in the driver regression. Test discovery records retain their earlier revisions. The runner stores a receipt per exact selection plus the latest suite for the same revision, so running A, B, then A reuses A's executable and still executes its test process. These receipts describe build artifacts; every selected test runs.

The runtime and source-overlay core checkers now retain local receipt snapshots by input revision. The latest snapshot seeds checks of newly edited inputs. Each candidate receipt still passes the checker's item and consulted-signature checks, including when two invocations prepare different core programs from the same frontend revision. Only successful checks with new receipts publish a snapshot. The A → B → A → B CLI regression now observes three core hits and zero rechecks on each revisit. All 67 driver integration cases passed; the differential edit suite also exercises invalid postconditions against an empty checker memo.

## A file-independent model of placement and patching

The Lean model proves range bounds and pairwise disjointness for every list accepted by a per-arena scan. Separate theorems cover equal-width slots, empty-page reclassification and a checked byte patch. On success the patch writes each payload byte and preserves every address outside its range. A patch past the limit returns no image. The model needs no filesystem or ELF types.

The native sidecar reader checks the machine-word arithmetic, sorts rows by arena and calls a compiled Proverb predicate for each extent. The Rust test round-trips 400 pairs through the authenticated wire format, including adjacency, overlap, zero capacity and the arena boundary. Lean regenerates the expected decisions in CI. This is differential evidence for the implementation. The general theorems apply to the model; they do not establish the serializer or the compiled code as a refinement. Expressing the scalar predicate's full equivalence as a nested Boolean in a Proverb postcondition hit P0300, and the implication spelling tried here hit P0200. A model for bounded slices with a frame rule would let the production byte writer carry more of this argument directly.

Module archives now use per-module initialization and locks. A slow read no longer holds the directory mutex across other modules' reads or writes. Lowered bodies use named MessagePack fields. A structural match-proof path is a sequence used as a map key, which JSON could not encode. A unit regression round-trips that shape. The verifier compares the decoded, relocated lowering with the newly produced data structure.

Five runs on the eight-module workload measured 44.16 ms cold, 12.04 ms unchanged, 43.22 ms for one body edit and 13.28 ms after undo. Body-edit time was essentially unchanged; the 1.25× target remains open. On the repository linker test package the five-run medians were 23.76 ms unchanged and 62.42 ms after editing one test. The code-organization package measured 15.23 ms and 45.22 ms respectively. Its edited test spent 15.66 ms in the platform link.

Clone publication now compares 128 KiB windows and writes adjacent changed 4 KiB pages together. Standalone link statistics expose whether cloning succeeded and how many candidate bytes were written. A file-backed regression exercises changes on both sides of a window boundary, clean pages, a short final page, shrinking, growth and empty output. The test calls the patcher directly so that it also runs on filesystems without clone support.

## Measuring the selected linker

The edit harness now accepts the same system/auto choice as the build driver. CI keeps both histories. For system output the oracle compares bytes with a clean executable. For native output verification requests an independent byte audit of the current layout and separately checks execution against the clean system-linked program. JSONL v3 counts attempted binary and test links separately, records reasons, and excludes cache hits that never invoke a linker from the fallback denominator.

An exact native image receipt binds the audited executable bytes to the running tool, entry and ordered object digests. An ordinary rebuild can reuse a matching previous image without parsing or resolving the objects. Explicit audit requests still reconstruct it. A mutation changes an executable byte and verifies reconstruction; changing only the requested entry forces a new resolution.

Five release-driver runs with auto on eight modules gave medians of 26.01 ms cold, 10.45 ms unchanged, 20.06 ms for a body edit and 11.34 ms after undo. The body/no-edit ratio is 1.92× on this workload. The preceding default-system measurements were 43.22 and 12.04 ms respectively. These are local observations. In the seeded verifier run all 39 binary attempts took the native path. The one hosted-test attempt fell back; the next two invocations reused a test executable. A diagnostic run identified ELF relocation type 9 (GOTPCREL) targeting a local message literal in the hosted test. No linker default has changed.

## Parser cache compatibility

The syntax crate embeds its own cache revision. Inputs include its sources and build script, package and workspace manifests, lockfile, rustc version, target and Cargo cfg/profile settings. Changing the driver source alone leaves that revision alone. The build probe changes parser source, restores it, and checks the conservative fallback with custom rustc flags. A CLI regression copies the driver to a new inode and checks that the parsed source is reused. The build still versions checked verdicts by whole-tool identity. A workspace lockfile change can invalidate the parser even when the updated package is unrelated.

The Windows publication probe builds a native PE, waits for its original process to become ready, copies and patches a private generation, atomically replaces a small generation selector, and runs the selected executable before allowing the original to finish. This qualifies a publication primitive independently of a COFF object writer. The workflow runs on Windows Server 2022.

## Stable dependency and lexical function names

Package-qualified internal names use a digest of the deterministic dependency route. A fixture introduces an earlier dependency with the same package name and checks that the original symbol keeps its name. Nested function names use their named enclosing function, spelling and an ordinal among siblings of that spelling. Lowered-body cache keys include the local function names referenced by the declaration. The key still guards its typed inputs. Native tests execute both a clean checkout and an incremental rebuild after inserting unrelated declarations. Renaming a dependency alias or inserting a same-spelling sibling can still change identities.

Windows Server 2022 passed the overlapping-generation publication test on PR #91. This covers copying, selecting and executing a generation while the previous process runs. COFF relocation and unwind support have separate exit tests.

## ELF referrers and receipt keys

The relocation walk builds a reverse index from each nonlocal binding to the modules whose placed sections use it. Receipt keys include a deterministic digest of those names and their effective addresses after stub selection. This removes a scan of each input symbol table during receipt construction. The index is rebuilt when an exact image receipt misses. The data-move fixture verifies that all 24 actual referrers miss while a module with an unused undefined declaration hits. The function-move fixture retains all 24 callers through canonical stubs. Both run the resulting executable and independent image audit.

Placement snapshot v3 binds its checksum to the executable generation digest. A valid snapshot copied under a different generation’s filename now misses. The linked image and current objects remain independently auditable.

File-private declarations sharing a module and spelling now use a digest of the package-relative source path to disambiguate their core names. The elaboration regression inserts an earlier file, changes the checkout path, and compares both helper definitions and their callers. Individual item numbers can still affect typed-body receipts.

Stub-order snapshots now also bind their checksum to the base image generation. The native nested-function fixture exercises two same-spelling declarations in sibling blocks, checking both symbols and execution after an unrelated edit.

An exhausted forwarding table now compacts its historical order when the active set still fits. Any moved canonical address changes the receipt of a referring module. A live set beyond capacity still requests platform fallback. A small-limit unit test reaches both boundaries without allocating the production-size table.

## Executing during publication

Racing six linkers against repeated executions of the same output exposed ETXTBSY on Linux. The final rename made the new inode visible while the publisher still held a writable descriptor. The publisher now closes that descriptor before rename. The regression also interrupts a platform fallback after temporary output creation, confirms the old generation survives, validates the winner against its object, and restores the first image byte-for-byte. Both inputs have a text section larger than 1 MiB. Three consecutive runs passed after the fix.

## Extent ownership and reachability

The Lean placement model now proves that a reused row has the requested owner, capacity, alignment and ELF protection class, and that in-bounds extents from different permission arenas cannot overlap. This complements the within-arena proof and bounded byte writer. The host mutation test supplies checksummed snapshots from the wrong owner or class and checks that they confer no placement; a write-execute tag is rejected during decode. These are properties of the placement model, with differential and mutation tests at the Rust decoder boundary. OS mapping and filesystem publication are outside the proof.

The reachability fixture now changes only the importer across three generations. An unchanged provider acquires a first caller for one function and loses the last caller for another. Its module bytes hit on both edits. Each generation passes an independent byte audit and executes with a distinct observable result.

## Persistent section placement

ELF layout v4 assigns each nonempty input section an extent within its permission arena. Its key includes logical module identity, section name, and ordinal among same-name sections in that class. An earlier section can grow beyond a page while its sibling keeps its address. A regression grows a buffer from eight bytes to 8192 and checks that an unchanged caller loading the sibling static still hits, audits and runs. Receipt granularity remains a module. Section-level size rounding can increase reserved space. The fragmentation budget can still trigger a compact layout.

On 31 interleaved BLAKE3 portable compression samples, median standalone link times were 1.10 ms fresh, 1.07 ms exact warm and 2.16 ms for GNU ld; the images were 19,557 and 13,352 bytes for Proverb and GNU ld respectively. Each execution produced the known digest. The warm sample measures unchanged inputs. This host did not have mold or lld on PATH.

The benchmark now discovers the Rust toolchain's bundled lld and separately times a one-instruction entry edit against an immutable base and a cold, independently audited link that seeds the cache. Across 31 samples per path the medians were 1.46 ms for an edit, 1.51 ms for a cold seed, 1.13 ms for an exact warm hit, 1.19 ms for an uncached native link, 2.52 ms for GNU ld and 5.53 ms for rust-lld. These measurements include process startup. All six paths produced the known BLAKE3 digest. The native image was 19,557 bytes versus 8,888 for lld. This two-object workload gives little separation between edited and cold seeded links.

## Compiler import index

The ELF backend derives a sorted, unique import set from the machine relocations it is already passing to the object writer. It emits the set in an optional, non-allocated .proverb.imports.v1 section. Compiler-generated calls to local bodies require no entry; canonical references do. Unknown relocation producers omit the index. Current static initializers contain only scalar bytes. Any extension adding relocations to data must participate in index construction or omit it.

The linker consumes this set during reverse-index construction and audits indexed objects against ordinary relocation tables, including for a standalone uncached link. A fixture strips the index with objcopy, links both paths from the same base, compares the resulting bytes, and runs the executable. It also injects a spurious resolving import and removes a required canonical target. Both fail before publication. The fixture exercises the ordinary system linker on indexed objects. The index currently summarizes per-module imports. A named-base delta and per-section metadata are separate work.

## Core receipt validation on a 32-module body edit

The checker now borrows ordinary source-scope overlays and indexes generic overlays by declaration. It batches serialization into a reusable buffer before hashing, preserving the receipt byte stream. The buffer can reach the size of the largest encoded declaration or environment during one plan. All scope checks, declaration checks and receipt dependencies still run.

Seven alternating before/after runs on 32 modules with 16 functions each gave median body edits of 52.03 → 41.34 ms and unchanged builds of 23.80 → 19.68 ms. Within the body edit, source-scope checking fell from 7.25 to 2.77 ms and the core-check/erase-prepare stage from 3.25 to 1.41 ms. Body/no-edit is still 2.10× on this workload. A separate 39-scenario verified run compared diagnostics and execution with clean references; all 32 binary link attempts used the native linker and one hosted-test link fell back. The index-versus-stripped byte comparison is a separate, two-module fixture.

## Named-base object handoff

The driver's verified content-addressed object set identifies the desired inputs. During an edit the driver keeps newly emitted bytes until it has streamed them to the linker. The previous executable digest names the base. Ordered frames contain the zero-based object slot, length and payload. The new ordered set defines deletions and additions. A stale base or malformed stream discards the entire hint and uses ordinary objects. A mismatched object on disk fails before publication. On a zero-delta receipt hit the linker can launch a new generation without opening the input files. The current driver still validates each module it obtains from its cache.

The native suite compares the same edit through both paths from one base, runs both images, takes the changed backing object offline during transfer, and checks recovery from stale, duplicate and truncated frames. The driver fixture observes one object sent after editing only the sibling. This protocol currently transfers a changed module's entire object; it does not yet elide unchanged sections within that object. Unchanged input modules are still read on a changed link for the independent audit.

## Section deltas

The linker now publishes a checksummed index of placed section bytes for each audited generation. The driver uses it to describe a changed ELF object as literal ranges and references to bytes in that base. Identical contents at multiple addresses select the lowest offset deterministically. Raw sections that differ after relocation, and object metadata, travel literally. Omitted or shortened sections disappear because reconstruction covers exactly the newly requested object. The receiver bounds-checks every copy and verifies the resulting whole-object digest before admission. A section-delta frame over 256 MiB takes the ordinary object path.

The native fixture warms through the public driver, edits one source module, observes reused section bytes, and obtains an executable byte-identical to the object-only link from the same base. Decoder mutations cover an in-bounds wrong address, an out-of-bounds range and overflow. Verifier mutations now also cover entry selection, executable-stack permission and the opcode and displacement of a canonical stub. In the 32-module verified workload the single-body edit sent one changed module and referred to 300 existing bytes. Larger edits can still send many modules when compiler cache keys change. All 32 binary attempts in 39 scenarios linked natively. One hosted-test attempt took the system path.

## Scoped native ABI dependencies

The object emitter and driver now share the walk that determines a partition's referenced function declarations. The native cache key includes each used import's ABI rather than hashing all function signatures into every module. It retains whole-program layout inputs, selected static declarations, the call status of defined trusted functions and the actual bodies in the partition. A three-module fixture edits a private signature (one object miss) and then a signature used across modules (two misses). Each reused object is compared with uncached code generation and the executable runs.

On the 32-module verified workload, renaming a function went from 33 object misses to two. Inserting a helper fell from 33 to 28 misses; numeric IDs can still shift many dependent artifacts. Body edits continued to miss one of 33 objects. This addresses native ABI dependencies. Source-level method selection and other query dependencies remain separate.

Development object keys now number the defined and referenced functions in the same order Cranelift declares them in the module. A body projection rewrites direct calls and function-valued operands to those local ordinals before hashing. Import names and ABIs, declaration order and explicit foreign wrapper identity remain in the key. This projection changes neither erasure output nor Cranelift input. Release objects retain their process-wide IDs. On the 32-module suite, inserting the helper now rebuilt one of 33 objects, down from 28. Adding an unused struct still rebuilt all 33 because every key included the full type table.

## Aggregate layouts in module object keys

Adding an unused private struct to the 32-module, 16-functions-per-module workload now reuses all 33 native objects. It previously regenerated all 33. A body edit still rebuilds one. The verified edit harness regenerates the cached objects independently and compares their bytes. A separate regression changes the field type inside a nested return type and checks that the defining module and an importing caller both change keys. Unrelated partitions retain their key.

All partitions share one validated layout table, type lookup and target ISA per code-generation request. Object keys follow the aggregate types reached from definitions, imported signatures, explicit constructors and casts. The common context still covers statics and implicit primitive, pointer and function-type lookups. Numeric type IDs can still cause conservative misses when used types are renumbered.

## Standalone test reports and hosted package qualification

The Linux x86-64 test entry now validates the nonce before dispatch. It retries interrupted and short report writes. The portable C launcher validates the whole decimal selection index including overflow. A fixture links the same native launcher and selection table with both the system and Proverb linkers. It checks all report bytes for pass and error results, invalid result tags, malformed and oversized indices, invalid nonce lengths before dispatch, and an unavailable output path.

Nine repetitions of the public test command on each repository package measured median milliseconds on Linux x86-64. The focused run selects one test from the previously built suite.

| Package | Cold | No edit | Edited test | Focused |
| --- | ---: | ---: | ---: | ---: |
| linker | 83.73 | 23.32 | 66.56 | 26.83 |
| code-organization | 58.09 | 14.22 | 43.94 | 14.11 |

All 36 cold and edited runs fell back on an unresolved libc abort import. All 36 unchanged and filtered runs reused an existing runner. Emitted test objects also contain GOT-relative references to messages, stderr and functions. A working native entry alone does not qualify hosted linking. The profile script now reports selection outcomes alongside wall time.

## Small artifact storage experiment

The capture command compiles the 32-module edit sequence and extracts real typed bodies, lowered bodies and module signatures. Replay starts a fresh process per edit, opens one backend, looks up all entries, compares every hit byte-for-byte, inserts misses and closes the store. On a cold trace there are 1,093 entries, and a single body edit misses two. It measures storage time with trace decoding excluded. It replays archive snapshots, including retained old slots, rather than instrumenting the compiler's exact get/put order.

Five samples on the local Linux overlay filesystem gave these median milliseconds.

| Candidate | Cold | All hits | Body edit | Insert helper | Undo |
| --- | ---: | ---: | ---: | ---: | ---: |
| File per entry | 29.79 | 5.44 | 4.66 | 111.73 | 5.18 |
| Packed append-only segment | 1.45 | 1.06 | 0.96 | 1.71 | 1.34 |
| LMDB | 2.91 | 0.44 | 1.11 | 2.95 | 0.65 |
| redb | 6.82 | 2.69 | 2.71 | 7.71 | 3.43 |
| SQLite WAL | 6.98 | 1.58 | 2.83 | 7.89 | 2.93 |

Database candidates batch each snapshot in a transaction. Files use rename per miss. The packed prototype rebuilds its index on open and has a single writer. Its result excludes the cost of production concurrency and crash recovery. Candidates have different persistence defaults. Compare native filesystem results before choosing a production engine.

On the signature edit, 14 lowered bodies had a changed serialized representation for the same input revision. The current encoding includes source positions and the existing verifier checks decoded functions at the requested location. The experiment keys the exact bytes as well as the input and reports these changes during capture. A production content store needs to preserve the distinction between an input revision and the digest of its stored bytes.

## Item-relative lowering

The storage trace exposed 14 equivalent ordinary functions whose lowered bytes changed after a signature edit shifted their positions. Their cached scope locations now use item-relative token indices. Replay restores the current locations before proof planning. A string literal's core name uses its owning function and item-relative token index, so shifting a string-using function keeps the same static identity. Lowerings with typed proof sites retain their absolute-position guard.

The same eight storage snapshots now contain zero changed encodings under an unchanged input key. Capture checks this property on every run. The shifted-function driver regression also executes code that reads a string and compares the warm executable with a clean build. The 49-scenario, 32-module verification run passed.

## Reusing audited executable generations

Each independently audited ELF image now has a content-addressed cache file on a separate inode from the public executable. An input receipt identifies an exact reusable current image. A second receipt binds the requested inputs and base-image digest (or a clean start) to the historical output digest. The distinction matters when a growing data section has different addresses in clean and warm layouts. Restoration reads and hashes the retained image before publishing a fresh candidate. A missing or damaged generation costs a relink. Changes to a published executable cannot mutate the retained copy.

The native suite verifies both historical layouts for the same object set, checks the restored bytes against their clean and warm originals, removes the public output, and damages a saved generation. The BLAKE3 portable compression fixture (31 shuffled runs on Linux) measured median 1.19 ms restoring history, 1.16 ms reusing the current base, 2.12 ms editing, and 2.27 ms seeding an audited cache. An uncached link without audit took 1.15 ms on this small image. Retention can consume another image's worth of disk per distinct layout on a filesystem without clones. Budgeted trimming remains open.

## Offline generation byte budget

The standalone linker now accepts an explicit byte budget for historical image copies. The collector opens each requested pin before removing anything, keeps the newest stored image, skips symlinks and leaves published files and the sidecars required to audit them in place. Generation writers share a directory lock and collection holds it exclusively, so a concurrent publication cannot enter the sweep partway through. The generation scan happens only on the collection command. It can temporarily delay a writer that shares the directory.

The Linux integration test seeds three independently runnable images, pins the oldest and trims to zero. The middle image is evicted and rebuilt from objects, the other two restore exactly, and all three public executables still pass the independent audit. The budget counts logical image bytes. Source artifacts, receipt storage and automatic per-target retention are still separate work.

## First AMD64 PE image

The standalone linker can now clean-link freestanding AMD64 COFF text and read-only data into a fixed-base PE32+ console executable. It resolves strong symbols and checks REL32 through REL32_5 using the signed addend in the input field. The existing Proverb displacement predicate checks the emitted field with the object reader's bias. Unknown sections, relocations and unresolved symbols return the unsupported-input status before publication.

The differential fixture links the same ordinary objects with rust-lld in COFF mode. Entry RVA, section RVAs and loaded section bytes agree for all six displacement variants. Mutations cover an unsupported relocation, a truncated relocation table and a missing symbol. CI transfers the generated image to Windows for execution. The host bootstrap still runs on Linux. Native Windows execution, unwind tables and incremental PE linking have distinct qualification criteria.

## AMD64 exception tables

The PE writer accepts packed runtime-function rows with three ADDR32NB relocations, resolves the RVAs, sorts by function start, and publishes the exception data directory. It validates each function against one text contribution and each version-one unwind record against its xdata contribution. The supported unwind operations are small stack allocations and pushes of nonvolatile integer registers. Frame registers, handlers, chained records and other opcodes require a different path. The Proverb scalar kernel checks the emitted RVA including signed implicit addends.

The differential fixture intentionally reverses two input rows. Its normalized ranges and unwind bytes agree with lld-link even though lld merges xdata into rdata. It rejects overlapping function ranges, unsupported flags and opcodes, oversized prologues, and truncated unwind-code arrays. Native CI runs the image and calls RtlVirtualUnwind on both frame descriptions, checking the caller's stack and instruction pointers. Local validation used lld-link on Linux; native Windows execution is a separate gate.

## PE absolute pointers and rebasing

AMD64 initialized writable and read-only data may hold ADDR64 pointers. The writer forms the preferred address with checked wide arithmetic and validates the full field using the Proverb kernel. It emits one DIR64 loader relocation per pointer, grouped by 4 KiB page, and enables dynamic-base loading when the image needs rebasing. Mixed-width relocation sites must be disjoint. Unsupported text immediates and PE imports still take the unsupported-input path.

The framed fixture now reads its result through an absolute pointer. A second pointer occupies another page. The differential test reads both base-relocation directories, validates each block length and type, and compares the data-relative sites and destinations with lld-link. This checks page grouping separately from the unwind-table comparison and native execution job.

## Concurrent item archives and edit history

The driver keeps the last four distinct published input revisions for each source or native-function slot. A dirty publisher takes a file lock and merges with the checksummed archive currently on disk. Readers use immutable snapshots and an unchanged build takes no publication lock. A regression test starts two caches before either publishes, verifies both edits survive, and checks bounded eviction and replacement of an existing revision. This limits history per slot; total cache size still needs an offline budget.

All 49 warm/clean edit scenarios agreed on the 32-module workload. Replaying the captured traces across the five candidate stores found two misses among 1,093 entries after a body edit and all hits in the reset trace. In three separate Linux release-driver runs the medians were 70.98 ms cold, 21.33 ms unchanged and 62.97 ms after a body edit. The 2.95× ratio still exceeds the 1.25× goal. Individual body edits ranged from 53.6 to 119.5 ms, so these runs do not establish a latency improvement.

The macOS 15 CI replay measured 1.98 ms cold, 0.62 ms unchanged and 1.27 ms for a body edit with LMDB. The corresponding packed-segment medians were 5.53, 1.50 and 1.57 ms. The first Windows build exposed a missing native dependency in the LMDB binding. Its lock initialization references InitializeSecurityDescriptor and SetSecurityDescriptorDacl. The benchmark now links Advapi32 on Windows.

## Large Windows stack frames

The COFF reader accepts both AMD64 ALLOC_LARGE encodings. The verifier consumes the immediate operand slots separately from prolog instructions and rejects missing, zero and misaligned sizes. Differential tests compare the complete unwind record against lld-link for both encodings. The executable sent to native Windows CI has a 40-byte caller and a 136-byte callee. The runtime test checks the recovered stack and return address from each frame. Frame-pointer records and exception handlers remain outside this subset.

## Zero-filled Windows globals

The linker assigns uninitialized COFF contributions aligned addresses after the last initialized writable byte. It reserves that virtual extent in the PE data section while writing just its initialized prefix. This works when every writable contribution is uninitialized and when a later object adds initialized data. Both cases agree with lld-link on entry, code, data RVAs and loaded section contents. Each 64 KiB zero-fill fixture occupies under 4 KiB on disk. The native execution fixture also reads the last zero-filled word and occupies 7,680 bytes including its unwind and relocation directories.

## Binding native object receipts to their input

A native module receipt now includes its input key alongside its output digest under the checksum. Copying a valid sibling receipt into the wrong slot produces a miss and a normal build repairs it. The CLI regression also installs a correctly checksummed mapping that deliberately names the wrong object for that input. Independent recompilation detects the disagreement and preserves the last runnable executable. The same mapping codec serves whole-frontend artifacts.

## Native stencil identity across insertions

Development module archives for Cranelift stencils now use the logical module identity. Inside each archive a qualified function name and its emitted role select the slot. Hash prefixes select storage buckets and Cranelift's full key validates each result. An insertion changing module and function ordinals can therefore reuse machine code while reassembling every object. Anonymous names and frontend artifacts with ordinal references still need separate work.

In the CLI fixture, inserting a module before an existing one and adding a helper inside the existing module rebuilt all three objects. Four of eight native jobs reused their stencils. The new executable returned 31, and independent recompilation checked the object bytes. All 71 driver integration tests, 49 warm/clean edit scenarios and the standalone Linux native suite passed.

## Core-check receipt storage and worker-pool experiment

Runtime and source-overlay checker receipts now use a versioned binary payload in the existing local, content-verified store. Each load still validates the input mapping and content digest. The checker revalidates the recorded declaration dependencies, and a decode failure causes a miss. On the 32-module workload each new payload occupies 40,814 bytes including its schema byte. The prior JSON payloads occupied 138,021 and 138,175 bytes. Nine alternating before/after runs of the binary encoding prototype measured 44.19 and 43.44 ms for a body edit. No-edit times were 19.19 and 19.21 ms. The 1.25× latency target remains open. The driver now reports receipt reads and writes separately.

A separate experiment reused a Rayon pool across resolution, typing, elaboration and native emission. Nine runs on 32 modules measured 45.77 ms before and 46.51 ms after for a body edit. Seven runs editing a test in the repository linker package measured 63.98 and 66.33 ms. The smaller code-organization package measured 40.22 and 39.19 ms. We kept the existing scheduler.

## Reusing typed proof lowerings after a line edit

The lowering cache records proof statement byte spans relative to the function. The decoder checks their bounds and restores their positions before proof planning. Typed proof events still use source-tree node IDs, so moving a declaration to a different node requires fresh lowering. The regression edits a different runtime body while inserting a line above a function with a typed return guarantee and a rewrite. Previously both functions were lowered again. Now only the edited body is lowered, and the verification pass compares the replay against fresh lowering and core checking. All 71 driver integration tests and 49 warm/clean edit scenarios passed.

## Replaying proofs after syntax nodes shift

Typed lowering archives now encode syntax references as offsets inside the function. Replaying a plan reconstructs statement, capture, pattern and loop nodes, scope owners, local bindings and call witnesses at their current positions. The bounds check runs on encoding and decoding. Source-scope zero retains its root meaning, while branch numbers and lowered-control paths remain local to the same body.

In three existing generic proof fixtures, growing an earlier function previously reused one of four lowerings, four of eleven, and two of ten. The new decoder reused three, ten and nine respectively. Shrinking the earlier function again produced the same hit counts. All six edits agreed with fresh compilation. The driver suite now repeats both edit directions for the generic certificate and overwrite fixtures. The Linux driver suite passed all 72 tests and all 49 warm/clean edit scenarios agreed.

## Apple signing page audit

The Linux host can independently verify ordinary SHA-256 code slots in a thin ARM64 executable with an embedded ad hoc signature. It checks the exact signed prefix and page count before hashing 4 or 16 KiB pages, including the actual bytes of the final partial page. The scope is page integrity. The platform remains responsible for entitlements, signature policy and launching the image.

The host test invokes rust-lld's Darwin linker on an ordinary ARM64 object. It accepts the five-page signed executable, flips a byte on each page in turn, and rejects malformed slot extents, altered coverage, truncation and an appended byte. Native CI also transfers both the original clang-linked executable and the patched, re-signed generation from the Apple Silicon execution fixture for this audit. That cross-runner check awaits native CI. This milestone supplies a verifier for later native emission and incremental re-signing.

## First ARM64 Mach-O output

The standalone host lays out one text contribution with 16 KiB segment alignment, resolves the named entry and writes a SHA-256 ad hoc signature with 4 KiB code slots. The Linux differential fixture selects the second instruction and compares text and entry offsets against ld64.lld. A separate macOS CI gate verifies the signature with codesign and executes the image, expecting exit 42. Native execution is pending for this writer. Cross-object relocations, unwind metadata and warm updates remain open.

Windows Server 2022 successfully ran the earlier two-frame PE fixture and recovered both caller contexts through RtlVirtualUnwind (workflow run 47602607326).

## Cross-object ARM64 branches

The clean Mach-O path places each text contribution at its requested alignment and resolves external BRANCH26 relocations from the ordinary object symbol table. Tests cover B and BL in both directions. The reader rejects an unexpected instruction, encoded addends, missing definitions and displacements beyond branch reach. The native execution fixture now tail-calls a function assembled into a second object.

## Branch reach on Apple Silicon

Distant branches share a three-instruction veneer per destination at the nearer end of the text. Moving all input contributions by a 16-byte-aligned prefix preserves their internal displacements. The veneer uses x16 and architectural 4 KiB ADRP pages inside a segment aligned to 16 KiB. A test places two branch sites more than 128 MiB apart and decodes both complete transfer paths against the target positions. When an island itself escapes branch reach the linker declines the image.

## Mach-O text address materialization

The PAGE21 and unshifted 64-bit ADD PAGEOFF12 handlers resolve against final text placement, after reserving branch islands. Tests cover same-page and next-page targets, arbitrary registers and rejection of encoded addends. The native fixture takes a function address across object boundaries and calls it through x16. Load/store page offsets and loader rebases remain separate work.

## ARM64 branch audit in Proverb

The writer passes the emitted instruction, original opcode, site and selected body or island to the compiled Proverb checker. A direction-sensitive subtraction checks reach without signed casts or overflow. The predicate rejects a call changed into a jump even if its destination still matches. Lean proves the mathematical reach interval and uniqueness of the field. The host still selects the symbol and island, and the proof covers the arithmetic model. It does not certify Mach-O symbol resolution or the compiler translation.

## Apple read-only literals

The writer lays out ordinary __TEXT,__const contributions after the code and branch islands. Their alignments and symbol offsets survive packing. ADRP/ADD can materialize their addresses. Integer LDR instructions encode page offsets in units of the access width, so a misaligned target must be rejected before publication. Tests cover byte, halfword, word and doubleword loads, a constant symbol at byte offset three, and refusal to use a constant as an executable entry. The native fixture reads its return value from a second object's constant section.

## Windows storage replay

The five-backend replay of the compiler archive trace passed on Windows Server 2022 as well as Linux and macOS in [CI run 47603324237](https://github.com/nikhilgarg28/proverb/actions/runs/47603324237). On Windows, packed storage took 7.76 ms cold, 2.18 ms unchanged and 2.24 ms for the body edit. LMDB took 14.49, 1.33 and 7.88 ms respectively. These are storage replay medians. Packed storage remains the portable default for this workload.

## Apple writable pointers and ASLR

The Mach-O writer resolves aligned unsigned 64-bit data relocations with zero addends. It places initialized data in a separate read/write segment and emits the preferred addresses plus a dyld rebase stream in __LINKEDIT. A separate decoder evaluates that stream before publication and checks its coverage against the input relocation sites and preferred pointer values. Tests include a multi-byte offset, a damaged pointer and a missing loader entry. The native fixture now calls a function through a writable pointer so that execution also exercises the system loader. Native qualification is still pending. Chained fixups and imported pointers remain outside this subset.

Adjacent pointer slots share one dyld count operation. The regression fixture emits 11 bytes of rebase instructions for a run of 128 pointers and one distant pointer. The previous per-site encoding required 502 bytes for those same offsets. The independent decoder visits all 129 sites.

## Apple compact-unwind lookup

The linker reads local section and named-function relocations from ordinary __compact_unwind contributions and writes __unwind_info with a sorted index and regular second-level pages. It preserves gaps between covered ranges and rejects overlapping rows, personalities, exception tables and unsupported encodings. Page addresses are resolved after branch islands have moved the code. The differential fixture queries every byte of two functions in both the Proverb-linked and ld64.lld-linked image. A 600-function fixture exercises three lookup pages and the terminal range boundary. This qualifies the lookup representation for frameless leaves and canonical FP/LR frames. Native stack walking, saved-register masks and DWARF fallback need separate coverage.

ARM64 compact unwind can name five integer register pairs and four floating-point pairs. The reader now preserves these masks and a frameless function's stack size in 16-byte units. It rejects reserved bits and descriptions whose saved pairs would exceed the stated stack. Tests enumerate all 4096 low-bit patterns. These checks validate the input encoding and its representation in the output. They assume the input object accurately describes the instructions in its own prologue.

The native macOS job now launches the cross-linked fixture under LLDB. It breaks immediately after a frameless leaf reserves 32 bytes and requires the recovered caller PC to equal the instruction following the call. It also checks that unwinding the caller's saved FP/LR reaches platform startup. This gate requires an Apple Silicon runner with debugger access and is awaiting execution.

## Reusing complete Mach-O and PE generations

The Linux host now shares the private generation store and publication code across all three output formats. Mach-O and PE clean layouts are deterministic, so each receipt binds the linker identity, target, entry and ordered object digests independently of the previous image. A private image must match its digest before reuse. A content-addressed hit opens zero objects. Tests remove the objects, damage the public and private images separately, change the entry and target, and replace an input with bytes that disagree with its name. They check output integrity and recovery for both formats. A changed request still invokes the clean target writer; incremental relocation on an edit remains open.

## Streaming exact-generation restores

A historical hit opens the generation once. On filesystems that clone, the host hashes the fresh clone. On other filesystems it hashes each 32 KiB chunk as it writes it. A damaged generation resets the private candidate before retrying the ordinary link. This removes a full-image allocation from the historical restore path.

On Linux, 23 interleaved samples restoring an 8 MiB PE fixture from a digest-addressed request with its object offline took 8.42 ms median before and 6.29 ms after. The 19,557-byte BLAKE3 workload took 1.13 ms before and 1.23 ms after for a historical restore (17 samples each, separate runs). Each BLAKE3 executable returned the expected digest. The observed gain was confined to the large-image fixture.

## Core-check cache compatibility across driver builds

The core checker and syntax parser now use a shared build-time fingerprint routine. The checker includes its own crate, its local target-layout dependency, Cargo manifests and lockfile, rustc version and build configuration. Driver-side local receipt storage also includes the receipt implementation, package selection, target and cfg in its namespace. Custom compiler wrappers or flags retain whole-tool isolation. Body, signature and dependency comparisons still run when a stored receipt is loaded.

A release CLI test builds a library, replaces the driver executable and observes one parsed source file and one core function reused. A separate offline build probe edits the parser, checker and target-layout dependency independently, then undoes each edit and verifies the observed revisions. The remaining source and backend stages still use broader namespaces.

Windows Server 2022 also passed the updated native PE execution and unwind test in [run 47604879566](https://github.com/nikhilgarg28/proverb/actions/runs/47604879566). It exercised the generated caller and larger callee frame under RtlVirtualUnwind.

## Frontend snapshot compatibility

Whole frontend snapshots and test registration now have a stage-specific namespace. Its revision includes the driver sources, syntax, resolution, types, elaboration, core checking, package selection, target layout, the embedded standard library, build configuration and the lockfile. Parser and checker receipts retain their narrower revisions. Local package selection, configuration and source projection still participate in cache keys. Custom Rust flags or wrappers select the whole-tool fallback. Native object and per-item source caches still use the broader tool namespace.

The driver integration test copies the driver to a different inode and observes a frontend hit, a parser hit and a reused core body. The offline build probe changes a Cranelift source file, an elaboration source file and the embedded integer template independently and checks the resulting frontend, parser and checker revisions. The frontend corruption test now damages the stage-specific blob and checks recovery.

The 49-case warm-versus-clean oracle passed at 32 modules and 16 functions per module. Five separate runs without the extra oracle work had median wall times of 119.78 ms cold, 20.75 ms unchanged, 50.24 ms after one body edit and 32.47 ms on undo. The custom linker handled all of those samples. The body edit took 2.42 times the unchanged build, so the 1.25× target remains open.

## Cranelift artifact compatibility

Cranelift objects and function stencils share a native stage namespace. It covers the driver's native object keys and receipt codec, Cranelift lowering, shared codegen and erase, core definitions, target layout, the lockfile and build configuration. The native module store still checks an object's content digest before returning its path. Module archives merge concurrent publications under a lock shared by compiler executables using the same stage revision.

The revision probe checks that editing one backend source invalidates the native stage while preserving the frontend snapshot, parser and checker revisions. Editing elaboration or the embedded integer template does the reverse for the two affected cache namespaces. The CLI fixture verifies an object hit with a replacement driver. Per-item source caches and other backends still use broader cache keys.

Seven runs each of the repository's linker and code-organization test packages measured cold, unchanged, edited and focused test runs. Median wall times were 121.19, 34.59, 85.30 and 29.95 ms for the linker package and 81.64, 15.42, 49.50 and 14.75 ms for code organization. Both packages restored their hosted runner for every unchanged and focused sample. Every cold and edited sample used the system fallback because the native launcher has no runtime implementation for the backend's imported `abort`. These measurements leave hosted test qualification open.

## Per-item source artifacts across driver replacements

Module signatures, typed bodies, lowered bodies and source proof archives now share the frontend revision. The driver replacement test edits one of two functions after swapping the executable and checks that the unchanged function still reuses both its type and lowering artifacts. Archive locks live with their stage so that two compilers using the same snapshot format merge changes safely. The storage benchmark captures traces from the new namespace.

The 49-case warm-versus-clean oracle passed again. In the five-sample Linux storage replay, the 1,093-entry body edit hit 1,091 entries. Packed storage took 1.40 ms cold, 0.97 ms unchanged and 0.85 ms for the body edit. LMDB took 3.88, 0.52 and 1.21 ms respectively. These are storage operations, with end-to-end timings reported separately above.

## Linux test runtime and runner reuse

The opt-in Linux x86-64 Cranelift test path supplies private runtime entries for generated fatal checks, overlapping copies and fills. Fatal checks write to the captured stderr stream and terminate the child with exit status 134 before it writes a report. The default hosted backend still uses its existing libc path. The native test configuration emits PC-relative address references to symbols in the same linked image. It emits PLT32 for direct calls, so the system linker can resolve dynamic imports if the standalone link declines. The report protocol and checked source termination rules are unchanged.

The native integration test exercises both copy directions, byte fill, the numeric report ABI, a generated assertion failure and the later passing test. It also exercises the system path and the absent-tool fallback. A narrower test selection reuses a cached native suite, tracks the full dispatch table and verifies the executable content digest. A damaged cached executable forces a rebuild. The source revision, linker content and invocation environment participate in the key. The native runner uses the driver's existing local artifact storage, so the general byte-budget and retention work still applies.

Seven Linux replays of each repository package used Proverb for every cold and edited link and restored a native runner for every unchanged or focused run. Median wall times for cold, unchanged, single test edit and focused runs were 110.73, 33.60, 64.33 and 25.58 ms for the linker package and 63.81, 14.33, 33.80 and 13.44 ms for code organization. Median link times on the one-test edit were 4.26 and 3.61 ms. Earlier hosted fallback samples took 17.25 and 17.26 ms for the system link alone, following a failed native attempt.

Runner reuse resolves the selected executable before fingerprinting it. A regular file without execute permission earlier on PATH cannot stand in for the linker that actually ran. The native fixture shadows the executable with such a file, follows the real linker to its installation, replaces it after caching a suite, and verifies that the new linker runs instead of restoring the old executable.

## One stored image per native test generation

Native test selections now point at the linker's digest-named executable. The driver hashes the image before restoring it. An absent or damaged image triggers the usual link path, including after off-path collection. The collector removes checksummed request receipts that point to generations it evicted while keeping placement metadata available for already published executables.

Seven Linux replays of each repository workload kept 90,624 bytes of linker images after one test edit in the linker package and 33,184 bytes in code organization. Each cache contained a cold and an edited generation and zero bytes of duplicate driver test executables. The median edited run took 56.54 and 27.73 ms respectively. Focused runs reused the existing image for all samples.

## Binary frontend snapshots

Whole frontend snapshots use a versioned MessagePack format. The encoder keeps field names because core declarations omit some optional fields. The decoder requires one complete record after validating the blob digest. The existing clean-build oracle and corruption test still check recovery. The parser, runner metadata and public core files retain their existing formats.

Nine interleaved runs per codec built a 32-module package with 16 functions per module, repeated the build, changed one body and restored it. The first snapshot shrank from 320,977 to 214,467 bytes. Median unchanged snapshot read and decode dropped from 3.50 to 2.55 ms. Median measured compiler time was 20.09 versus 18.23 ms unchanged, 49.39 versus 46.56 ms for the body edit, and 24.40 versus 23.76 ms on undo. Cold builds measured 104.42 versus 107.33 ms. The 1.25× body-edit target remains open.

The first Apple Silicon executable written by this linker passed strict codesign verification and returned 42 on the native runner in [CI run 47605523015](https://github.com/nikhilgarg28/proverb/actions/runs/47605523015). The later fixture that combines cross-object relocations, loader rebases and LLDB stack walking is awaiting its native runner.

## Stable source archive addresses

The driver now uses the full logical module digest already assigned to native objects when opening source archives and native stencils. Typed and lowered bodies share a bucket derived from the function name and its occurrence among functions of that name in the module. Adding a differently named function changes only the new bucket. The existing full artifact key still validates numeric references in decoded bodies. Inserting a module can therefore keep its neighbors' archives and history while invalidating entries that depend on renumbered declarations.

The insertion test builds a three-helper module, inserts an earlier module and a helper, and verifies that the existing archive files keep their paths. The old modules gain exactly one typed-body and one lowered-body bucket. The fresh compiler oracle agrees with the executable, and at least three native function stencils are reused. Same-name and anonymous identity transfer and semantic replay of renumbered references remain open.

The five-sample Linux storage replay captures 1,095 active entries at the helper insertion, compared with 1,152 when obsolete ordinal buckets were still captured. A single body edit had 1,091 of 1,093 entries hit and a median packed storage time of 0.89 ms. The helper insertion itself still invalidates the conservatively checked source revisions.

## Typed scalar bodies after declaration renumbering

Checked numeric, boolean, character and unit bodies with ordinary direct calls can now replay across changes in numeric declaration IDs. Current name resolution supplies each call's qualified declaration and signature. Cached call sites are relative to their owning function and are rebound to the current function IDs on load. The cached type arena is restricted to scalar types. Generic arguments, contracts, lending and trait dispatch keep the existing conservative key. Lowering still uses that conservative key as well.

The driver regression inserts an unrelated module, verifies the result and typed-body cache hits, retargets an import to a different function with the same signature and checks that it runs, then changes the original callee's argument type and checks the compiler rejects the old call. Every successful run compares its incremental artifacts with a fresh build. The full driver suite passed 73 tests.

In eleven interleaved Linux runs of `proverb check` over 32 modules with 16 functions each, adding a helper reused 513 of 528 typed bodies, up from zero, and adding an unrelated struct reused 513 of 527, also up from zero. Median elapsed time changed from 53.59 to 52.94 ms for the helper and from 63.97 to 58.26 ms for the struct. Editing a single body reused 526 of 527 in both versions, with medians of 36.89 and 35.93 ms. Lowering and later stages still account for work on these edits even when the type checker reuses nearly every body.

The 49-case warm-versus-clean sequence passed, including seven rejected edits and zero linker fallbacks. The five-sample storage replay found no changed encodings for identical keys. Across typed bodies, lowerings and module signatures, the helper and struct edits respectively hit 513 and 515 of 1,095 active entries, up from zero and two before the change.

## Scalar lowering across declaration renumbering

Runtime-only scalar functions carry the same binding revision into elaboration. The lowering key records the current core name of the function and the core name at each direct call site. Proof-aware lowerings, logical recipes, intrinsic selection and lifetime obligations continue to require the existing exact revision. Fresh and replayed lowerings are compared after relocating their source markers.

The module-insertion test now requires cache hits in both type checking and elaboration. In eleven interleaved Linux runs against the typed-only revision, helper insertion went from reusing none of 514 lowerings to 513 of 514. Median `proverb check` time went from 64.36 to 54.17 ms. Unrelated struct insertion went from reusing none of 513 lowerings to all 513, with medians of 72.98 and 56.76 ms. These are checks of a generated 32-module, 16-function-per-module package.

All 73 driver tests and the 49-case warm-versus-clean oracle passed. Five storage replays had stable encodings and hit 1,026 of 1,095 combined entries on helper insertion and 1,028 on struct insertion.

## Separate typed and elaboration archive revisions

Module signatures and checked bodies now have a separate cache namespace from lowered bodies and source proof recipes. Their revision covers type checking, resolution, syntax, the shared Core and target definitions, the embedded standard library and the archive codec. The elaboration revision also covers elaboration. A whole frontend snapshot additionally observes package selection and the driver's snapshot boundary. The selected package graph, cfg and target still scope all three namespaces. Compilers built with custom Rust flags retain whole-tool isolation.

The build-script probe changes type checking, elaboration, package selection, Cranelift and the embedded integer template independently. It verifies which cache revisions change and that undo restores the original revisions. A driver unit test publishes typed, lowered and proof receipts and changes the lowering namespace. The typed receipt still hits and both elaboration receipts miss. The four driver unit tests and 73 CLI tests passed.

The 49-case Linux oracle matched a clean build, including seven rejected edits, with zero fallbacks across 39 binary links and two test links. Five archive-storage replays retained the previous hit counts. Packed storage took 0.90 ms median for a body edit, 0.97 ms for helper insertion and 1.06 ms for struct insertion on that trace. These timings measure storage replay and separate it from full builds.

## Source archives across dependency graph changes

Typed and elaboration archive directories now follow the selected root and target. A scalar receipt can cross dependency graphs when the owning module has a stable route and current resolution agrees with its key. Other source receipts include the complete selected dependency graph in their keys. A module stored by local ordinal also remains bound to its graph. Whole frontend snapshots, native objects and link state keep their existing graph namespaces. Source archive history is bounded per item across the dependency configurations that now share the directory.

The archive unit test confirms that a graph change preserves a scalar record only for a stable module identity. The CLI test checks both source stages after inserting an unused dependency and retargeting an alias to a different package. It checks each result against a fresh build. All five driver unit tests and 74 CLI tests passed, as did Linux native integration.

In eleven interleaved Linux runs of the 32-module package, adding the dependency reused 514 typed and 514 lowered bodies, up from zero. The median check took 51.55 ms, compared with 58.15 ms before. Retargeting the alias reused 513 bodies in each stage and left two lowerings to recompute. The median check took 52.69 ms, compared with 60.46 ms before.

The recurring warm-versus-clean workload now includes both manifest edits. The expanded 52-case Linux run passed, including seven source rejections, 42 binary links and two native test links with zero fallbacks.

## Exact development executable object lists

The driver records an ordered binary list of module input keys and object digests for a development Cranelift executable. It reads the list after checking core and validating the entry. The key incorporates the exact selected source revision, frontend and native implementation revisions and the effective ISA and code generation settings. A hit checks every module mapping and hashes each referenced blob. It skips runtime erasure, backend preparation and object planning, then uses the configured linker. A missing or damaged record or object takes the ordinary compilation path. The entry and IR checks run before an object list is first stored. Release, test, C and LLVM compilation keep their existing paths.

The driver regression checks byte-identical warm output, repairs a damaged object, and constructs a checksummed receipt with two valid objects reordered. Verification rejects the reordered list before publishing. All 80 driver tests, the 52-case warm-versus-clean oracle and the Linux native integration suite passed. Under incremental verification the driver independently generates the object list and compares it with the stored order.

In eleven interleaved Linux builds of the 32-module workload, median unchanged time fell from 18.71 to 15.32 ms and undo from 25.22 to 21.10 ms. Checking the ordered list took 0.57 ms on the unchanged build. Separate cold and first-edit timings varied between runs. In the final run they were 140.51 to 133.16 ms and 55.44 to 49.56 ms respectively. The final first edit was 3.24 times the unchanged build, so the 1.25× target remains open.

An executable importing the repository's linker library and exercising `fits_region` took 14.56 to 12.74 ms unchanged and 14.97 to 12.49 ms on undo across eleven paired samples. The first body edit took 45.29 and 45.51 ms. Both compilers fell back to the system linker for that workload because the standalone binary linker does not supply the library's imported `abort` symbol. The cached list also benefits the hosted fallback.

## Fatal checks in standalone Linux development executables

Linux x86-64 development executables selected for the standalone linker use a private diagnostic call. Cranelift's PIC lowering uses the GOT for a message address and for a distant call, so the compiler now passes a diagnostic index in a direct call to a hidden symbol. Both launchers assemble the same table of relative offsets from the compiler's messages. Its digest is part of the symbol name. The standalone startup writes the message to stderr, restores the default `SIGABRT` disposition, unblocks the signal and raises it on the calling thread. The platform fallback supplies a small libc adapter. Release, C code generation and the existing test-child report protocol keep their existing behavior. Linux syscall and signal behavior is exercised by the native fixture.

The native test checks explicit abort and a failed assertion through manifest and loose-source builds, with the system path and a forced fallback. Each program still raises `SIGABRT` and emits the expected diagnostic if the parent ignored and blocked that signal. This test also covers the driver selecting the native linker for a loose-source build.

In eleven paired Linux builds of a program importing the repository's linker library, every old build fell back on `abort` and every new build used the standalone linker. Cold, unchanged, first body edit and undo took 45.07, 12.02, 36.13 and 12.11 ms before and 27.07, 9.36, 18.07 and 9.79 ms after. The 52-case warm-versus-clean sequence passed with zero fallbacks across 42 binary links and two native test links.

Windows also ran the cross-linked PE executable and unwound both frames successfully. Apple Silicon verified the cross-linked Mach-O signature and ran its rebase fixture. LLDB skipped the frameless leaf's caller. The target milestone remains open for the Apple unwind issue. [CI run](https://github.com/nikhilgarg28/proverb/actions/runs/47606843721)

## Mach-O debugger function boundaries

The compact-unwind fixture on Apple Silicon exposed a second debugger input. LLDB's Mach-O reader needs a symbol table before it reads function starts and establishes frame ranges. The writer now records selected text, constant and data symbols at their final virtual addresses. It emits sorted function starts from the selected text definitions and compact-unwind rows after veneer placement. The tables live in the signed `__LINKEDIT` region and participate in the image UUID.

The Linux linker tests read the emitted symbols and function-start bytes back independently. They also change a signed function-start delta and check that verification rejects it. Apple Silicon verified the signatures of both fixtures, ran the pointer rebase and the ARM64 veneer across a 128 MiB gap, and unwound a frameless leaf and its caller under LLDB. Windows ran the AMD64 fixture with absolute pointers and zero-filled data, and the Windows runtime unwound both frames. On each OS a separate job published a generation while an earlier executable was running. These results qualify the currently supported input subset. Driver rollout and timing qualification are tracked separately. [Native CI run](https://github.com/nikhilgarg28/proverb/actions/runs/47614998656)

## Avoid repeat source analysis on scalar replay hits

The type checker now looks for the scalar receipt before constructing the graph-specific body key. It keeps the resolved revision inputs so a downstream stage can still construct the exact key when needed. Elaborating a classified scalar body skips the full typed-proof syntax scan. The classifier excludes proof syntax, logical calls and contracts. A debug assertion compares the classification with the full scanner, and the ordinary proof propagation and Core admission still run.

In thirteen paired Linux runs of the 32-module workload, median time after a one-body edit went from 55.28 to 52.53 ms. Type checking went from 5.72 to 5.24 ms and elaboration from 8.27 to 7.87 ms. Unchanged builds measured 16.20 and 16.42 ms. Cold builds measured 112.52 and 122.19 ms in the same run. The build still does whole-program erasure and preparation on changed source, and the single-body edit target remains open. All 80 driver tests and the 52-case clean-build comparison passed.

## Source-scope receipts exclude diagnostic positions

The checker first verifies that a lexical overlay erases to the exact checked body. The receipt hashes the full body once, followed by the overlay's structure and scope IDs. The overlay key skips duplicated statements and operands. It retains location wrappers while excluding their diagnostic numbers. The regression changes the site and diagnostic name, verifies reuse, then shortens the lifetime of a call guarantee and verifies rejection at the new site.

The Lean source-scope model proves that changing one diagnostic wrapper's site number preserves its successful state and journal. This lemma describes the scope checker. The Rust encoding of receipt keys and the hash remain outside the model.

In thirteen interleaved Linux runs of the 32-module workload, median source-scope checking on a body edit went from 3.50 to 2.52 ms. Median build time went from 49.39 to 47.65 ms and unchanged time from 15.39 to 15.68 ms. All seven source-scope tests, 80 driver tests and the 52-case clean-build comparison passed. The affected crates also passed strict Clippy after correcting a lint in the earlier reordered-object test.

## ELF module extents in the previous image

An edited ELF link reuses already-relocated sections directly from the previous executable. A generation-bound sidecar indexes the old file offsets by the object digest, current virtual placements and referenced binding addresses. Each destination can move in the file while retaining its virtual address. This replaces per-module payload files with one index and copies each section into the new image once. Missing, truncated or damaged indices leave the placement and relocation paths available. The independent auditor still resolves the original objects and checks the reconstructed image before publication. In Lean, `copyFrom_matches_render` equates a bounded copy from an audited range with rendering afresh when the relocation inputs agree, at any destination file offset. The host's index codec, hashing and extraction of those inputs are covered by the Rust audit and regressions.

The BLAKE3 known-answer benchmark used 48 separately named copies of the portable compression object to exercise linker scaling. Across two Linux runs of 23 samples per build, single-edit link medians went from 6.38–7.05 ms to 4.36–4.73 ms. Cached-object links that seeded generation state went from 11.83–12.42 ms to 4.39–4.59 ms. GNU ld took 5.38–5.64 ms and rust-lld took 7.13–7.33 ms over the same runs. The two-object case measured 2.63–2.66 ms before and 2.69–2.81 ms after, so the file-count savings showed up on the scaled fixture. The native suite checked corrupt-index recovery and a file-offset change induced by growing read-only data. The 52-case warm-versus-clean edit sequence also passed.

## Defer erasure layouts on native artifact hits

The driver admits the current checked core and validates the entry before looking up the ordered native objects. The monomorphic erasure layout scan now runs on the first request for erased IR. Command-line builds that reuse their exact native objects skip the scan along with erasure and backend preparation. Cold and changed builds still prepare the layouts once. The eager `Checked::new` path continues to prepare layouts for callers that measure repeated erasure on the same checked input.

In 13 paired Linux runs of the 32-module workload, median unchanged build time went from 15.20 to 14.68 ms. Single-body edits measured 41.28 and 41.40 ms, and cold builds measured 68.19 and 67.20 ms. The old combined admission and preparation time for an unchanged build was 1.73 ms and the new admission-only time was 1.64 ms. The gain applies to restored native builds. Changed builds still run the whole layout scan and missed the 1.25× target. Both erasure unit tests and all 52 clean-build comparisons passed.

## Preserve linker state across driver replacements

The driver now stores link generations in `linked-v1` by root target and its configuration. Driver replacement and dependency insertion share one directory. Image receipts bind the linker's own tool identity and ordered object inputs. The object list includes the native startup, and executable requests also bind the entry symbol. Module receipts use the linker identity and each object's relocation inputs. Older driver directories can remain on disk and the first link in the new directory seeds fresh state. The native test harness still keys its runner selection receipts on the driver identity and verifies each executable's digest before launch.

The Linux integration suite edits a module after replacing the driver and verifies that the transmitted object still references section bytes from the previous image. The result matches an audited link from the original object bytes. A separate fixture changes the linker executable and verifies a miss in both its image and module receipts. In 15 paired runs on a program that imports the repository's linker library, holding the driver's other caches constant, keeping the link state across replacement reduced median link time from 3.07 to 1.32 ms and median build time from 10.89 to 9.02 ms. Every resulting binary returned the expected status.

## Runtime receipts and proof-only edits

The runtime checker consults whether a callee requires a typed certificate. The receipt key now records that property. The regression adds a requirement to a callee that already had a certified postcondition. Before the fix the old caller receipt survived and the warm checker accepted the call. After the fix the warm and clean checkers both reject the caller. The regression uses the Lean-exported rejection and a certified unconditional contract.

Core admission validates the logical environment and rechecks typed certificates before it consults runtime-body receipts. The runtime check reads prepared declarations and the kind of each contract. Its memo no longer hashes the logical-expression definitions already checked during admission. The test adds a well-typed theorem and reuses the checked runtime bodies, then changes the theorem to an ill-typed declaration and verifies rejection before any hits. This concerns the Rust memo boundary. The Lean-exported fixtures continue to check the ordinary Core judgments.

The edit harness now rewrites a certificate through a local proof binding and compares executable bytes before and after the edit. History version 4 records stage elapsed time and worker time separately for builds and tests. On the 32-module Linux workload, 15 paired runs reduced median proof-edit time from 44.01 to 42.53 ms. Scoped runtime checks and Core body checks each went from 514 recomputations to zero. No native objects were regenerated in either build. The native link median was 1.52 ms before and 1.65 ms after. Frontend work dominates the remaining cost.

## Batch native module-key hashing

Each native object lookup encodes its layout, imported ABI and projected runtime bodies. The JSON encoder previously sent each short token directly to BLAKE3. The module key now batches each encoded value in a reusable buffer and hashes the same bytes. A worker retains space for its largest record. The whole-program object path still hashes directly so it can stream larger inputs.

In 13 paired Linux runs with 16 functions per module, median native module work after a body edit went from 2.05 to 1.68 ms at 32 modules and from 4.62 to 2.88 ms at 96 modules. Median end-to-end body edits went from 48.00 to 43.67 ms and from 124.81 to 117.74 ms, respectively. Both compilers regenerated exactly one object in each case. A small program importing the repository linker library measured 27.60 and 29.30 ms across 11 paired body edits. The 55-scenario audit compared the cached object path with independent code generation and saw zero native fallbacks.

## Frontend revision inputs in the driver

Whole-frontend snapshots now fingerprint the driver's input selection, manifest and package graph, trust checks, snapshot codec and test discovery. Revisions still cover the frontend crates, embedded standard library, target settings and Rust toolchain. A change to native object preparation affects the native revision and preserves the frontend revision. A change to link-delta transport preserves both. Pipeline and trust edits invalidate the frontend snapshot. The stage mutation probe exercises those cases through the compiled build scripts. Driver code shared across stages, including the cache codec, still invalidates its consumers together.

## Per-function erasure experiment

The prototype reused each admitted Core body's revision, the ordered function headers and the prepared type IDs to look up erased IR in its module archive. Verification recomputed the cached body and compared the result. On the 32-module fixture a body edit reused 512 erased functions and regenerated one. Across 13 paired runs, median erasure increased from 1.02 to 1.97 ms and median build time increased from 42.95 to 44.57 ms. A second fixture with 32 larger functions reduced erasure from 1.95 to 1.55 ms while median build time increased from 65.27 to 66.93 ms. All 55 edit comparisons passed. The implementation is left out of the build path. Replaying each buffer still requires whole-program type preparation, reconstructing runtime IR and walking it in backend preparation.

## Object reads during an edited link

The standalone linker reads and hashes objects serially. The compiler schedules native module work on a worker pool and can write an input delta concurrently with the linker subprocess. On the 48-copy BLAKE3 fixture plus its entry object, a syscall trace of an actual edit read 403,256 bytes from 49 objects, 404,581 bytes from the published predecessor and about 12 KiB from other inputs. Reflink returned `EOPNOTSUPP` on the benchmark filesystem, so publication took the copy path. The trace establishes the number and size of the I/O operations. Its timings include tracing overhead and do not establish how much latency an async implementation could hide.

## Why two edited objects still cost more than a full link

`tests/profile.py` now runs a fixed two-object edit across increasing input counts. It times mold 3.0.0 and Wild 0.11.0 on the same cached objects with static PIE and section GC disabled. The first Wild run dropped unused sections by default and produced a 5.6 KiB image at the largest input. Disabling GC increased that output to 7.46 MB, comparable to mold. Proverb's stable packing yielded 8.92 MB. Each measured command runs in a fresh output directory, starting from the same predecessor where applicable. Timed runs exclude `--stats`. Separate runs measure the phases and every sample runs the published BLAKE3 digest check.

With 1,026 inputs, 8.87 MB of objects and five CPUs available, the original warm link took 54.85 ms while retaining 1,024 modules. A clean Proverb link with independent audit but no cache took 33.64 ms. Seeding the audited cache from clean inputs took 50.13 ms. Mold and Wild took 28.25 and 28.42 ms. Each total is the median of 25 samples.

| Hypothesis | Evidence and outcome |
|---|---|
| Placement churn or relocation dominates the edit | The predecessor supplied 1,024 modules. Relocation and copying recovered section bytes took 2.40 ms. Finding the placements and bindings still cost 9.14 ms, because that work walked the whole input set. |
| The warm path spends too long reading and hashing all objects | It spent 12.36 ms reading and hashing them and another 5.09 ms reading and hashing the predecessor. A bounded four-worker input reader cut the object phase to 5.97 ms and the edited link to 45.61 ms. The reader keeps input order and the original digest checks. |
| Rebuilding delta hints repeats work on unchanged output | That phase took 6.36 ms with parallel input loading. The extent index now carries forward a section's digest when its bytes are recovered, including when its file offset changes. Reconstructed objects still must match their requested digests. The section-index phase fell to 0.14 ms, and the edited link took 42.67 ms. |
| Reflinks alone explain the gap | The filesystem declined reflink and published the full image. Publication and storing the private generation together took about 2.3 ms on the original run, too little to account for the 26 ms gap. |
| The driver workload will show the same phase mix | With 98 actual Cranelift objects, two source modules changed and the link inputs totaled 784,488 bytes. Whole-image audit took about 5.3 ms by itself. Relocation and recovered section copying took about 0.3 ms. A warm edit took about 14.7 ms while the clean mold and Wild links took 7.6 and 6.2 ms on the same object set. |
| Parallel independent verification can close the remaining gap | The auditor shares the immutable object parser views and independently resolves definitions and checks bytes. A bounded pool audits object sections and relocations with errors reported in input order. At 1,026 objects, audit fell from 6.71 to 3.72 ms and the edited link from 42.67 to 38.65 ms. Mold and Wild measured 32.22 and 27.63 ms in that run. On the compiled workload, audit fell from 5.06 to 4.01 ms and the edited link from 14.01 to 13.70 ms. Stub verification alone still took 2.08 ms. Mold and Wild measured 7.17 and 6.34 ms. |

The remaining work scales with the number of unchanged sections and symbols. The next design checkpoint is to give the linker versioned, checked module inventories and reuse prior placement and verification only for sections whose inputs, relocation sites and target bindings are unchanged. New modules and changed bindings must fall through to ordinary verification. Use the full independent audit as the comparison oracle, including corrupt and stale metadata, symbol changes, and outputs rebuilt from either object files or deltas. Rerun this benchmark with the changed-object count held at two while growing the unchanged input. This tests whether the edit cost flattens and beats the best clean linker on the same inputs. The `audit_*` phases in the JSON are subdivisions of `audit`.

## Qualifying a 2× edited link

The threshold is half the fastest clean median for the same retained objects. The benchmark interleaves both Proverb revisions with mold 3.0.0 and Wild 0.11.0. Each row uses 25 timed links per tool, plus 11 phase samples. Every resulting executable runs and returns the expected digest or exit status. The filesystem declined cloning. Times are median wall-clock milliseconds.

| Two-object edit | Prior Proverb edit | Updated Proverb edit | Proverb clean | mold clean | Wild clean | Qualification target |
|---|---:|---:|---:|---:|---:|---:|
| 1,026 objects, BLAKE3 | 37.91 | 35.06 | 22.95 | 27.64 | 26.38 | 11.48 |
| 1,026 objects, repeat | 38.70 | 38.54 | 22.96 | 31.73 | 28.74 | 11.48 |
| 98 objects, from Proverb and Cranelift | 14.11 | 12.51 | 11.06 | 11.35 | 6.73 | 3.36 |

Restricting the previous linker to one CPU raised the 1,026-object edit median from 40.11 to 46.81 ms. Object loading rose from 5.19 to 13.36 ms and audit from 3.57 to 6.45 ms. The 66-object fixture stayed below the object loader's worker threshold and showed no comparable phase gain. The driver starts the linker as a subprocess, and can send deltas from a separate driver thread. The linker owns its scoped workers. Large object reads and the per-object part of the audit use up to four threads per phase, including the main thread. Object reads are blocking. Placement, symbol resolution and publication are serial.

Placement reused the already-derived BLAKE3 key context, deferred free-list construction until an arena needed a new extent, and sized the image once per permission class. The repeated BLAKE3 run cut placement from 8.59 to 6.84 ms. Its overall median moved by less than 0.2 ms in that run. The stage improvement held across both runs.

Stub auditing called the checked Proverb verifier on each jump. `u32 as i128` still produces P0300 during elaboration, so the verifier kept its complete bitwise widening loop and added direct handling for zero and all-ones words. Addresses and small signed addends use those upper words frequently. On the compiler-generated objects, stub checks fell from 2.47 to 1.58 ms. The general range and byte checks still run. Total integer widening would remove the remaining conversion loop.

In the repeated large run, predecessor loading and hashing, object loading and hashing, publication and history writes totaled about 13 ms of phase medians. Even subtracting all of those phases from the 38.54 ms link leaves roughly 25 ms. Overlapping them cannot account for the gap to 11.48 ms. The next experiment should hold the edit at two objects and measure whether independently checked module inventories eliminate the repeated input parse, placement scans and audit work for unchanged modules. Keep the full audit available as an independent comparison. Measure publication separately once more of the warm path scales with the edit.

## Clean-link parity with Wild

The Cranelift fixture exposed the clean gap. Both linkers used the same 98 objects, static PIE and section retention. Wild 0.11.0 spent 0.65–0.70 ms opening inputs, 0.38–0.54 ms loading the symbol database, 0.19–0.23 ms resolving symbols, about 1 ms in layout and 0.70 ms writing output. These are separate `--time` samples. Proverb's input time was comparable. Its previous clean path spent 1.55–1.78 ms on symbols and binding receipts, 1.60–1.68 ms on placement, 1.59–1.61 ms on relocation and 3.13–3.23 ms on independent audit. Its canonical entries also require stub encoding and verification.

- The ELF verifier now checks `S + A - P = sign_extend(F)` using four 16-bit digits and the signed extension beyond bit 64. This avoids the earlier repeated `u32` to `i128` reconstruction loops. Stub checks fell from 1.53–1.58 ms to 0.33–0.35 ms. Lean proves digit and carry equivalence, arithmetic bounds and the signed field range. The Rust test checks 2,400 input combinations against wide arithmetic and catches an intentionally omitted carry check.
- Clean links skip preparing module binding receipts. Seeded and edited links hash the same distinct imports in lexical order using the compiler's index or a deduplicated per-module scan. The clean symbol phase fell by about 0.6 ms.
- Parsed section ordinals index placements directly. Cache-free allocation returns offsets in input order with the same first-fit allocator. Persistent links retain stable placement identities. The clean placement phase fell from 1.60–1.68 ms to 0.65–0.76 ms on the Cranelift fixture. The native tests check byte equality between cache-free, clean-seeded and audited link paths on the same indexed objects.
- An independent audit checks each relocated field once when the link requires it. A cache-free standalone link without the full audit checks each field while writing it. All benchmark outputs run and check their expected status or digest.

Each row interleaves 31 wall-clock samples per mode and uses 15 separate phase samples. The edit changes the same two objects. Results are median milliseconds.

| Fixture | Previous clean | Clean | Wild clean | Clean with cache seed | Two-object edit | Edited target |
|---|---:|---:|---:|---:|---:|---:|
| Cranelift, 98 objects | 11.41 | 6.12 | 6.67 | 9.36 | 9.45 | 3.33 |
| Cranelift, repeat | 10.24 | 5.56 | 6.31 | 9.55 | 9.49 | 3.15 |
| BLAKE3, 1,026 objects | 23.92 | 15.91 | 27.61 | 34.75 | 34.20 | 13.81 |

Cache-free clean links now meet the Wild threshold on both fixtures. The ordinary seeded path still exceeds Wild's clean time. Edited links retain 96 of 98 and 1,024 of 1,026 objects' linked bytes respectively. They still read and parse every input, rebuild the global layout, resolve bindings, audit the full image and write generation metadata. In the Cranelift repeat, relocation and copying were only 0.19 ms while object loading, placement, symbols and audit totaled about 6 ms of phase medians. In the larger run, predecessor and object loading alone took about 10 ms and placement took another 6 ms. The next experiment needs audited inventories for retained modules with a digest-addressed input path. Ordinary file inputs still need content validation. Compare both paths with the same Wild baseline and force symbol movements and bad receipts under the independent audit.

## Replay payload-only edits from an audited image

The two Cranelift edits changed loadable payloads and preserved the objects' fixed bytes. Both scaled BLAKE3 edits grew a section and changed the ELF tables. For the first case, a full audit can establish an immutable recipe of input and image spans. The decoder bounds spans and excludes ELF and section headers, metadata tables and relocation fields from writes. A separate audit receipt binds the recipe and ordered inputs to the predecessor's actual image digest, entry point and linker identity. A replay changes only certified payload positions. `--audit` takes the full path. The Lean overlay theorem relates this byte substitution to rendering with unchanged metadata. ELF decoding and BLAKE3 identity are checked by the Rust implementation and comparison tests.

The benchmark checks byte equality between replay and full audit from the same predecessor before timing. The native suite exercises a streamed edit with both object files offline, an undo from the patched image, a complete post-edit audit and recovery from a damaged recipe. Recipe recording currently requires the compiler's import index on at least one input. An early version recorded recipes for every audited BLAKE3 fallback and added about 3 ms to the warm link without any hits.

These are medians in milliseconds from 31 interleaved runs with Wild 0.11.0 and the prior linker, plus 13 separate phase runs.

| Workload | Proverb clean | Wild clean | Prior two-object edit | Two-object edit | Edited target |
|---|---:|---:|---:|---:|---:|
| Cranelift, ordinary object paths | 5.65 | 6.28 | 9.99 | 3.52 | 3.14 |
| Cranelift, digest-addressed paths | 5.53 | 6.36 | 9.56 | 2.72 | 3.18 |
| BLAKE3, 1,026 objects | 16.05 | 28.98 | 34.74 | 34.73 | 14.49 |

The addressed Cranelift case qualified in two runs at 2.68 and 2.72 ms. Digest-addressed replay can omit the 96 retained object reads. The ordinary object path still checks the current contents of every file. Starting its bounded readers at 64 hashed inputs reduced that phase from 1.28 ms to 0.65 ms in successive runs. In BLAKE3, the entry's text grows from 87 to 88 bytes within a 128-byte slot and its final relocation moves from offset 42 to 43. The marker grows from six to seven bytes within a 16-byte slot. A path for these edits needs to verify the new sections fit their retained slots, that the old per-segment file bounds and exported addresses still hold, and that each edited relocation encodes its current binding. Only then can it reuse the rest of the audited image.

## Repair sections in the retained layout

Ordinary ELF objects with ordinal identities and no canonical stubs now have an audited recipe for section geometry, exports, and resolved imports. Edited objects go through the same ELF validation as a full link. Replay keeps the size classes, alignment, executable mappings and exported addresses, and resolves each changed object's imports from the certified binding set. It clears each edited slot, relocates the new bytes and runs the independent module auditor against the candidate executable. If any edit fails, the linker restores the predecessor buffer and runs the full link. The benchmark compares the complete candidate bytes against a full audit from the same predecessor before timing.

The native suite exercises a moved relocation, growth and shrinkage, export movement, a new import, growth beyond a slot, and a changed mapping end. The Lean model checks that a replacement's unfilled slot bytes become zero and that writes preserve bytes outside the slot.

The first scaled BLAKE3 repair took 22.84 ms against 33.97 ms for the prior warm path and matched the full audit. Reusing the verified predecessor buffer cut the repair phase from 3.44 ms to about 0.4 ms. An experiment overlapped the predecessor read with the ordinary object reads. That combined phase took 11.82 ms, compared with about 10.24 ms for the sum of the serial phase medians in the paired run. The linker kept the serial order. Delta decoding now uses the digest already calculated for the predecessor buffer.

These medians in milliseconds use 31 interleaved wall-clock samples and 13 separate phase samples against Wild 0.11.0. Both linkers receive the same object bytes and retain the same sections. Proverb's addressed runs use BLAKE3 names for the cached input files, as the driver does.

| Workload | Wild clean | Proverb clean | Clean + cache seed | Prior edit | Proverb edit | 2× target |
|---|---:|---:|---:|---:|---:|---:|
| BLAKE3, 1,026 objects, ordinary paths | 27.55 | 16.29 | 38.26 | 35.29 | 19.42 | 13.78 |
| BLAKE3, digest-addressed | 28.95 | 18.15 | 39.22 | 35.91 | 13.09 | 14.47 |
| BLAKE3, digest-addressed repeat | 26.80 | 17.44 | 37.48 | 33.54 | 13.02 | 13.40 |
| Cranelift, 98 objects, digest-addressed | 6.16 | 5.46 | 10.00 | 2.61 | 2.48 | 3.08 |

The final build passed both benchmark gates again. BLAKE3 measured 17.72 ms clean and 13.20 ms edited against Wild's 27.14 ms clean. Cranelift measured 5.43 ms clean and 2.60 ms edited against Wild's 6.63 ms clean. The ordinary BLAKE3 path spent 5.51 ms reading and hashing cached objects whose current contents the caller had not identified. The addressed path opened the two changed objects and reused the audited evidence for the other 1,024. Cache seeding and ordinary-file edit validation remain separate costs.

## Prepare delta references when a module changes

A full link previously hashed every loadable section of 32 bytes or more for possible future delta frames. On the large BLAKE3 seed that optional index cost 6.69 ms. The linker now records only section ranges for compiler-indexed modules. The driver looks up the edited module by its stable identity and hashes its candidate ranges from the open predecessor file. An unavailable index leaves the literal object stream available. The frame still names the predecessor by digest and the linker checks the reconstructed object's digest. Linked-section reuse has a separate, smaller extents index.

Across 31 interleaved samples against the prior revision, with 15 separate phase samples, the BLAKE3 seed fell from 40.03 to 34.31 ms. The indexed Cranelift seed fell from 10.68 to 9.99 ms and its index phase from 0.50 to 0.02 ms. Clean medians were 17.21 and 5.85 ms against Wild's 30.60 and 6.75 ms. Digest-addressed edits measured 13.43 and 2.74 ms. The native driver integration sent a section delta with actual predecessor references after a body edit and compared the result with a full audited link.

The driver timings now expose `input_preparation_ms` before the linker subprocess. This covers the driver's predecessor read, digest and range-index load. Measuring that field on actual edits will distinguish transport overhead from linker time before changing how the driver hands off its blobs.

On the 96-module source fixture with 16 functions per module, 15 interleaved pairs of two-module edits and no-op builds exercised both driver policies. Before integrating the latest main, the median elapsed time for an edit was 113.72 ms with the opt-in linker and 154.68 ms with the default system link. No-op builds measured 34.83 and 37.11 ms. Every executable returned the expected status. The opt-in linker stage measured 4.22 ms after an edit, including 0.09 ms of input preparation, with zero system-link fallbacks across those 15 edits. These workload timings put clean seeding and large-image publication ahead of changing delta transport for this Cranelift case.

After integrating `06b8361a` from main, the standalone gates still passed. Clean and edited BLAKE3 links took 17.00 and 13.06 ms against Wild's 27.12 ms. Clean and edited Cranelift links took 5.50 and 2.63 ms against Wild's 6.17 ms. The two cache-seeding medians were 33.34 and 9.69 ms.

The source edit harness now selects one of two tests, edits its helper, switches the filter and returns to the first filter. It checks the actual test names and records the driver's link input preparation separately. An audited run passed 69 scenarios with 52 binary and seven test link attempts and no system-link fallbacks. Five paired ordinary runs used `cargo xtask bench --edits --modules 16 --functions 16 --random-edits 0` with the two driver policies and seeds 41–45. Medians in milliseconds follow.

| Scenario | Opt-in linker | System default |
|---|---:|---:|
| No-op build | 11.90 | 13.38 |
| One body edited | 31.35 | 51.99 |
| Simulated branch switch | 45.37 | 72.73 |
| Proof-only edit | 29.84 | 29.67 |
| Filtered test after a helper edit | 35.93 | 49.02 |
| Return to an earlier filter | 13.34 | 14.99 |

All 140 native link attempts in those ordinary runs used the standalone linker. The fixture covers supported source and test runners. It leaves the fallback rates of packages with broader native dependencies and the publication cost on a cloning filesystem open.

## Seed placement once and bound large-image digest work

The cache-free and clean-seeded ELF paths now use the same first-fit allocation. Seeding builds the saved placement map in bulk from the resulting offsets. It used to walk the retained-layout path with an empty plan, then look up every offset it had just saved. On the 1,026-object BLAKE3 fixture, 31 interleaved samples showed 31.40 → 30.12 ms for seeding. In 15 separate phase runs the allocation median fell from 1.25 to 0.54 ms. Existing binary comparisons cover cache-free, seeded and independently audited outputs. Retained placements still go through the normal validation, fit and fragmentation checks.

Images of at least 1 MiB can use a shared BLAKE3 worker pool capped at four threads. The same content digest still identifies the predecessor and the final generation. In a paired BLAKE3 run, predecessor digest time fell from 1.83 to 1.01 ms and the edit from 12.85 to 11.19 ms. Fusing reads and hashing moved the combined predecessor median from 5.53 to 5.39 ms. The linker kept the existing read followed by a digest.

The benchmark filesystem rejected `FICLONE`. Copying the 8.9 MB private image via `copy_file_range` was faster in isolation than a write from memory, at 1.46 vs 2.28 ms across 31 pairs. In the actual linker the history-write phase was 1.57 vs 1.44 ms for edited links, and total edit medians were 10.66 vs 10.76 ms. Retaining the single write from memory keeps the filesystem fallback simple. The public and private images still use separate inodes.

The final runs used 31 interleaved samples, 15 separate phase samples, and Wild 0.11.0 from identical retained objects. Times are medians in milliseconds. The paired reference is the linker before the digest and placement changes.

| Fixture | Wild clean | Proverb clean | Previous seed | Proverb seed | Two-object edit | Edit speedup vs Wild |
|---|---:|---:|---:|---:|---:|---:|
| Cranelift, 98 objects | 6.66 | 5.75 | 9.62 | 9.57 | 2.50 | 2.66× |
| BLAKE3, 1,026 objects | 28.32 | 17.01 | 32.60 | 31.43 | 11.73 | 2.41× |

Both addressed edits patched two objects and matched a full audit from the same predecessor. Exact link requests measured 1.61 ms and 8.19 ms respectively. The benchmarks also ran each output. The edited executables took 0.23 ms and 0.33 ms from exec to exit, including process startup. The larger case still reads, authenticates and publishes a private 8.9 MB snapshot on every changed generation.

Nine interleaved pairs on each repository package, using `python3 linker/tests/profile_tests.py "$PROVERB" --compare-system`, measured the public CLI through test completion. Each cell is the opt-in median followed by the default system median in milliseconds.

| Package | Cold | No-op | One test edited | Filtered |
|---|---:|---:|---:|---:|
| `linker` | 81.65 / 102.54 | 23.18 / 25.02 | 48.70 / 69.69 | 16.81 / 18.82 |
| `examples/code-organization` | 60.78 / 75.40 | 13.97 / 15.05 | 33.27 / 47.40 | 13.41 / 14.83 |

All 36 opt-in link attempts in these runs succeeded on the native path. Another 36 invocations reused a cached runner. The Linux rollout policy stays opt-in through `--dev-linker auto` for eligible Cranelift development builds. The fast path covers the measured edits, with independent audit on a full rebuild and system fallback for unsupported inputs. Clean seeding still costs more than Wild clean in both standalone fixtures. Broader native dependency coverage and Linux clone-filesystem measurements are needed before promoting a default or introducing a cost-based selector.

## Bootstrap the host on Apple Silicon

The earlier macOS execution tests ran images linked on Linux. The Apple Silicon host builds the same scalar Proverb verification library through the existing C backend, since the native compiler still gates Cranelift to Linux x86-64. The host defaults to the ARM64 Mach-O writer. It uses the fresh-file copy path for publication and exact generation restores. Adding APFS cloning needs a private, nonexistent destination name, whereas the Linux clone call takes the descriptor of an already-created temporary file.

The native CI test builds the host, links the ordinary two-object fixture, verifies the signature with `codesign` and runs it. It also checks that an exact restore publishes a fresh inode, a damaged private generation is rebuilt, and an unsupported object leaves the public output intact. The driver and its current hosted C path remain available while we qualify the Cranelift port and incremental support.

The compiler's native ABI has separate internal calls and C adapters. Hosted Cranelift now uses the Apple AArch64 convention at scalar C boundaries and names Darwin's `__stderrp` for abort diagnostics. The Apple Silicon job passed a hosted executable, an assertion abort, and calls from Clang with mixed `u32` and `bool` arguments that spill to the stack. Foreign aggregates remain on the C backend until their Darwin ABI is implemented. The existing Mach-O writer loads libSystem but has no general dynamic binding path. Compiler-generated libc calls therefore need a supported runtime strategy or system-linker fallback.

The Mach-O target can reconstruct content-addressed objects from the same object and section delta frames as ELF. A standalone test links with the edited object absent, verifies equality with a full link from objects, and checks rejection or file fallback for a stale predecessor. Removing the predecessor digest check caused the stale-frame test to fail. This only replaces object transport. A changed input still goes through full Mach-O placement and signing.

### APFS generation publication

An exact generation restore can clone the private cached inode into a protected directory with `fclonefileat`. The linker verifies the new inode's digest before publishing it. Cached candidates can use the same clone path. Changed links still write a new executable directly. This avoids inheriting extended attributes from an existing public output, since APFS cloning copies metadata along with bytes. Filesystems that reject cloning take the streaming copy path. The native [Apple Silicon run](https://github.com/nikhilgarg28/proverb/actions/runs/47634530674/job/146034473109) demonstrated a cache hit with zero executable bytes written and simultaneous audited builds replacing an executable. The old process resumed and read its old data after the replacements while the new image passed signing verification and returned the edited value. The same run built and edited a Cranelift package using the Mach-O linker and exercised the system fallback on an assertion that calls `_abort`. The subsequent hosted test command hit the test CLI's backend option restriction. The follow-up exposes an explicit backend selection so the hosted Cranelift test ABI can be checked on the runner.

### Same-size Mach-O text edits

A full link can record the placement of relocation-free `__text` sections whose file ranges are disjoint from load commands, symbol and string tables, other sections and relocation records. A replay checks the previous executable and recipe against the audited request receipt, checks each edited object's digest and fixed bytes, and patches the recorded text ranges. A changed layout or invalid state takes the full link path. The integration test edits one Mach-O object with the unchanged object offline, then compares every byte against `--audit`. It checks that removing the entry symbol is rejected and a damaged recipe is rebuilt. Removing the fixed-byte check caused the linker to incorrectly replay the edit that removed the entry symbol, so the regression test failed.

The first byte comparison found that Mach-O's load-command UUID changes when executable content changes. Both paths now derive the UUID from the signed body with that field zeroed. They compute SHA-256 code slots after updating the UUID. This keeps debugger identity consistent and reproduces full-link bytes. The current path still hashes and signs the complete image and writes changed generations to fresh files. Measure those costs separately before switching to page-local writes or signatures.

### Runtime symbol binding

Cranelift emits GOT references for calls such as `_abort` and for Darwin's `___stderrp` global. The Mach-O writer now reserves aligned GOT slots and emits eager bind records for a bounded set of ordinary, non-weak libSystem symbols. It uses the existing rebase path when the GOT refers to a definition in the executable. The audit decodes the loader's bind program, verifies libSystem's ordinal and the reserved pointer slots, and decodes the patched instructions to confirm their page addresses. A portable test corrupts a GOT instruction and checks the audit fails. A native fixture calls `_strlen` through a GOT slot. Direct branches into libSystem and standalone test-launcher integration remain follow-up work.

Direct branches to libSystem functions now share that GOT. The linker reserves an ARM64 stub per imported function, resolves its GOT instructions, and checks the stub's tail branch independently. An import of a libSystem data symbol cannot become a branch target. The same platform launcher source used by hosted tests is compiled for the opt-in Mach-O test runner. Its read/write calls are ordinary libSystem imports and the test function table carries pointer rebases. A local cross-target Clang build of the launcher linked through `proverb-link` and passed the code-page verifier. Runtime and runner-cache checks are in Apple Silicon CI.

The first hosted Cranelift test on Apple Silicon printed `test example ... ok`. The check had assumed a module prefix and was corrected. The first native link benchmark captured the same compiler object lists but invoked the standalone linker without the Mach-O entry symbol. The benchmark now supplies `_main` explicitly and the native job records both standalone link and edit-to-test measurements.

Apple Silicon development partitions now keep private function names keyed to the resolved item name. This gives LLDB a stable breakpoint name across edits that renumber declarations. The native debugger fixture starts a real Cranelift-built program by a named leaf breakpoint and checks the frames for the Proverb caller and C entry. The separate assembler fixture continues to check compact-unwind records.

The full Mach-O link also decodes its finished loader and section tables. It checks the entry address, segment order, file and memory ranges, permissions and each copied section against the link layout. A regression test mutates the entry or executable segment permissions and generates a new valid signature. The independent layout check rejects both mutations, even though all signed-page hashes verify.

The Mach-O launcher keeps the platform compiler's stack-protector policy. The linker can bind the libSystem canary and failure routine. A cross-target launcher compiled with `-fstack-protector-strong` passed linking and the signed-page audit.

The driver builds that launcher once at compiler build time. Both Apple Silicon Cranelift development policies use the same bytes. Native runner receipts bind the embedded launcher digest. The standalone path no longer eagerly runs `xcrun --find` and hashes the platform compiler, assembler and linker to look up a runner. The driver still computes that context when it needs the system build or its cache.

### Local symbols and the first native timings

Mach-O relocations with the external bit set use symbol-table indices. The referenced symbol can still have file-local scope, as Cranelift uses for assertion strings. Keep these addresses tied to their defining object's contribution. The regression links two objects with the same local symbol spelling and verifies that the two loads reach distinct literals. It also verifies that the image audit catches a corrupted load displacement.

The first two Apple Silicon CI samples used seven interleaved measurements on the same 25 Cranelift objects. The system-link median was 34.75 ms and 33.86 ms. Proverb clean medians were 7.29 ms and 6.66 ms, seeded medians were 8.79 ms and 10.30 ms, exact restore medians were 7.19 ms and 7.65 ms, and two-object edits took 7.25 ms and 9.79 ms. The edited links patched both modules and matched the full audit. The runs used a three-core macOS 15 runner and a 124 kB object set. They establish a baseline for this fixture. The repository test workloads still fell back on a local symbol reference in those runs, so their end-to-end timings describe the system fallback. [First native run](https://github.com/nikhilgarg28/proverb/actions/runs/47636421980/job/146040544024)

The native test path keeps a predecessor for each test selection and stores its launcher and function-address table alongside digest-addressed Cranelift objects. The compiler can pass newly emitted objects to the linker when a test is edited. The predecessor is a hint, and the link recipe validates the current input order and digests. A missing or corrupted hint uses normal linking. The Mach-O recipe now fingerprints the original four bytes at each relocation site and copies only the text between those sites. A test replays a changed function with a retained object offline, compares the image to a full audit and verifies that a changed relocation instruction is rejected without publishing.

### First passing end-to-end Apple Silicon run

The native smoke test passed signed programs, concurrent publication, a portable C ABI caller, and an LLDB breakpoint that recovered the compiler-generated leaf, its caller and the C entry. The standalone benchmark linked the same 25 objects seven times per mode. Medians were 31.11 ms for Apple ld, 5.88 ms for a clean Proverb link, 9.39 ms when seeding a new cache, 5.40 ms on an exact restore, and 7.26 ms for the two-object edit. Replay patched two objects and matched the full audit. The edited image ran in 2.77 ms from exec to exit, and the Apple ld image ran in 2.86 ms. [Apple Silicon job](https://github.com/nikhilgarg28/proverb/actions/runs/47637963317/job/146045436730)

Five interleaved pairs on each repository workload measured the CLI through test completion. The opt-in policy had zero fallbacks in 20 native link attempts and reused a cached runner on 20 more invocations. Each cell is the opt-in median followed by the system median, in seconds.

| Package | Cold | No edit | One test edited | Focused |
|---|---:|---:|---:|---:|
| `linker` | 1.98 / 6.56 | 1.72 / 5.80 | 1.97 / 6.12 | 1.57 / 5.73 |
| `examples/code-organization` | 1.79 / 5.28 | 1.80 / 5.16 | 1.72 / 5.25 | 1.55 / 5.27 |

The opt-in link stage itself took 6–8 ms. The difference in edit-to-test latency includes driver work, such as avoiding system toolchain discovery on the opt-in path. Both cached no-edit runners skipped linking. Treat these hosted-runner numbers as evidence for the two measured workloads. The default remains the system linker while the unsupported-input surface and other Apple Silicon installations gain coverage.

The final native smoke checked an existing signed image against retained objects, observed that the edited test runner sent changed objects against its predecessor, and ran that test through a full audit. The same job measured 27.52 ms for Apple ld, 4.88 ms for a clean Proverb link, 8.44 ms to seed the cache, 5.04 ms for an exact restore, and 7.80 ms for the two-object edit. Cache generation took 1.09 ms and replay plus re-signing took 0.71 ms, the two largest measured phases in the edited path. The edited link was 3.53× faster than Apple ld on the retained objects. The final edit-to-test medians were 1.79 s vs 5.52 s for `linker` and 1.63 s vs 5.11 s for `examples/code-organization`. Neither workload fell back in its ten native link attempts. [Final native verification](https://github.com/nikhilgarg28/proverb/actions/runs/47639486548/job/146050335886)
