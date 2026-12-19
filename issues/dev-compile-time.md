# Development edit-loop compile time

- **Kind:** decision
- **Status:** open
- **Blocks:** the build PRs in RFC 0013's implementation sequence

## Question

Adopt the recommendations in [RFC 0013](../design/rfcs/0013-dev-compile-time.md)?
The owner asked for an RFC covering the compile-time findings from a review of
the repository, including splitting debug information, development verifier
defaults and a test launcher written in Proverb, and later asked to add a
content-addressed build store and identities that survive renames and moves.
None of these changes a
language rule; each changes what the development build and test loop
recompute or run.

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| W1: identities | Cache keys and artifacts name items by stable identity, derived from the path on first sight and shared with RFC 0012's symbols; numeric IDs stay per process | Numeric IDs in keys: adding any item invalidates every artifact that records an ID |
| W2: dependencies | Each item's key covers its text and what its queries consulted, including negative lookups and impl selection; replaces program-wide environment hashes in type checking, the core memo, module objects and the proof cache | Program-wide hashes: sound, but adding a private function or struct costs more than a cold build |
| W3: verification | `--verify-incremental` and random edit-sequence fuzzing in CI, required before any narrowing from W2 ships | Narrowing without them risks accepting stale proofs |
| W4: hit cost | Hits never rebuild an item to compute its key; binary hit-path artifacts read in place from the store; target: a one-body edit within 1.25 times a no-edit build on the scenario package | No target: hits may stay as costly as recomputation |
| W5: fixed costs | Compiler build ID, unchanged-link reuse, one codegen pool across modules, objects linked in place, per-item erasure and preparation | Each costs every build, including builds with no edit |
| W6: verifiers | Cranelift verifier off in development builds; on in compiler tests, `diff-run`, CI, release and under `--verify-codegen`; runtime IR verifier stays on until erasure is per item | Always on: about a quarter of Cranelift codegen time on every edit |
| W7: debug information | Line tables by default and variable locations opt-in; positions stored relative to items; debug information kept outside the executable image | Full information in the image: larger images and relinking cost on every edit |
| W8: test launcher | Stage A now: the compiler emits the launcher, as it emits the test table. Stage B as the goal: the launcher in `std::test` once RFC 0003's entry protocol can pass the selection and a report channel. A per-run nonce in the frame in both | Keep the C launcher: `cc` stays on the test path. Stage A only: reporting stays outside the language |
| W9: waits and host keys | Blocking waits with a timer instead of 5 ms polling; until W8 and RFC 0012 land, key C artifacts by dependency file and a fixed list of environment variables, and cache them on macOS too | Whole-environment keys miss on unrelated variables; no caching off Linux |
| W10: measurement | Add the edit scenarios, reverts, renames, moves, recomputed counts, hit time and store size to `cargo xtask bench` | Spike scripts only; regressions in reuse go unnoticed |
| W11: build store | One content-addressed store for every stage and RFC 0012's generations: immutable blobs, an index keeping every input state, manifests as roots. Large blobs as files, small entries in an embedded key-value store chosen by a backend benchmark. Keep the last K manifests per output plus pinned generations; trim by size budget off the critical path; drop a compiler's namespace as a unit. Check receipts are read only from the local store | One version per item: undo and branch switches cost a rebuild, and the cache grows without bound |
| W11a: stage versions | Key each stage's outputs by the version of the crates implementing it instead of the whole compiler | Whole-compiler keys: every compiler rebuild invalidates every artifact |
| W12: persistent identities | Content keys over the resolved, name-free form; a declaration whose content key reappears under another name or path inherits its persistent identity; callers reference a hidden identity symbol; names that carry meaning stay in keys | Path identities only: a rename or move recompiles and relinks its referencers. A content hash as the symbol: body edits spread up the call graph |
| W13: dependency signatures | Each dependency, `std` included, checked once into a crate signature artifact in the store; importers read signatures, not source | Every compile resolves and type-checks `std` and each dependency from source |
| W14: reachable code generation | Development builds lower and generate a dependency's functions only when reachable from the package's entry points, tests or exports; the package's own items are all checked | Every function of every dependency is lowered and generated |
| W15: per-file front end | Parsing, configuration selection and file-local lowering cached per file, in parallel, before resolution | Whole-package front end on every change |
| W16: test results | Reuse a test's previous result when its code, what it reaches, its declared inputs and configuration are unchanged; `--rerun` overrides; revises `test.cache` | Every test runs on every invocation |

W8's stage B also needs a choice of how the launcher writes its frame:
through `std` I/O, or through trusted C imports. Trusted imports need a C
compiler under `trust.import.check` unless `std`'s import blocks are checked
when the toolchain is built, and they need an accepted trust record.

## Log

### 2026-12-05, RFC 0013

Raised with RFC 0013 after measuring edit scenarios at `1bbdbd7`. The spike
is `spikes/edit-scenarios/`.

### 2026-12-05, owner request

The owner asked for the content-addressed build store and persistent
identities to be added. Added W11, W11a and W12, revised W1, W4 and W10, and
remeasured with rename, module-rename and revert scenarios.

### 2026-12-06, owner request

After comparing with Go and Zig, the owner asked for their toolchain ideas
to be added: W13 to W16. The language ideas from the same comparison are in
RFC 0014.
