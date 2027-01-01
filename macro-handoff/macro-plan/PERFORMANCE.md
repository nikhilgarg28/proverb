# Clean builds and single-edit builds

[Delivery plan](README.md) · [Historical sources](PORT.md) · [Restart control on main](PROBE.md) · [Paired results](edits.txt)

## Separate the model from the comparison

The [comparison step experiment](../macro-port/proof-fold/README.md) found high client elaboration costs already in the existing eight-field PartialEquiv derive without any runtime equality method. Track Model alone, Model with the existing relation, and Model with explicitly composed relation laws. For each suitable model compare written and generated equality with identical short-circuiting proof calls. Include the existing native derive as a separate reference. Report logical declaration elaboration separately from Core hole solving. The debug timer is only a diagnostic. The clean, JIT and restart gates below still require matched release controls.

## Computed methods and live publication

The [matched experiment](../macro-port/published-members/README.md#cpu-costs) at `2188b3843` compares selecting field `x` in an ordinary helper with writing the resulting accessor by hand. Eight and 64 subjects each require three private checks and one evaluation in the clean macro arm. Placement still occurs for each subject. Median paired clean process CPU grew by 42.7% and 22.8% respectively. The live caller comparison ranged from −26.0% to +40.2%. The restarted caller comparison ranged from +20.3% to +76.4% and every pair repeated private preparation. The sample uses an unoptimized compiler, concurrent test load, prebuilt std, three pairs and pinned single-worker dev builds. These observations inform the next experiment. They are insufficient for accepting the release goal.

For the next cache experiment, distinguish the cost of checking the declaring closure, preparing the guest, evaluating distinct observed inputs, validating the final list and checking the placed bodies. Include work during cache validation. Drive the same selector through one public macro and a private helper. Hold method name and result type fixed while changing field identity. In separate edits, permute by name, permute by position, remove a selected field, duplicate a member and repair it. Compare fresh and retained lookup, diagnostics, typed output and runtime reports. Include a package consumer and the zero-macro control.

A persisted result needs the defining closure, compiler and library identity, subject observations and stable quote sites. Rebind every handle in the current subject and recheck placement constraints before reuse. A hit on a macro's public signature alone is unsafe. Never persist a guest pointer or an ordinal without validating its binding. Preserve the regular path for packages that have no computed outputs.

## Arithmetic inside a declaration producer

At `0d2b209d7` the [clean control](../macro-port/integer-methods/clean-summary.csv) writes exactly the numeric result delivered by the macro. Three single-worker pairs per scale give a median 37.3% CPU increase at eight declarations and 33.5% at 64. These are small programs built with an unoptimized compiler and a prebuilt standard image. Both scales have one evaluation. The [edit experiment](../macro-port/integer-methods/edits-summary.csv) has two pairs per condition. A warm live caller edit skips evaluation. A restart reruns both phases with the same inputs. [Private helper edits](../macro-port/integer-methods/sessions.csv) produce correct answers, including across packages. An unrelated addition in the same provider also repeats evaluation. Keep both invalidation tests when introducing reuse.

Isolate private program preparation, checked contract construction and proof search before changing the cache. Preserve the exact [import sets](../macro-port/integer-methods/trials/imports.log) and the negative overflow control. A reuse key needs the resolved contract dependency closure including implicit conversions, the target and the checked prelude. Keep output placement dependent on the concrete declaration.

## Sharing evaluated initializer lists

[Paired experiment](../macro-port/reused-fields/README.md) at `67b11941c`. Sharing reduces evaluations for 64 identical-width records from 64 to one. It preserves 64 placements, all per-type checks, executable results and all 535 suite outcomes and diagnostic sets. Alternating binary order over four pairs for each of three forms did not show a convincing CPU benefit. The debug compiler and shared machine limit interpretation. Repeated placement, preparation and backend costs remain. Preserve the [unrelated edit](../macro-port/reused-fields/equivalent.csv) and [mixed arity](../macro-port/reused-fields/subjects.csv) series as two separate regressions. A live warm request performs no macro work. A restart reevaluates each distinct width once per test pass.

## December 29 observation

The [matched session runs](../macro-port/field-views/matched.csv) isolate a literal report, the same report through a computed identity macro, and that macro plus an unused field helper. Each program rebuilt zero JIT objects on a warm restart and one after the client edit. Across both targets a warm restart exported 2, 4 and 6 typed bodies respectively. Both macro cases repeated one evaluation and one placement with zero private body checks. A live warm run did none of that work. A live client edit required one placement and no evaluation. See the [limits and test setup](../macro-port/field-views/README.md).

Track checking, private program construction, evaluation, placement and export independently. Before optimizing, establish which private helpers are reachable and which checked inputs each result reads. Keep definition checking for unused helpers. Compare changes against this control and a generated declaration once the ordinary execution path reaches placement. These measurements do not cover clean CPU or actual derive overhead.

## Architecture

### Keep the zero-macro path small

* Piggyback on existing parse and configuration selection. Emit per-declaration flags and a sparse list of macro definitions, potential non-built-in uses, relevant attributes and import/export entries. A live edit updates the changed declaration and affected lookup buckets. Never rediscover users by walking all files. Respect the existing 128-declaration selection pages in [selection.rs](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/pipeline/selection.rs#L1-L19).
* For an ordinary package without selected macro work, retain today's path. No evaluator creation, macro cache requests, expanding the sysroot into local trees, or second resolution/type pass. Deliver `std::macros` as checked, demand-loaded metadata. Use side tables instead of growing common syntax and typed nodes for every program. Distinguish definition-only packages, unused imported macros and clients with uses. Check unused definitions as required, without running them just to populate a cache.
* A one-template body with only parameter splices and no filler goes straight to typed placement. Preserve the owner's check of all reachable macro code. A speculative path skipping declaration validation for simple derives would change this guarantee. Keep ordinary functions usable both at compile time and runtime. Share their validated bodies where context matches, even if erasure must specialize them differently.
* Put macro state beside [`FrontendSession`](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/pipeline.rs#L835-L860). Back it with immutable pages, interned indices and sparse reverse dependencies. [Callback expansion](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/pipeline/expansion.rs#L1-L58) is a useful origin and edit reference. It can infer signatures with whole-target resolution and rewrites, which would be expensive to duplicate. Resolve callback literals the template already contains once where possible. Test template-supplied closures and callbacks that depend on generated names so neither path observes stale signatures.

### Schedule the two tiers

1. Select source and configuration. Register written declarations, stable item identities and macro bindings. Record ambiguous or pending lookups by scope and name. Index all uses, including signatures. Use the dependency recorder for presence **and absence** of names, overloads and implementation candidates.
2. Check the **declaring closure** once. This is the set of functions, helpers, templates and constants needed to compute declarations and signature types. No dependency on same-package generated names, implementations or signatures referring to them. Distinguish a runtime call that reads a signature from a compile-time call that executes a body. Check restrictions on potential callees even for untaken branches. Reuse current checked std, shared proof state and interned definitions. Keep path discovery proportional to reached items through a worklist.
   For a positional `Fn` input read the resolved identity and permitted header data. Track the signature and contract used in forwarding. Keep the runtime callee body out of the generator key and declaring closure. Preserve ordinary dependencies for downstream execution and inlining.
3. Prepare each distinct executable closure once as checked, exact-type erased code. Interpret it deterministically with explicit target semantics and budgets. Run independent declaring uses on the existing bounded pool. Share concurrent requests for the same valid run. Isolate worker state. Accumulate generated headers, origins, requirements and delayed bodies privately. Evaluate nested derives within the originating use. Never iterate the whole package to a fixed point.
4. Merge headers deterministically by source provenance. Compare generated and written names and implementation heads. Resolve only pending or changed lookups, validate coherence, associated items, visibility and requirements over the **whole proposed header set**. Two mutually satisfied trait requirements may succeed even though a cycle in the evaluation dependency graph must fail. Keep tentative results private or revision-scoped until validation succeeds. Roll back invalid uses, their nested results and dependent tentative results. A failed revision must never publish a success receipt or run the previous executable.
5. Make signatures available as soon as declaration checks permit. On the critical path measure the delay to dependent packages separately from worker CPU. Later, finish checking other macro code and place expressions and patterns in the affected declarations. Produce the same ordinary typed representation consumed by today's elaborator. Keep the checked definition template immutable. Freshen locals, hidden types and control targets per occurrence. Evaluate ordinary arguments only in their placed positions. A shared template cannot turn two evaluations of a caller expression into one.
6. Verify each assembled declaration under its actual environment. Include ownership, calls, permissions, postconditions, proof terms, trust, target and ABI checks. Enforce the RFC's generated-proof policy separately from the normal search policy of an argument-dependent expression. Pass ordinary checked deltas to erasure, AOT and Jitter. Keep macro evaluation out of runtime JIT workers.

### What to cache

Use distinct identities for where a result belongs, a revision of what it depends on, and the digest of its output. Recomputing an input does not require invalidating every downstream consumer if the observed output stayed equal. All persistent entries must validate the compiler/schema version, relevant configuration and target facts, package identities and checked dependencies. Share across configurations only with validated equivalence.

| Result | Recorded inputs | What is reusable |
|---|---|---|
| Definition | Defining package and item, written signature/body, grammar and code type identities, definition-site name/trait lookups including misses, contracts, evidence and proof reads | Resolved, typed template with holes and symbolic locals, checked helper and lemma references, permission/effect validation, allowed operations, origin map |
| Executable closure | Entry, reachable executable bodies and constants, their checked dependencies, target and evaluator policy | Linked read-only evaluator program and supplied operation table. Build once per compatible closure. Keep deep transitive dependencies on shared graph nodes instead of copying the list at each use |
| Evaluation | Closure revision, canonical typed constants/options, arity and positional roles, ordered observable declaration metadata, data attributes and chosen derives, and precise source reads | Immutable instructions to construct or place code, generated headers and symbolic obligations. Zero runs for fixed templates. Never store a concrete caller variable or evidence from the first use in a shared result |
| Placement and requirements | Use identity, run output, actual typed arguments and expected type, subject/field/variant identities and types, generic substitution, hygiene, witnesses, impl lookup buckets, surrounding control flow and contracts | Per-item typed output, requirement outcomes and current origins. Use exact member or field reads when possible. A hit on evaluation never bypasses a changed placement or proof obligation |
| Public surface | Generated signatures, visibility, trait headers and associated values, layout, model/reduction facts and re-exports | Ordinary declaration revisions. Keep an independent fingerprint for exported macro implementations and private compile-time dependencies. An ordinary consumer tracks only the facts it uses |
| Checked and native artifacts | Ordinary typed code and actual proof dependencies, erased instances, target, ABI/layout, backend flags, imports and data relocations | Existing elaboration, Core, erasure, object and linked-unit caches. A source-origin change or proof-only change with identical erased output should not force native work |

**Source text is the key exception to semantic hashing.** [The prototype](https://github.com/nikhilgarg28/proverb/blob/49e373121f2e33064af9b8302b80a4d8b38abcb1/compiler/crates/elab/src/from_source.rs#L754-L788) shares an expression result by path and constants. [The proposed example](https://github.com/nikhilgarg28/proverb/blob/b574b497931780c343f7345f14dfb5bc84256772/litmus-packages/macros/source-compared.accept.json) can produce different code for `check!(true)` and `check!(x)`. Start with a conservative transitive “may read source” flag. When set, include exact argument bytes between the first and last token, with interior whitespace and comments. An observed-read optimization must first validate the inputs that select what was read. Store local ranges and render diagnostics against the current snapshot in either case. This is a design conflict, not a demonstrated miscompile of the implemented subset.

**Opaque types are safe to omit from the run key only if the result is symbolic.** A change from `u32` to `u64` may reuse the macro's decisions when types are opaque. Rebind type slots, rerun actual bound resolution, recheck placements and propagate any changed signatures, layouts or proof evidence. Rehydrate `Some` with fresh call-local identities even on a hit. If the result embeds resolved types or witnesses, key it more conservatively until it is parametric.

**Stable identity.** Extend [RFC 0056 identities](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/types/src/identity.rs#L1-L16) with the containing item, stable invocation path and macro identity, nested expansion path, output role/member head and stable repetition origin. Resolve tied siblings with a local ordinal. Invalidate ambiguous groups instead of aliasing them. Do not key siblings by absolute byte offset, sequential worker ID, entire file digest or global output index. Keep separate revisions for the generated header, body, diagnostic origin and reduction/proof inputs.

### Make live and restarted builds agree

* Extend [`record.rs`](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/types/src/record.rs#L1-L16), `keys.rs`, `live.rs`, `replay.rs` and `replay_page.rs` with narrow keys. A `Whole` dependency is conservative and must be counted. Guard against untracked queries when execution crosses ordinary helper bodies, private imports, symbolic field values or rejected candidate lookups. A helper body edit with an unchanged signature can change generated code.
* Keep a reverse map from each read to consumers. Dirtiness flows first to the run or placement that observed it. Diff output per generated item, including disappearance, and stop at equal output. Track diagnostic maps separately. A body edit can change a generated header, while a macro definition edit can leave all client code identical.
* Integrate live revisions with [`testing_session.rs`](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/testing_session.rs#L214-L304), `pipeline/sources.rs` and `pipeline/selection.rs`. Retain deltas and old immutable pages where safe. Keep production and test contexts distinct. Share verified pages only where selected inputs match. Repeated edits must not accumulate one retained graph or origin map per revision.
* For a new process, update [`restart.rs`](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/restart.rs#L12-L41), `restart/archive.rs`, `pipeline.rs` and `cache.rs` together. Today the checked-component shortcut can decline an entire library on a bang expression, derive arguments or non-test attributes. Do not simply delete the filter. Store a versioned summary of active generated names, macro/use ownership, roots, helper dependencies, origins and impl lookups so a disconnected body can stay omitted. Restore the reachable component and validate any missing or changed lookup buckets. Fall back for unverifiable inputs and count why. No broad fallback on the supported leaf-edit fixture at release.
* For local disk, Gravel and any enabled alternatives, publish immutable verified records under new versions, with atomic root receipts. Validate references before instantiation. Missing, corrupt, stale or wrong-target entries must recompile safely. Preserve assumption provenance under [`trust.assume.local`](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/spec/11-trust-and-c.md#L17-L40). Never reuse a check for a different enclosing authority.
* Preserve [Jitter's lazy launch boundary](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/jit.rs#L1-L35). Key native work by ordinary verified units, including changed constants, referenced data, specialization and layout. Account separately for planned, compiled, relinked and inherited units, including newly reachable callees. An unchanged caller may need rebinding without recompilation. Never time a fallback to AOT as a JIT success.
* [#625](https://github.com/nikhilgarg28/proverb/pull/625) is an open daemon integration. Keep the service-independent cache owned by the same frontend sessions and verify a merge rehearsal against the current daemon head. Cover check → build → test → run, edit during background preparation, stale work cancellation and switching configuration. Measure save-to-result including watcher work as well as command-to-result with the watcher off and on. At the reviewed [daemon head](https://github.com/nikhilgarg28/proverb/blob/a01935aa41d5bcdda23e85cf2b0ce1cdecc1113e/compiler/crates/driver/src/session.rs#L1-L15), preserve state across commands in the workspace session. Extend [its test-additions check](https://github.com/nikhilgarg28/proverb/blob/a01935aa41d5bcdda23e85cf2b0ce1cdecc1113e/compiler/crates/driver/src/pipeline/additions.rs#L1-L35) to account for test-only generated names, selected implementations, helpers and negative lookups. A test-only impl that can satisfy a production macro requirement invalidates the sharing assumption. The same [restart exclusion](https://github.com/nikhilgarg28/proverb/blob/a01935aa41d5bcdda23e85cf2b0ce1cdecc1113e/compiler/crates/driver/src/restart.rs#L12-L41) is present there. Until merged, use current `test --session` for primary gates.

## Measurement contract

**Separate the costs that a single µs/LOC number hides.** Always compare release-built drivers with their own matching checked library, same options, same worker count, matched target and CPU set, same fixture and balanced alternating order. Record machine, commit, cache mode and whether a request was already prepared. The performance comparison includes the entire compiler, unlike the earlier Serde generator study.

| Comparison | Fixture and procedure | Acceptance objective |
|---|---|---|
| No new user macros | Base vs candidate on clean std + foundation, LevelDB ×1 and ×60, a tiny program and existing built-ins. Empty client cache, checked std for clients, std built independently from source. Separately import a package containing unused macros | Zero evaluator runs, zero macro-specific persisted fetches and zero macro-wide scans for a macro-free client. Budget increases caused by actually checking std's new implementation separately |
| Definition cost | Unused local definition, imported artifact, first fixed call and first computed call. Compare a checked template once, repeated uses and many distinct closures | One check per changed definition and compatible environment. Zero interpreter calls on fixed uses. Target single-digit ms incremental setup for a small computed closure on a release driver with admitted std, matching the historical objective. Report first-call cost separately |
| Marginal clean cost | Templates versus equivalent expanded code and well-factored ordinary Proverb. Reproduce 10k functions with 50k and 90k calls. Change constants independently of use count. Try 1, 8 and 32 fields/variants, 1 to 1,000 independent types, repeated and unique shapes, multiple packages, large proof payloads | One run per unique valid evaluation input. No template reparse or retyping at a use. Explain per-use placement, checking and codegen costs. No superlinear work from repeated append or rescanning the package. Compare output size, runtime, proof terms and peak RSS |
| Real feature cost | Side-by-side std derive, handwritten and macro versions of comparison, clone, Serde/protobuf, builders and CLI cases. Include repeated vs varied layouts, omitted-field types without serialization evidence, and custom nested codecs | Same behavior, layout, wire output, model laws and obligations. Assert zero search on declaring uses. Test 32-variant cases for pairwise arm or proof growth. Keep direct calls and shared lemmas as controls |
| Scaling | Pin 1, 2 and 4 physical CPUs where available. Also hold one CPU fixed while varying workers as a scheduling control. Change use count at constant unique input count and then vary unique inputs | Record CPU, elapsed time, speedup, efficiency, max simultaneous runs, dependency wait and time to publish signatures. Flag serialization of independent uses or a global lock in the placement path |
| Edit loop | For each accepted workload run live AOT, live Jitter, process restart with retained cache and clean verification. Compare pinned and file-backed edits. Include cold launch, unchanged repeat, single edit, rejection and recovery | Keep deterministic work gates. Measure median and p95 time to the correct guest result, CPU, first-use native misses, cache bytes read/written, and growth across 100, 1,024 and 10,000 unrelated functions |

**Normalize clean cost twice.** Report CPU per nonempty source line actually authored and per nonempty line in a fixed equivalent expanded fixture. A shorter source file can raise the first metric even at identical total CPU. For adoption also report total CPU, first-use latency, and CPU per additional equivalent declaration. Keep generated definitions and macro library cost visible. The whole-project goal is 100 µs/LOC on one core. It cannot serve as an isolated feature regression threshold on a baseline that already exceeds it.

The prior [single-core CPU study](controls/scaling.csv) at this same main revision measured 129.1 µs/LOC for one checked std image, 372.0 for a 758-line LevelDB port, and 109.9 for the 60-copy control. Those are historical measurements. Rerun them in the same environment as the candidate. Use the [pinned table-block port](https://github.com/nikhilgarg28/proverb/tree/194a00e22ac79c5fb4e87964b806d48025718ac2/spikes/leveldb-migration/leveldb) from the #527 lineage, with its extern boundaries made ordinary for object compilation as in the [reproduction script](controls/clean.py). Keep [#805](https://github.com/nikhilgarg28/proverb/pull/805) with C interop a distinct optional workload. The smaller port is not a complete database.

**Proposed feature budgets.** These are engineering targets to calibrate at milestone 02. The [existing instructions gate](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/AGENTS.md#L175-L203) and [incremental suite](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/perf/README.md#L998-L1055) continue to run unchanged.

* Aim for ≤1% aggregate clean CPU regression on unchanged large clients, and ≤5% on mature steady-state macro-heavy clean builds versus identical well-factored expanded programs, reporting the fixed setup cost separately. The repo's existing 5% per-stage instruction and average std-line gate remains distinct. Recheck the **whole stack** against the pre-feature baseline to prevent incremental drift.
* For an unchanged or unrelated live edit target zero macro-specific computation and no extra body jobs. Investigate a paired median latency increase above 0.5 ms or p95 increase above 1 ms at any tested size. For a local macro edit compare against the same effective manual edit, report the macro delta and require work bounded by actual affected outputs. A widely shared helper may legitimately have a large fan-out.
* Start with 10 interleaved paired clean builds and at least 30 warm requests per mode for candidate decisions. Repeat on a quiet machine when the interval spans a budget. Use timing thresholds as investigation triggers. Gate deterministic work in CI. Record a paired interval, worker count, per-stage instruction counts, worst observed fallback and all samples. A small noisy improvement is insufficient evidence of a speedup.

### Counters to add

Report per target and phase in timing JSON. Give counts even when there are zero misses. Put detailed per-ID traces behind a diagnostic flag and measure with tracing off.

* New — definitions checked/reused, templates parsed/resolved/typed, closure bodies visited/checked, closures linked/restored, evaluator starts, distinct run keys, run hits, waits on in-flight results, steps, bytes, max depth, source bytes observed and limit failures.
* New — placements by kind, generated nodes and bytes, fragment copies, identities added/retired, touched name and impl buckets, dirty uses visited, unchanged output digests, actual field/trait queries, proof searches and exact-fact hits by obligation kind. Count full-table reads, fallback reasons, pages copied and regenerated origin rows.
* Existing — `selected-source-groups`, `checked-components`, `resident-bodies`, `typed-export`, `elaborated-decl`, `admission-work`, `checked-body`, `erased-instance`, `native-functions` where available, `jitter-unit`, store reads and writes. Report visited and copied work alongside hit counts. Separate worker CPU from overlapping wall-clock intervals.

## Single-edit acceptance matrix

For every row compare a warm result with the same source in an independent fresh compilation, including source locations, failure classifications, public interface, trust report, observed behavior and selected roots. Alternate A → B → A and rejection → repair. Include an in-memory range that shifts every following byte. Keep the correctness pass separate from timed gates since `--verify-incremental` intentionally bypasses some reuse.

| Edit or negative control | Expected invalidation | Must stay reusable |
|---|---|---|
| Repeated unchanged request, unrelated function or shifted prefix | No macro run or placement. For the leaf workload one ordinary typed, elaborated, checked and erased body per affected target on an edit. Rebase diagnostics lazily | All macro artifacts and generated bodies. No scan of uses proportional to file or package size |
| Change a typed expression argument, including an unused argument | Recheck actual argument and containing item. Wrong type or invalid capture must fail. Fixed form runs zero times | Definition and all other callers. Run results insensitive to argument code |
| Change interior spelling of a source-observed argument, outer whitespace, variadic length or an option | Re-evaluate the changed observable key on a miss. Outer trivia alone leaves a token-bounded source slice equal. Validate a same-length spelling change | Other keys and clients. No stale success for `check!(true)` → `check!(x)` |
| Change field type only, then rename, reorder or annotate one field | Revalidate concrete evidence and affected placements. Structural changes invalidate users observing those inputs. Tombstone removed names, update dependent layout and signature facts | Unobserved runs when proven independent. Unrelated subjects. Siblings whose IDs and outputs remain equal |
| Change only a runtime method called by generated code, then a helper executed **by** the macro | The first follows ordinary body edges. The second invalidates the relevant compile-time closure and affected run keys even if the helper signature stayed equal | Unchanged run outputs stop propagation. No native unit work due solely to new macro implementation bytes |
| Add or remove a trait implementation, change bounds, an associated type or hidden witness | Invalidate the relevant positive and negative lookup buckets, including prior misses and ambiguity. Check actual generic substitutions and failed requirements | Evaluation independent of trait selection. Unrelated trait buckets |
| Change one proof lemma, private upstream template or public generated header | Track authorized proof-body reads separately from opaque theorem signatures. Recheck the macro's importers for a changed exported macro. Propagate a public header through actual signature readers | Unrelated runtime clients and unchanged erased output. A proof edit cannot turn an invalid proof into an accepted cached result |
| Edit the original runtime body under a generated forwarder | Verify the changed body and observe the new answer through both names. Require zero extra generator evaluations or placements in live and restarted builds | Keep the generated header, proof and body reusable wherever the handwritten forwarder is reusable |
| Edit the observed signature, contract, modes, attributes, target alias or helper | Invalidate exactly the corresponding declaration readers. Rebind the forwarded call, check affected obligations and compare to fresh output | Unaffected generators and signatures |
| Rename a generated output, create a collision and repair it | Remove stale names, reject the entire conflicting batch and replace it atomically on repair | Original function, unrelated names and independent outputs |
| Edit a nested derive | Recompute the affected chain and update changed outputs, caller dependencies and source maps | Other methods and unrelated generated siblings |
| Switch features, target, test selection, compiler format or restore a damaged record | Validate selected dependencies. Discard invalid pages and rebuild. Reach a newly selected function, then switch back | No aliasing across targets or authority. No eager native compilation of untaken branches |
| Introduce collision, hidden-type escape, invalid proof, budget exhaustion, stale worker or dependency cycle | Reject the right invocation at the current location. Publish no partial generated declaration, signature or stale executable. Repair must succeed | Last valid pages remain available only under their correct keys. No persistent poisoning or unbounded memory growth |

Each positive reuse assertion needs a mutation that defeats it. Examples include dropping a helper body edge, reusing a stale field witness after a type edit, or touching every use on an unrelated edit. The fresh comparison or work budget must then fail.

## Reproduction and gates

Use a fresh output directory per compiler. Run with Linux x86-64, the repository toolchain, Python 3.10+ and assertions enabled. Use a matching sysroot for each driver. The checked std image is created on first demand. Warm that once before testing a clean client. A full rebuild of std is measured separately.

```bash
# REPO and KIT point at the repository and the unpacked plan.
ulimit -s 262144
export RUST_MIN_STACK=268435456
cd "$REPO"
(cd compiler && cargo build --locked --release -p proverb-driver --features jitter)
DRIVER="${CARGO_TARGET_DIR:-$REPO/compiler/target}/release/proverb"
export PROVERB_SYSROOT="$OUT/sysroot"
mkdir -p "$OUT"
printf 'fn main() -> u32 { 0 }\n' > "$OUT/warm.prvb"
"$DRIVER" check "$OUT/warm.prvb" --threads 2

# Paired control for an existing derive. Create the comparison data outside the kit.
python3 -B "$KIT/edit_probe.py" "$REPO" "$DRIVER" "$PROVERB_SYSROOT" \
    --samples 20 --out "$OUT/edits.csv"
# Historical clean workloads. The pinned port commit must exist locally.
python3 "$KIT/controls/clean.py" "$REPO" "$DRIVER" "$OUT/clean" --rounds 3

# Expanded programs work today. Use fixed.prvb after 03, computed.prvb after 05.
python3 "$KIT/fixture.py" "$OUT/five" --functions 10000 --uses 5
python3 "$KIT/fixture.py" "$OUT/nine" --functions 10000 --uses 9
PROVERB_CACHE_DIR="$OUT/first" "$DRIVER" build "$OUT/five/expanded-fixed.prvb" \
    --profile dev --backend cranelift --emit obj --threads 1 \
    -o "$OUT/expanded.o" --timings-json "$OUT/expanded.json"
```

The historical clean harness measures publication of the first 64-bit little-endian checked std image and stops before timing the remaining targets. It emits a relocatable object for LevelDB. It does not run or link the port. [Raw historical samples](controls/runs.csv) are included. Rerun with fresh matched outputs for budget decisions.

[fixture.py](fixture.py) creates new stress fixtures inspired by #69 and #174, with equal argument evaluation and shadowing in the handwritten and macro versions. The hand-expanded controls for 10 functions × 5 and × 9 placements built under stock main with all ten symbols exported. The run variants intentionally return the expected integer as process status. For 5 uses the fixed and computed controls returned 167 and 107. For 9 uses they returned 167 and 105. Generated and counted 50,000 and 90,000 uses in both macro forms at 10,000 functions. The 10k-scale builds and proposed macro arms are future port tests. Verify all exported workers on sampled inputs against their paired control before using timings. Check eligibility and pin the compiler CPU as in the clean harness.

**Required repository validation during implementation**

```bash
# From the repo root. Adapt paths if CARGO_TARGET_DIR is overridden.
(cd compiler && cargo test --release --locked -p proverb-driver --features jitter \
    --test build_commands -- chapter13_live_ chapter13_kv_ chapter13_jitter_ \
    warm_source_ --test-threads=2)
python3 perf/incremental.py "$DRIVER"
python3 perf/scale.py "$DRIVER"
python3 perf/session.py "$DRIVER" --functions 10000 --jobs 2 --samples 30 \
    --edit-body --ranges --baseline "$BASE_DRIVER" --baseline-sysroot "$BASE_SYSROOT"
(cd lean && lake build && python3 run-tests.py)
cd compiler
cargo test -p proverb-syntax -p proverb-fmt
cargo xtask lean-compare parse
cargo xtask lean-compare resolve
cargo xtask lean-compare types
cargo xtask bench --record --note "macro slice and revision"
cargo xtask bench-gate --base origin/main
cargo xtask pr-check --base origin/main
cargo xtask check
cargo test --workspace
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
```

Record before/after benchmark lines on the same base machine. Run the relevant `diff-library`, `diff-programs` and `diff-run` checks with their Lean build prerequisites. Restore a placement comparison covering declarations and rejecting mutations. Review every changed expectation, registered decision, grammar example, formatter case and rendered diagnostic. Keep benchmark-only changes separate from accepted-language changes. The commands above are a future implementation checklist.
