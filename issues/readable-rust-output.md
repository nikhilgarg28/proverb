# Which Rust package can a checked program publish?

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0248 and building Rust source output
- **Rules:** `rustout.command`, `rustout.operation`, `rustout.modules`, `rustout.self`, `rustout.public`, `rustout.rights`, `rustout.rustabi`, `rustout.forget`, `rustout.crates`, `rustout.library`, `rustout.native`, `rustout.panic`, `rustout.tests`, `rustout.hook`

## Question

Which remaining boundaries in [RFC 0248](../design/rfcs/0248-readable-rust.md)
should Nikhil accept? The [chapter](../spec/248-proposed-rust-output.md)
gives the recommendations. The four decisions of 20:18Z stand. Nikhil's
20:45Z direction is to start with external entries, use the Rust permission
bundle in both directions, share generated dependencies, strengthen tests
and check identical source. They endorsed exhaustive refusal and comparison
again. The following details, including changes to earlier choices, are **open**.

| Blocks | Options and recommendation |
|---|---|
| External entries | **Keep the RFC 0115 C symbol and separately project a safe Rust function when possible.** Publishing every `pub fn` contradicts `trust.abi.export`. Dropping the symbol loses the existing interface. Reject invalid declarations at source. Report valid C-only entries. |
| Rust rights | **Lend `&Rust` or shared parts under `rust.rights` and `rust.generic.implement`.** An owned `Heap` may outlast the call. Allowing it would grant the caller more than a loan. C keeps `foreign.roots`. Confirm the narrower reading of [decision 1](../design/decisions/rust-exports-take-foreign-roots.md), which also admitted roots C supplies by value. |
| Rich signatures | **Add `pub extern "Rust" fn` for definitions and inherent methods.** This adds a source interface to `trust.abi.export` without a C ABI. C alone cannot express methods, generics, closures or ordinary vectors. A side list of names splits the contract from the definition. Keep the reverse crossing checks, including `rust.generic.types`. |
| Panic policy in pure output | **Require non-unwinding implementations of the selected operations.** A wider guard would change decision 3. A general pre-mutation exception still lets a caller catch a specified abort, or unwind through a caller that has already mutated state. Resolve the counterexample below first. |
| Plain `cargo test` | **Keep tests discoverable in their files and launch a child per case in the same package.** Use a one-line aborting hook and report expected failures as results. Direct libtest execution shares statics even for pure code, contrary to `test.isolation`. The public Cargo feature fails the normal-build requirement. A separate test workspace loses ordinary discovery. A direct test exception risks skipped obligations. |
| `!Discard` | **Permit only owners passing the closed storage and effect checks**, mark them `#[must_use]`. Hiding all would lose the LevelDB constructor. Admitting all would let safe callers forget a registration or a duty. |
| Reachable surface | **Hide ways to fabricate values or supply laws**, including public trait methods and writable fields. Unsafe public wrappers would put proof checking on callers. Seal implementations if sufficient. Reject a proposed Rust interface if its callers could bypass preconditions. A retained root may authorize work after return but cannot extend a loan. |
| Type identity across roots | **One implementation per invocation, with checked re-exports.** Sharing the entire implementation may link unused code or raise its library tier. Distinct builds have separate types and globals. Leave extracting a smaller shared crate open under the conditions below. |
| Printing and verification | **Use elaborator-resolved operation tags on the typed tree** and shared names, comments, checked entry facts and native metadata. IR-only printing loses source structure. Preserve safe indexing and explicit arithmetic modes. Stop on a borrow failure. Allow only private reviewed ABI and primitive unsafe sites. |
| Library and target | **Infer core, alloc or std**, report the cause and allow a ceiling. A fixed std requirement excludes targets unnecessarily. Map the RFC's table only where contracts match. Printing all of Proverb's std duplicates runtime code. Use generated bodies or audited support for the rest. |
| Dependencies | **Use direct calls with the checked Cargo graph** and the same selected native providers. Keep path inputs relative. A shim costs an extra ABI. Re-resolution can change feature selection, impls and behavior. Depends on pending RFC 0249. |
| Presentation and command | **`proverb build pkg --emit rust -o dir`**, deterministic rustfmt, edition 2024 and the release's fixed compiler (1.101.0 in the trial) as the initial minimum. No ambient configuration. Keep one file per selected input, report each erasure, and refuse incomplete output. Validating even pure Rust output requires the [fixed toolchain](../design/decisions/rust-crates-are-listed-in-the-manifest.md) as an opt-in exception to `rust.toolchain`. Skipping validation risks shipping unusable output. |

## Evidence and open conflicts

[Rust and C experiments](https://github.com/nikhilgarg28/proverb/pull/1331)
include the mutation `f.to_bits()` → `f as u64`, which compiled and failed
the test. Safe Rust limits some mistakes, but a wrong length passed to a
trusted adapter can invalidate its safety argument. Generated Rust does
not acquire a proof by type checking. Count imports via `rust::std` among Rust
calls. Whether generated standard-library operations can meet the pure
case is open.

**The existing foreign boundary is C-only.** Both safe projections and the
new syntax need an exception to `trust.abi.foreign` as amended by RFC 0115.
Keep ordinary Cargo links free of exported C names. In the C-facing final
artifact, verify that a name such as `read` cannot replace a system symbol.
The new syntax additionally extends `trust.abi.export`. Existing C
signatures and their callers' promises remain unchanged.

**An external entry has two checks.** The C source form still rejects
proofs and retains RFC 0115's special cases, including `&Current`,
`&mut Suspend` and constrained `ThreadId`. None supplies the missing
evidence to a safe Rust caller. `&Rust` is a shorthand for checking
rights. C declarations keep their syntax. For a proposed
`pub extern "Rust" fn len(&self) -> usize` the receiver type needs a
public path, its fields can stay private and callers need no extra facts.
A method returning a reference must preserve the receiver loan. Keep the
RFC 0234 implementation and lifetime restrictions on Rust trait methods.
A source trait as a public bound needs a checked interface of its own.
A trait with a proof-requiring method cannot expose that method even
if only our types implement it.

**Separate publication.** The spike passed a single `Token` between
`parser` and `reader`. Two packages with identical implementation bytes
gave E0308. Prefer publishing both facades against a single resolved
implementation. An independent generated dependency could work when
every use across the split is an approved external entry, type or
implementation. Check public dependency edges, type identity, layouts,
trait coherence, selected features, thread and drop requirements, statics
and symbol uniqueness in the final resolution. One remaining private
proof call rules out that split. A matching version alone is insufficient.
Keep independent outputs distinct unless a common identity can be validated.

**Decision 3 needs clarification before acceptance.** It must coexist
with [an abort ends the process](../design/decisions/an-abort-ends-the-process.md),
`ops.abort` and `rust.panic`. In a checked, dependency-free program, the
printer produced this Rust for a write, `std::ops::assert(ok)` and a write.

```rust
fn replace(x: &mut u32, ok: bool) {
    *x = 0;
    assert!(ok);
    *x = 1;
}
```

C aborted on false. Under unwind, changing only the launcher to catch it
gave `caught=true x=0` in dev and release. Proved indexing and arithmetic
do not rule out that failure. Require non-unwinding translations of abort
and fallible operations or reconsider the scope with Nikhil. Check capacity
overflow, allocation failure even without std, dynamic borrows, formatting,
destructors, spawn failure, joining and panics on detached threads too.

A self dev-dependency with `unwinding-tests` enabled ordinary binaries in
mixed `build --workspace --bins --tests` under Cargo resolvers 1, 2 and 3.
An ordinary example caught a callback panic with `x=0`. A public feature
or `--all-features` grants the exception directly. Inside a test a catch,
cleanup, surviving worker or later test can observe broken invariants.
Test mode cannot relax any safety assumption of an unsafe adapter.

**The hook runs before unwinding.** On Rust 1.101.0 the hook stopped a
dependency panic directly, on a worker whose join was ignored and inside
its own catch. A file exemption leaked `x=0` from ordinary code in the
test file and from a dependency using `#[track_caller]`. With no exemption,
a Rust `assert!` killed the test process before the next case ran. Returning
`Err` let the next case run. Even that strict hook leaked `x=0` through
`resume_unwind`, replacement of the global hook and a consumer test with
no hook. See [the trials](https://github.com/nikhilgarg28/proverb/pull/1331).
Keep the helper as a default precaution. A fresh child protects later
tests but a catch inside the child can still observe invalid state.
Never depend on the hook for soundness.

A same-package proxy trial passed plain tests, release, all-target check
and Clippy while refusing ordinary unwind builds. Explicitly testing every
target with every feature failed. It disabled doc and integration discovery
and did not solve downstream tests. See [measurements and limits](https://github.com/nikhilgarg28/proverb/pull/1331).
Resolve these cases before implementation. Decide whether Rust integration
and doc tests can drive a guarded child without linking it into the
unwinding harness. A Proverb integration client may need a private module
copy to call a public Proverb function requiring proof. Never widen the
Rust API to accommodate that call. The separate-workspace runner
also costs one launch per case and loses plain test discovery.

`rust.generic.types` excludes linear values. The proposed `!Discard`
exception concerns a concrete projection of a C entry, such as an opaque
builder with a reviewed destructor. It cannot confer `Type` at a Proverb
generic crossing. Rust can still instantiate an exported `id<T>` with
that value, so check every instantiation its Rust bounds permit. A proof that a release eventually clears a flag breaks if a Rust caller
can forget the token for it. Even `Ticket(u32)` fails that test. A closed
builder may instead own just counters and buffers. Neither dropping nor
forgetting it must matter to anyone else. Distinguish input rights from
output obligations. RFC 0115 permits fresh owned roots and assumes
[foreign callers](../spec/115-proposed-foreign-boundary.md) respect them.
Rust code may call repeatedly or concurrently. A safe interface requires
no extra promise from it.

On acceptance extend `trusted.backend` and `trusted.erasure` to cover
the new source-to-operation path, visibility, lifetimes, representation,
drop, library contracts, evaluation order, build graph and guards.
Retain the evaluator, Rust call, target, C header and trusted foreign
contract assumptions as applicable. Include the original reason, site
and evidence for each unsafe operation. No extra caller assumption for
safe Rust. Preserve per-declaration caching of resolved facts and make
target, dependency graph, feature set and formatting inputs explicit.

## Verification before shipping

The self-printing files use private `eval(u32) -> u32` functions in
rustfmt layout. Cover fixed-width and wrapping arithmetic, control flow,
arrays, slices, simple borrows, records, enums, tuples, generics, float
bits, ordinary comments and docs. Test original bytes as Rust and Proverb
before printing. All 25 final modules passed, with 175 matching
results. The [exact inputs and blockers](https://github.com/nikhilgarg28/proverb/blob/d60883425df6516e725ba0c1d4a7c2f9cd41aad8/spikes/rust-output/SELF.md)
include three initial byte mismatches. The trial already accepts local
shared and mutable references and `*x`. Extend to stored and captured
loans, tuple reborrows, lifetimes and deref coercions as RFCs 0227 and
0229 land. Require all four checks for each addition. Keep printer
limitations such as folded constants separate from intended differences
such as unproved overflow, out-of-range shifts and ordinary `pub`.

Run every executable repository case through both backends for the same
target and inputs. Compare values, effects, output, failure and abort,
including both profiles. Use clients or harnesses for libraries and
negative compilation tests for inaccessible APIs. Record every unsupported
case separately. Never count two refusals or a missing test as agreement.
Damage the conversion, guard and exposure checks. Verify locked clean
reprints and compile the emitted Rust with warnings denied. A later
operation correspondence check could reduce trust at the cost of carrying
and comparing evidence through erasure.

## Log

### 2027-01-01, project thread on Rust output

Nikhil answered “Yes to all of it” at 20:18:01Z to the four recommendations
on rights, modules, panic scope and comparison with C. The [RFC](../design/rfcs/0248-readable-rust.md)
links the four decision records. They did not decide the `!Discard` boundary
or accept this RFC.


### 2027-01-01 20:45Z, same thread

Nikhil asked about external functions, the Rust permission bundle,
deduplication, stronger tests and programs that print as themselves.
The draft follows that direction. They have not approved a new export
syntax, separate-crate extraction or changing the by-value decision.
