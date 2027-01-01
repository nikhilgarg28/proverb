# Which Rust package can a checked program publish?

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0248 and building Rust source output
- **Rules:** `rustout.command`, `rustout.operation`, `rustout.modules`, `rustout.public`, `rustout.forget`, `rustout.crates`, `rustout.library`, `rustout.native`, `rustout.panic`, `rustout.tests`

## Question

Which remaining boundaries in [RFC 0248](../design/rfcs/0248-readable-rust.md)
should Nikhil accept? The [chapter](../spec/248-proposed-rust-output.md)
gives the recommendations. Each row below is **open**.

| Blocks | Options and recommendation |
|---|---|
| Panic policy in pure output | **Require non-unwinding implementations of the selected operations.** A wider guard would change decision 3. A general pre-mutation exception still lets a caller catch a specified abort, or unwind through a caller that has already mutated state. Resolve the counterexample below first. |
| Plain `cargo test` | **Keep tests discoverable in their files and launch a child per case in the same package.** Direct libtest execution shares statics even for pure code, contrary to `test.isolation`. The public Cargo feature fails the normal-build requirement. A separate test workspace loses ordinary discovery. A direct test exception risks skipped obligations. |
| `!Discard` | **Permit only owners passing the closed storage and effect checks**, mark them `#[must_use]`. Hiding all would lose the LevelDB constructor. Admitting all would let safe callers forget a registration or a duty. |
| Reachable surface | **Hide ways to fabricate values or supply laws**, including public trait methods and writable fields. Unsafe public wrappers would put proof checking on callers. Keep only rights that `foreign.roots` grants to arbitrary entries. A retained root may authorize work after return but cannot extend a loan. |
| Type identity across roots | **Keep separate roots' nominal types distinct** and require one common root to exchange them. A separately shared generated crate would require another design for calling private checked functions. |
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

A proof that a release eventually clears a flag breaks if a Rust caller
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
