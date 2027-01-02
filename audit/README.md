# Proverb compiler and language audit

> **DO NOT MERGE.** This draft tracks follow-up work on the audited snapshot. Record fixes in separate PRs and close this draft when the work is complete.

1. [Generic dispatch](#1-a-checked-generic-call-runs-the-wrong-implementation)
2. [Proof obligations and trust](#2-what-a-successful-proof-means)
3. [Compiler bugs and coverage](#3-implementation-gaps-that-block-ordinary-programs)
4. [Standard library](#4-can-proverb-implement-its-own-standard-library)
5. [Compile times](#5-edit-compile-and-test-latency)
6. [Runtime](#6-runtime-performance)
7. [Stage boundaries](#7-stage-boundaries-and-integration-order)
8. [Reproduction](#8-reproduction-and-limits)

[Review of all 81 open pull requests](pull-requests.md)

**Fix generic dispatch before extending the verifier.** I built the same checked Core file with C, Cranelift and LLVM. Every development build returned 11 from a call whose source contract requires 29 for the selected implementation. Every release build returned 29. The compiler verifies the helper, then passes it the wrong implementation.

The best next milestone is a verified fixed-capacity buffer of non-Copy elements. It forces the compiler to preserve generic evidence, initialized state, drops, mutable access and arithmetic bounds together. Grow that buffer into Vec once the allocation contract is available. Keep a fast edit benchmark and a matched runtime benchmark for the same code.

Reviewed [main 5cf62d1d5](https://github.com/nikhilgarg28/proverb/commit/5cf62d1d5011905bcfc191e3926e213bebd91e8e) and [all 81 open PRs in the snapshot](pull-requests.md). I compared every PR’s head and base and simulated merging each head locally. I read selected implementation and design changes closely. The executions below use main. No PR stack was built as a combined compiler.

## 1. A checked generic call runs the wrong implementation

**P0 · Reproduced · Affects the guarantee from source to executable.** The [generics rule](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/spec/07-generics.md#L166-L173) requires the shared and specialized strategies to have one meaning. The example uses two implementations of the same trait for the same receiver, distinguished by the trait’s parameter. Neither uses foreign code or a user assumption. [The method rule](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/spec/16-modules.md#L328-L344) explicitly preserves application identity. [Decision D51](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/design/decisions/trait-values-rfcs-accepted.md) restricts [existential trait values](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/spec/25-core-trait-values.md#L12-L26) to one bound per trait. This program uses ordinary generic parameters. If the restriction is extended to them, diagnose the second application at the declaration and specify what happens with inherited bounds.

Save this as `dual.prvb`. The two helpers should add 11 and 29.

```
trait Read<A> { fn read(&self) -> u32; }
impl Read<u32> for bool { fn read(&self) -> u32 { 11 } }
impl Read<bool> for bool { fn read(&self) -> u32 { 29 } }
fn num<T: Read<u32>>(t: &T) -> u32 { t.read() }
fn flag<T: Read<bool>>(t: &T) -> u32 { t.read() }
fn both<T: Read<u32> + Read<bool>>(t: &T) -> u32 { num(&t).wrapping_add(flag(&t)) }
fn main() -> u32 { let b = true; both(&b) }
```

| Bounds on both, in order | Dev C / CL / LLVM | Release C / CL / LLVM |
|---|---:|---:|
| Read of u32, then bool | 22 / 22 / 22 | 40 / 40 / 40 |
| Read of bool, then u32 | 58 / 58 / 58 | 40 / 40 / 40 |

CL means Cranelift. Reversing two independent bounds changes which implementation runs twice. Each number is the actual process exit status, and all fit in eight bits.

### A version with checked postconditions

Save this as `contract.prvb`. The sole call in `both` goes through `flag`, whose bound is exclusively `Read<bool>`. Its guarantee refers to the value of that implementation. The executable returns the result unchanged. I put the guarantee on the helper. The outer function and main make no additional claim.

```
trait Read<A> {
    logic fn value() -> Nat;
    fn read(&self) -> (r: u32) gives(@(r === Self::value()));
}
impl Read<u32> for bool {
    logic fn value() -> Nat { 11 }
    fn read(&self) -> (r: u32) gives(@(r === <bool as Read<u32>>::value())) { let h = prove!(<bool as Read<u32>>::value() === unfold!(<bool as Read<u32>>::value())); 11 }
}
impl Read<bool> for bool {
    logic fn value() -> Nat { 29 }
    fn read(&self) -> (r: u32) gives(@(r === <bool as Read<bool>>::value())) { let h = prove!(<bool as Read<bool>>::value() === unfold!(<bool as Read<bool>>::value())); 29 }
}
fn flag<T: Read<bool>>(t: &T) -> (r: u32) gives(@(r === T::value())) { t.read() }
fn both<T: Read<u32> + Read<bool>>(t: &T) -> u32 { flag(&t) }
fn main() -> u32 { let b = true; both(&b) }
```

Changing only the final 29 in the method body to 28 is rejected with P0312. The original exports, rechecks and runs. All three dev backends return 11 and all three release backends return 29 from the same exported file. Adding a guarantee to the forwarding function for the second bound also exposed an order-dependent failure to prove the guarantee. This last symptom may involve elaboration or search.

From the repository root, after a release build of the driver, set `PB` to the absolute path of the proverb executable. The loop explicitly prints nonzero program results.

```bash
"$PB" elab --loose --core contract.prvb > checked.json &&
"$PB" check --core checked.json || exit 1
for profile in dev release; do
  for backend in c cranelift llvm; do
    out="./check-$profile-$backend"
    "$PB" build --core checked.json --profile "$profile" --backend "$backend" -o "$out" || exit 1
    result=0
    "$out" || result=$?
    printf '%s %s %s\n' "$profile" "$backend" "$result"
  done
done
```

### Where the distinction disappears

1. [Bound](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13.rs#L813-L825) stores arguments, indices and associated bindings. [closure_at](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/kernel.rs#L1775-L1798) traverses whole bounds, but [brought_at](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/kernel.rs#L1933-L1955) collapses them by trait name. [Dictionary and projection names](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/kernel.rs#L944-L956) omit the trait application.

2. [The eraser](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/mod.rs#L354-L380) repeats the same loss in `bound_refs`. [Shared parameter construction](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/body/shared.rs#L1462-L1475) and [forwarding](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/body/shared.rs#L938-L954) use the type parameter and trait name. The concrete table representation can already carry a whole bound. The forwarding step cannot select it.

3. [Lean broughtAt and witnessOf](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/lean/Proverb/CoreSpec/Kernel.lean#L1580-L1598) and [Lean erasure](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/lean/Proverb/CoreSpec/Erase.lean#L803-L812) share the once-per-trait convention. A Rust-to-Lean comparison can agree on that convention. [Incremental verification](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/testing_session.rs#L232-L264) compares the same specialization policy against a fresh lowering. Neither comparison alone tests the required equality across policies.

This establishes a source semantics and contract preservation failure. I did not establish that the proof kernel derives a false proposition in isolation. The demonstrated discrepancy is enough to treat the development executable as unreliable for these calls.

### Repair and acceptance criteria

**Contain immediately.** Detect two incompatible applications of one trait in the transitive bounds of a parameter. Use specialization for the affected definitions where a finite closed instance is available. Reject unsupported ambiguous cases before admission or emission. Specialization alone leaves the proof-context naming problem open.

**Repair at the typed interface.** Resolve each use to a parameter slot or an implementation plus substitutions and child witnesses. Check the normalized receiver, trait, arguments, indices, associated equalities and supertrait path in Core. Give distinct obligations distinct identities. Merge duplicates only after establishing equality and consistency of bindings. Preserve the checked slot through packing, erasure, table construction, forwarding and specialization. Invalidate serialized and resident products that encode the old slot order.

**Test independently.** Add both source probes with an explicit expected result. Permute bounds and impl declarations, then add a diamond supertrait, an associated output, a generic callback and a two-package wrapper. Require the same answer from fresh and incremental builds, exported Core, both generic strategies and all backends. Run a wrong-method-body control. Compare to the declared result even when the model agrees with the compiler. The existing [operator regression](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/testkit/tests/source-runs/operators-through-bounds.prvb#L39-L85) defines small and large with two Add bounds, but its main reaches only the Not implementation. Give both Add implementations executable bodies and call the functions. Also test two different output layouts, with IR validation before execution.

**PR interaction.** Adopt the direction of [#318](https://github.com/nikhilgarg28/proverb/blob/cc30a129f7bbf5ba65a40a4349664d031ce8c2d0/design/rfcs/0089-impl-evidence.md#L9-L40) and require evidence identity to survive lowering. [#316’s new dictionary order](https://github.com/nikhilgarg28/proverb/blob/79e47d073264b056dfd372841157c34ff0fe8878/compiler/crates/core/src/chapter13/kernel.rs#L3321-L3348) still checks visited entries and searches prerequisites by trait name. Its [supertrait check](https://github.com/nikhilgarg28/proverb/blob/79e47d073264b056dfd372841157c34ff0fe8878/compiler/crates/core/src/chapter13/check.rs#L4817-L4833) collects names. Port the law proofs with full application identity. The new laws will serve little purpose if a different dictionary executes.

Change [#318 decision G6](https://github.com/nikhilgarg28/proverb/blob/cc30a129f7bbf5ba65a40a4349664d031ce8c2d0/issues/impl-evidence.md#L23) and [the dictionary rule](https://github.com/nikhilgarg28/proverb/blob/cc30a129f7bbf5ba65a40a4349664d031ce8c2d0/spec/89-proposed-impl-evidence.md#L35-L42) before acceptance. “One dictionary per trait” is precisely the wrong equivalence relation here. Coherence can make two paths to the *same instantiated requirement* interchangeable. It does not equate Read of bool with Read of u32. A well-founded search and a unique implementation for each of those requirements still leave two distinct requirements.

## 2. What a successful proof means

### P1 · Ord admits a comparator that contradicts a total order

**Reproduced.** This program returns 42 in both profiles. The two calls report Greater in opposite directions. [The standard trait](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/cmp/cmp.prvb#L64-L78) only ties the Equal case to equivalence. The other two cases are interchangeable for unequal values. [The specification](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/spec/07-generics.md#L176-L206) promises a model-level TotalOrder. PartialOrd likewise lacks a relation connecting partial_cmp to a model order.

```
use std::cmp::{Ord, Ordering};
#[derive(Model, PartialEq, Eq)]
#[model(derive(PartialEquiv, Equiv))]
struct Key { x: u32 }
impl Ord for Key {
    fn cmp(&self, other: &Self) -> (r: Ordering)
        gives(@(match r { Ordering::Equal => self == other, _ => !(self == other) }))
    {
        if self.x == other.x { Ordering::Equal } else { Ordering::Greater }
    }
}
fn main() -> u32 {
    let a = Key { x: 1 };
    let b = Key { x: 2 };
    match a.cmp(&b) {
        Ordering::Greater => match b.cmp(&a) { Ordering::Greater => 42, _ => 0 },
        _ => 0,
    }
}
```

A sorting routine cannot prove sortedness or justify binary search from this interface. An ordered map cannot justify a unique search path. This program meets the weaker implemented contract. It demonstrates missing obligations in the language implementation.

Require a logical order on the model with totality, transitivity and two-way comparison iff equivalent. Derive strict comparison from it. Make cmp specify all three outcomes and make partial_cmp specify incomparability. Prove compatibility with equivalence, including keys whose equivalence ignores other fields. Test a three-key cycle as well as this two-key example. Hash needs equal traces for equivalent keys, a separate obligation.

### P1 · Replace syntactic relation tests with checked laws

[The classifier](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/types/src/founded.rs#L249-L350) examines the body’s syntax. [The caller](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/types/src/founded.rs#L830-L840) excludes std, and [Equiv validation](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/types/src/founded.rs#L975-L1010) consults the resulting shape. This restricts how correct relations can be written and makes a maintenance change to that recognizer consequential. [The actual trait](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/logical/mod.prvb#L15-L45) carries no symmetry or transitivity members. I found no false kernel theorem from the classifier.

Keep exact equality for substitution. Permit conversion from user equivalence only with a checked exactness proof. The law members in #316 are a high-value change. Require that proving a law cannot assume that same law through a helper, default body or supertrait cycle. Test these as failed proof obligations after resolution succeeds. A missing name is a weak negative test of proof search.

### P1 · Separate a checked client from a closed implementation

**Reproduced.** The following checks successfully. Both build profiles stop with P0300 because the method has a pending body. A matching wrapping_add control builds and returns 15. The existing [checked_add regression](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/tests/build_commands.rs#L103-L124) confirms that the separation is intentional.

```
fn main() -> u32 { 10u32.saturating_add(5u32) }
```

For the wrapping_add control, `check --trust-report` produced a 4,403,620-byte all-declarations report. It contained 640 rows, including 430 bodyless and 210 intrinsic declarations. Of these, 414 bodyless and 209 intrinsic rows had no source attribution. These are inventory counts. They do not imply 640 call dependencies. [Report construction](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/build.rs#L438-L524) walks all ordinary signatures and [pending-body indexing](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/pipeline.rs#L904-L940) runs for build and test preparation.

Retain a fast conditional check. Also offer a closed check for libraries and selected executable roots. Emit two machine-readable sets, the complete declaration inventory and the transitive assumptions used by the selected entry or exported theorem. Include proof-only edges, hidden dictionary laws, pending bodies, root grants, target assumptions and a stable library revision. Distinguish an intentionally trusted primitive from a placeholder. Fail the closed check on any reachable placeholder. Test that an unused stub does not disqualify a closed client.

### P1 · Reconcile machine proofs, assumptions and the shipped library

[The trust record](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/design/TRUST.md#L15-L43) cites MemSound.lean and Memory.lean, both removed in [fa0037927](https://github.com/nikhilgarg28/proverb/commit/fa0037927). It describes the independent kernel comparison and root grants as future work, while [CI](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/.github/workflows/ci.yml#L185-L191) exercises the comparison and [std start](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/perm/perm.prvb#L25-L33) grants the roots. [RFC 0082](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/design/rfcs/0082-machine-model.md#L1-L6) says accepted while [chapter 82](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/spec/82-proposed-machine-model.md#L1-L7) says undecided. These discrepancies change what a contributor believes must be verified.

The current [adequacy and no_fault theorems](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/lean/Proverb/Machine/Corp.lean#L502-L518) are useful. They assume an initial invariant and a machine Run. No_fault also requires a justified Triple and matching holdings. The missing link is to show that each operation emitted from admitted Core establishes those premises and that the runtime representation implements the step. [Memory primitive checking](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/check.rs#L5216-L5284) checks runtime shape and leaves the contract to the declaration. Compare the extra [arithmetic obligation check](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/check.rs#L6539-L6567).

Start with one typed load, take, store and overlapping move. For each, record the exact authorized declaration, ownership transferred, initialization state, provenance, alignment and zero-size cell identity. Prove the correspondence to the machine operation, then test preservation across erasure. A bytewise move may have no visible payload and still transfer a logical obligation. Treat storage layout and ownership conservation as distinct properties.

The sysroot is another trust boundary. [The stored library](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/sysroot/src/lib.rs#L1-L23) omits proof bodies. [admit_checked](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/proof_kernel.rs#L1557-L1574) intentionally imports earlier judgments. Publish the proof-bearing build inputs and an independently replayable artifact alongside the fast image. Keep ordinary admission separate in the API and scope the trusted loader to sealed library data. Test that the replay yields identical exported statements, target and erased bodies. This preserves hot-path reuse.

## 3. Implementation gaps that block ordinary programs

### P1 · Zero repeats produce invalid runtime IR

The following one-line program exports to Core and erases. Both `check` profiles and all six backend/profile builds fail with P0900, “repetition requires a positive length.” Replacing 0 with 1 builds and returns 42 in both default profiles.

```
fn main() -> u32 { let _a = [1u32; 0]; 42u32 }
```

[Core](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/check.rs#L2967-L2984) accepts zero repeats of a Copy operand. [Erasure](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/body.rs#L1329-L1335) always constructs ArrayRepeat. [The verifier](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/codegen/src/verify.rs#L564-L574) requires a positive count. Keep the verifier invariant and lower the empty case to the existing empty array form, preserving any required initializer effects. [LLVM’s repeat lowering](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/backend_llvm/src/lower.rs#L702-L719) assumes there is a first element. Specify count-zero evaluation and non-Copy behavior explicitly. Test 0 and 1, a side-effecting initializer, a zero-size element and a nested array.

### P1 · Generic arrays have profile-dependent availability

Both programs below fail in dev with P0300 and work in release, returning 29 and 11. A generic function reading an existing pair by index returned 11 in both profiles. A concrete swap using std::mem also worked in both.

```
fn pair<T>(x: T, y: T) -> [T; 2] { [x, y] }
fn main() -> u32 { let a = pair(11u32, 29u32); a[1] }
```

```
fn dup<T: Copy>(x: T) -> [T; 2] { [x; 2] }
fn main() -> u32 { let a = dup(11u32); a[0] }
```

[The profile choice](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/build_options.rs#L415-L425) selects `AlwaysShare` or `AlwaysSpecialize`. [Shared layout](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/body/shared.rs#L436-L520) handles tuples and named aggregates. [Shared assignment](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/body/shared.rs#L825-L872) also needs array construction. Add a capability check before selecting a shared body. For unsupported closed instances, specialize consistently across callers and callbacks. Long term, implement checked length × stride, element alignment and partial cleanup. Test lengths 0, 1 and 2 with zero-size, aligned and non-Copy elements.

### P2 · A user proof mistake becomes an internal compiler error

[The exact-disequality fixture](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/litmus/logic-eq/exact-disequality-variant-2.reject.prvb#L5-L8) returns a proof of equality where negation is required. I reproduced P0907 with instructions to report a compiler bug. The marked code is P0200. [not_admitted](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed.rs#L3048-L3101) recognizes one error by matching the suffix of a string. [The kernel](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/proof_kernel.rs#L1546-L1556) emits a different generic mismatch for a returned term. Both reject the bad proof. Return structured failures with expected and actual propositions and origin. Distinguish user text, generated proof, and compiler invariant failure.

### Coverage and what it measures

I ran the release driver over 1,997 loose litmus files. I excluded 73 with virtual file markers from the CLI analysis because loose mode collapses those boundaries. Two positive fixtures import their own package by the name example. I reran them in a directory named example and both checked. With that correction, **607 of 819 single-file positives checked and 212 failed**. The failing set matched [the positive gap list](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/tests/chapter13_positive_gaps.txt). This corpus includes deferred designs and hard cases. Its pass rate cannot estimate the fraction of arbitrary programs Proverb could verify.

| Selected topic | Checked | Positive examples |
|---|---:|---:|
| Generic traits | 42 | 49 |
| Numeric operations | 25 | 42 |
| Permission records | 13 | 45 |
| Permission deeds | 30 | 49 |
| Lending | 3 | 6 |
| Using blocks | 0 | 4 |
| Closures | 0 | 3 |
| Exact equivalence | 0 | 9 |

**1,104 of 1,105 single-file negatives were rejected**, which includes unsupported syntax and unrelated diagnostics. The sole acceptance is [generic-enum-matched](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/litmus/core-case-consume/generic-enum-matched.reject.prvb#L1-L12). Its exported Core moves the scrutinee in both arms, with an empty binder list for Nothing and an explicit payload drop for Just. [The regression test](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/tests/chapter13_rejections.rs#L90-L101) requires success. Reconcile the fixture with the later consuming-match rule and keep a distinct rejected use-after-match case.

The committed [mark ledger](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/testkit/tests/litmus_marks.txt) has 903 of 1,154 marks reported at their expected code and line. It also records 119 unsupported, 67 wrong, 54 stopped and 11 Core-only failures. These are snapshot counts. Track each stage independently. A negative that first fails in resolution says nothing about whether a later invalid argument would be rejected. Test a neighboring valid case and the exact failure at the intended stage.

## 4. Can Proverb implement its own standard library?

The dependencies matter more than the number of missing methods. [Option](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/option/option.prvb#L12-L62), [Result](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/result/result.prvb#L12-L61), [replace and swap](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/mem/mem.prvb#L14-L32) and [Iterator](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/iter/iter.prvb#L14-L47) give useful starting points. The current [foundation root](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/foundation/lib.prvb) describes the intended layer. [Allocation](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/alloc/alloc.prvb), [Box](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/boxed/boxed.prvb), [Vec](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/vec/vec.prvb), [text](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/text/text.prvb), [hashing](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/hash/hash.prvb) and [formatting](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/std/fmt/fmt.prvb) lack the corresponding production APIs. Treat a name resolving, a contract checking and an executable working as separate milestones.

### Build these clients in order

**1. A small generic buffer.** Start at capacity four, with one owned slot per element. Keep the logical sequence equal to the initialized prefix. Require 0 ≤ len ≤ capacity and empty slots above len. Push transfers ownership exactly once. A full push returns the original value unchanged. Pop transfers the last element and clears the slot. On ordinary early returns, a drop counter must show each remaining element was destroyed once. Test a zero-size linear element. No allocator or general const evaluation is needed for this first client.

Use [#233’s Slot interface](https://github.com/nikhilgarg28/proverb/blob/081e46e282e22e548e0bba302708c8f95f6a8261/std/partial/partial.prvb#L1-L46) as the starting point, reworking storage around the current machine rules. Its discriminant is ghost state. Check the conditional Copy derivation with tests on a full non-Copy slot. Require the checked conversion to account for every outstanding drop obligation. #233 has 133 conflicting paths against this main and contains work from #226. Separate the container proof, derive machinery and backend experiments.

**2. Slices, mutation and split_at_mut.** Require disjoint intervals to rejoin with the original extent and updated element models. Test empty halves, both endpoints, nested loans and an early return from the second loan. [#307’s exit check](https://github.com/nikhilgarg28/proverb/blob/f6bdd2907706994ee48a416670ec15ee320f2e55/compiler/crates/core/src/chapter13/check.rs#L2630-L2671) checks the pinned place and exit function. Keep that. The PR describes an unresolved loss of the index on an abstract Inside type. The [lending adapters](https://github.com/nikhilgarg28/proverb/blob/f6bdd2907706994ee48a416670ec15ee320f2e55/std/lifetime/lifetime.prvb#L226-L243) also assume that the views share the original address. Record and check their layout identity. Run the generic client alongside the concrete one before claiming general scope support.

**3. Box, allocation failure and Vec.** Build one allocation token with its original layout and a typed initialized range with a unique logical identity. Distinguish capacity zero, zero-size T and a failed allocation. On reserve failure, the caller retains its old buffer, elements and allocator token. On success, transfer each element once, retire the old range and return the original allocation using its original layout. Check size multiplication against the target’s maximum object extent before allocation. Implement extend and drain with an invariant describing the holes left on early exit. Use #309 to simplify the model only if these cases still typecheck.

**4. Iterators, errors and closures.** Keep the `step` and `within` laws. Add sequence-level laws for what was yielded and what remains. Specify end-of-iteration stability only for adapters promising it. Start with map, filter and a fallible fold. Exercise a mutable capture, consuming closure, a failure mid-iteration and a pending borrow on the error edge. This makes #128, #252 and #307 interact in a single executable. An implicit early return must use the same checked cleanup path as a written one.

**5. Maps and strings.** Build binary search and an ordered set against the repaired Ord laws. Then specify lookup and insert against a finite map, with hash agreement under equivalence and collisions resolved by equality. For String, maintain valid UTF-8 over initialized bytes and prove slicing at scalar boundaries. Keep an OS string or byte path distinct from UTF-8. Use a formatter writing into a bounded buffer as a client for borrow restoration and partial writes.

**6. Host I/O and sharing.** Introduce a minimal reader and writer with an explicit world or trace model, short reads and writes, errors and close behavior. Use a deterministic in-memory implementation for the same contracts. [The test driver](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/build.rs#L298-L311) still treats unbound C imports specially. Require equivalent binding validation for build and test. Delay shared mutable concurrency claims until ownership transfer, atomic ordering and interference have a semantics. A proof about a sequential machine does not establish that semantics.

### What “verify almost all programs” can realistically mean

[Chapter 13’s soundness statement](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/spec/13-core.md#L1207-L1228) allows divergence and abort. A returning result can satisfy its contract even when a service fails to respond on every interesting input. Give users separate guarantees for partial correctness, absence of abort under stated preconditions, termination or bounded progress, and external effects. Make the first two routine, with explicit decreasing measures and invariants available for the others.

Keep automatic search predictable. Use known facts and short order paths automatically. Allow explicit case motives, local lemmas, induction, witnesses, frame facts and loop measures when automation stops. Report the remaining obligation and missing evidence. Keep the search budget independent from whether a user-supplied proof is expressible and checkable. Measure expressiveness by completed clients, residual assumptions, manual proof size, and latency after changing a lemma used by many callers.

## 5. Edit, compile and test latency

**P1 · Make a local edit stay local all the way to the test.** The counters show real reuse in typing, elaboration, checking and code generation. They also show two places where a tiny edit can force thousands of exports. Even a request that changes nothing still spends hundreds of milliseconds preparing an unchanged 10,000-function package.

### One space invalidates every typed export

I used the Jitter-enabled driver with the KV store, both native ahead-of-time (AOT) and Jitter execution, and `--verify-incremental`. I replaced only the workload generator in [perf/session.py](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/perf/session.py#L188-L211). The file began with `fn first() -> u32 { 10u32 }`, followed by 998 unused functions returning their ordinals and a test returning Err(first()). Each step below starts from the previous one. Both modes returned the expected values and yielded exactly these recomputation counts. Each pair is library / test.

| Edit | Typed bodies | Typed exports | Checked bodies |
|---|---:|---:|---:|
| Insert one leading space | 0 / 0 | 999 / 1,001 | 0 / 0 |
| Change 10 to 11 | 1 / 0 | 1 / 1 | 1 / 1 |
| Change 11 to 100 | 1 / 0 | 999 / 1,001 | 1 / 1 |
| Repeat unchanged | 0 / 0 | 0 / 0 | 0 / 0 |
| Remove leading space | 0 / 0 | 999 / 1,001 | 0 / 0 |
| Change 100 to 101 | 1 / 0 | 1 / 1 | 1 / 1 |

[export_namespace](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/types/src/replay.rs#L837-L873) combines all files, positions, resolutions and numbered nodes. [live_export](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/types/src/replay.rs#L216-L244) needs this guard because old records retain coordinates and read answers. In the 10,000-function signature workload both targets rebuilt all exports, although only one and two checked bodies changed. The [mixed regression](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/perf/session.py#L75-L85) explicitly skips several edit classes in its one-export assertion. A 15-edit run covering the declaration reversal passed fresh comparison with KV in both modes.

Split the record into a position-independent semantic result with local node identities and a current source map for diagnostics, debug info and generated spans. Key the result on binding identities and observed facts, including candidate-set changes, negative lookups, signatures, proof bodies actually unfolded, layout and target. Rebind source locations on a hit. Keep the current full validation until diagnostics, code, trust reports and proof terms replay correctly across insertion, reordering, shadowing, import and impl changes. Removing positions from the current hash alone would be unsafe.

### The default build also recomputes unchanged exports

On a same-width 10,000-function leaf edit, the default build reused 9,998 of 9,999 typed bodies in the library and 10,001 of 10,001 in the test. It reused zero typed exports in either. With KV active the two targets rebuilt one export apiece. The default driver’s first mixed-edit assertion failed with (0, 999) and (0, 1001) for hits and misses. This was a reuse assertion, with no observed incorrect test result.

[The features](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/Cargo.toml#L44-L46) are opt-in. [begin_session](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/cache.rs#L101-L119) installs resident bodies only for a [live database](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/kv.rs#L12-L30), which itself requires PROVERB_KV_DIR. Give in-process export reuse its own lifetime independent of persistence. Preserve archive read accounting for eviction, target and library invalidation, and bounded memory. Print the active mode and fallback reason in timing output. Add a harness switch to run AOT alone and require an appropriate counter budget for each supported configuration.

### Measured time to the first test result

These are medians in milliseconds across 12 requests after one warmup at two jobs. [The harness](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/perf/session.py#L15-L48) starts timing after writing the file and checks a deliberately failing test’s changing result code and the execution path. Fresh launches a process for each request. The other rows keep the driver resident. All use a warmed standard library. The first column uses the default build. The two KV columns use the same feature-enabled binary. Shared CPU load varied, so the differences between columns are directional.

| Workload | Default AOT | KV AOT | KV Jitter |
|---|---:|---:|---:|
| 1k leaf, fresh process | 368 | 380 | 419 |
| 1k leaf, resident | 109 | 131 | 120 |
| 10k unchanged | 756 | 388 | 333 |
| 10k leaf | 858 | 447 | 424 |
| 10k signature and caller | 859 | 693 | 657 |
| 10k predicate | 3,156 | 1,771 | 1,471 |

At 10,000 functions with a leaf edit, default AOT spent median 428 ms in typecheck, 151 ms in chapter13-frontend, 48 ms resolving, 42 ms in chapter13-check and 23 ms linking the test. KV AOT spent 171, 73, 42, 30 and 28 ms there. KV AOT needed 447 ms to the result and 456 ms to completion, with a median reported peak of about 354 MiB. The slowest result took 601 ms. Stage medians sum repeated labels across both targets per request and need not add to elapsed time.

**The biggest measured delay is a logic edit.** The predicate test changes one of 9,999 independent definitions of n < 10 to n < 11 or back and runs a fixed test. In KV AOT the [chapter13-frontend stage](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/pipeline.rs#L941-L956) alone took a median 1,249 ms despite just one elaborated declaration and one admitted definition recomputed per target. First and last edits were both slow. Instrument [snapshot validation](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed/live.rs#L410-L449), environment rebuilding, term copying, linking and ordered publication separately. Validation can clone four maps and scan all retained read sets. This is a source-level candidate. I did not attribute the full delay to cloning. Retain immutable tables by revision and validate changed entries through reverse dependencies.

Keep the [resident library](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/testing_session.rs#L15-L36). Cache the validated inputs and immutable result of an entire unchanged target. Rerun the test even on an exact compilation hit. Then replace [repeated resolution](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/driver/src/pipeline.rs#L572-L606) and [per-target export staging](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed/live.rs#L42-L88) with updates to changed declarations. Share production and test results only where configuration, resolution, test-only declarations and reads agree. Count bytes scanned, dependencies validated and allocations on a hit. These counters will explain why a 100% hit rate can still be slow.

### Cold and one-shot compilation

The first loose check with an empty sysroot spent 24.54 s in std-load, including library construction. With that image warm, I launched 11 measured processes per case after a warmup on a one-function manifest using wrapping_add and two threads. Median wall times were 274 ms for unchanged check, 249 ms for a literal edit, 284 ms for unchanged build and 288 ms for an edited build. The last spent 76 ms in std-prefix, 94 ms in std-load, 1.9 ms typechecking, 4.2 ms in chapter13-check and 41 ms linking. Bundle a validated, target-keyed library image and measure mapping, relocation and import separately. For interactive use prefer a resident session.

### Where performance PRs pay off

[#280’s measurements](https://github.com/nikhilgarg28/proverb/blob/b0988bed3bd32a2b11edd863c58458464c900ea1/compiler/crates/driver/examples/packed.md#L1-L27) show indexed open-and-walk falling from 4.68 to 2.15 ms per thousand functions at eight additions each, with 7.1% more storage and no resolved end-to-end gain. Defer a format migration until a workload opens enough records. Treat the linker projects #90, #91 and #99 similarly. They may matter to small builds or other platforms. The measured large edit spends most of its time earlier.

[#283’s solver experiment](https://github.com/nikhilgarg28/proverb/blob/ef1933c40676b6078ace3460b160c75fb7c91038/spikes/linear-arithmetic/README.md#L1-L24) measured 25.79 ms fresh, 24.46 ms with a warm elimination plan and 0.68 ms with a direct order path on one chain. Main already has [direct paths](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed/linear.rs#L2112-L2126) and [balanced certificates](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed/linear.rs#L1763-L1773). Preserve those workloads as regressions. My small u32 chains of 3, 6 and 12 arguments, proving x₀ is less than the last term from consecutive inequalities, gave noisy median chapter13-check times of 5.3, 5.8 and 11.5 ms in five one-thread runs each. This measures a wider stage. Track proof construction and independent rechecking separately from search.

## 6. Runtime performance

I ran the [repository suite](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/perf/runtime/README.md) with five timed rounds and a 60 ms calibration target. All 477 validation checks passed across the tested inputs and configurations. The table shows median milliseconds per call for the straightforward implementations. The harness times the call loop with a checksum, excluding compilation, startup and validation. C and Rust use O3. The extra Rust build enables overflow checks. Proverb dev uses Cranelift and release uses LLVM O3.

| Workload | C | Rust | Rust checked | Proverb dev | Proverb release |
|---|---:|---:|---:|---:|---:|
| Fibonacci | 10.42 | 20.02 | 29.70 | 145.72 | 28.65 |
| Ackermann | 2.62 | 4.27 | 5.91 | 41.26 | 6.12 |
| Collatz | 15.41 | 11.73 | 20.36 | 253.12 | 17.85 |

**Release arithmetic looks competitive with checked Rust on these three kernels.** The overflow policies and compilers differ. The sample says little about allocation, memory bandwidth, abstraction overhead or floating point. The optimized Collatz gap is informative for a different reason. Rust took 0.606 ms and Proverb 15.29 ms, but Rust memoizes and Proverb fuses odd and even steps. Implement the same scratch table, initialization policy and checked indexing on both sides. That will test the language and the backend together.

### Dev arithmetic still calls small wrappers

In the [Collatz loop](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/perf/runtime/collatz/idiomatic.prvb#L6-L32), the dev object’s loop function had four static call sites to two helpers, three additions and one multiplication, and an unsigned divide for the remainder. The release kernel used direct arithmetic and a bit test. The dev object had 32,121 text bytes and 224 text symbols versus 97 bytes and one symbol in release. These are whole relocatable objects. The symbol counts include code outside the loop.

I changed only x % 2 to x & 1 with explicit parentheses. On CPU 0, one warmup and five alternating batches of four calls each gave medians of 243 and 281 ms per dev call with overlapping ranges, and 17.752 and 17.751 ms in release. The checksum stayed 43,014,435. This experiment provides no reliable win from rewriting the source. Next isolate the helper calls with an actual lowered-IR change and check branch counts, code size and edit cost.

Port [#226’s small wrapper recognizer](https://github.com/nikhilgarg28/proverb/blob/b5b0fe7e3dd8950d9e12dfce788bbab303848431/compiler/crates/backend_cranelift/src/lower.rs#L18-L52) separately. Its wrapping rule will miss these overflowing operations, which produce both a value and a flag. Match the exact typed operation, operands and result shape. Preserve the flag, evaluation order and all visible effects. Compare an overflow case, a used flag, a discarded flag and a cold call. Test signed, unsigned and target-sized operands. Check the new object to ensure the optimization fired.

### Eliminate unnecessary array storage

This exported function uses an immutable uniform array. In the release object, the function reserves 0x1008 stack bytes and calls memset for 4,096 bytes before testing the index and loading the result. The [doubling copies](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/backend_llvm/src/lower.rs#L702-L719) already became memset. The remaining opportunity is to return the repeated value directly on an in-range access and eliminate the storage.

```
pub extern fn bench(i: u32) -> u32 {
    let a = [0u32; 1024];
    if i < 1024 { a[i as usize] } else { 42u32 }
}
fn main() -> u32 { bench(512u32) }
```

Do this only when initialization effects, address identity, moves and destruction are preserved. Treat [#226’s overwrite optimization](https://github.com/nikhilgarg28/proverb/blob/b5b0fe7e3dd8950d9e12dfce788bbab303848431/compiler/crates/backend_llvm/src/overwrite.rs#L145-L233) as a separate transformation. Prove every relevant write dominates any read of the old value on every path, accounting for aliases, early exits, partial coverage and destructors. A loop that writes one element per iteration may execute zero times. Keep missed opportunities visible in IR tests and check behavior against an unoptimized build.

Expand the benchmark suite in two tracks. Use matched implementations for code generation, including a generic fold, slice copy, checked indexing, tagged result loop and fixed buffer. Use the best expressible algorithm for the library track, including Vec growth, a parser, a text formatter and a map. Report allocation counts, copied bytes, code size, dev runtime and release runtime beside proof and compile cost. Keep #226’s workload additions independent of its optimizations.

## 7. Stage boundaries and integration order

Keep the portable, independently recheckable Core and the executable differential tests. The main engineering risk is multiple stages reconstructing the same semantic decision. Three Rust files alone contain 14,389 lines in [from_typed.rs](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed.rs), 12,517 in [types/check.rs](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/types/src/check.rs) and 7,873 in [chapter13/check.rs](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/core/src/chapter13/check.rs). Split them where an invariant becomes true and its consumer can depend on it. The generic dispatch defect gives a concrete first split.

| Producer | Product and boundary |
|---|---|
| Resolver and signature collection | Stable declaration identities, source map, visible candidate sets, target and imports. Include failed lookups in replay dependencies. |
| Type checker | Typed calls with chosen trait application, substitutions and remaining obligations. Separate member lookup from permission accounting. |
| Elaborator and proof search | Explicit evidence, case motives, places, cleanup edges and proof terms. Search proposes terms and records all reads. |
| Core | Check submitted evidence and terms independently. Return a checked program with evidence slots, assumption dependencies and remaining body status. |
| Erasure and layout | Consume those slots. Choose sharing or specialization, produce concrete layouts and explicit runtime operations. Validate layout compatibility before calls. |
| Code generation | Accept verified runtime IR and a checked target ABI. Compare optimized behavior with reference execution on small programs. |

Move the constructor for [Checked13](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/erase/src/chapter13/mod.rs#L66-L109) into the checking crate. Keep the fast check-and-fill pass for interactive use but make the result replayable without search. Have the checker return one evidence table for the eraser. The independent Lean implementation should validate the same specification from scratch. A model and a compiler can both faithfully implement a mistaken specification, so retain source examples with independent expected answers.

Reduce path-based coupling. [Model](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed.rs#L433-L439), [shared lifetime operations](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed.rs#L5639-L5642) and [pow2](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed.rs#L10430-L10444) are recognized or emitted by path. Establish a checked language-item registry with package authority, arity, modes, contracts and erasure behavior. Make an incompatible replacement std fail at registration. Represent [a where bound on an applied type](https://github.com/nikhilgarg28/proverb/blob/5cf62d1d5011905bcfc191e3926e213bebd91e8e/compiler/crates/elab/src/from_typed.rs#L1631-L1639) as an explicit obligation in the trait evidence system. This supports generic containers whose associated element or model carries a requirement.

**First integration.** Contain the P0, change the evidence rule in #318, and port #316’s laws on the repaired representation. Run the positives and the intended failures across all six combinations. Resolve the empty array lowering and the shared-array capability check. Keep design changes separate from model and build changes. Review the exact merged result of #314 and #315 before re-recording any fixture. On this main the litmus mark test already passes.

**Next integration.** Prefer #310 and [#311’s known-case search](https://github.com/nikhilgarg28/proverb/blob/0a532d0c6a5b32fa487b86ed20863aa8fa6d29c5/compiler/crates/elab/src/from_typed/search.rs#L4648-L4668) over speculative case splitting in #234, #237 and #238. Use a supplied dependent motive when cases genuinely need different result types. Split [#312’s conversion changes](https://github.com/nikhilgarg28/proverb/blob/49536a7fad5fd91c7168f5c41b86eb996cde9f37/compiler/crates/core/src/proof_kernel.rs#L1329-L1388) from the Truncate library instances. Test opacity, reducible projections, nested binders, differing arguments and negative conversions against Lean. A performance shortcut inside definitional equality changes the most consequential part of the proof checker if it accepts a new equality.

**Then require a complete client.** Port just the lending and storage pieces needed for the buffer. Run it across package boundaries in both profiles. Change a private literal, public contract, imported impl, proof-only lemma, discriminant and drop body. Compare its fresh and incremental value, termination status, event log, diagnostics and assumptions. Track cold build, unchanged request, leaf edit, proof edit, first result, full completion, peak memory, object bytes and cycles per element. Gate recomputation counts and correctness on ordinary CI. Use a fixed host with enough samples to track latency tails.

I would choose the following first targets as engineering goals. Require zero changed semantic products for whitespace alone after remapping, one changed export per affected target for an independent literal regardless of width, and no new proof search for unchanged obligations. Aim for under 100 ms median and 200 ms p95 to first result for the 10k leaf case on a pinned development machine. Set an independent budget for a widely consumed contract edit. The measurements above establish a baseline on this host only.

## 8. Reproduction and limits

The snapshot is [nikhilgarg28/proverb at 5cf62d1d5](https://github.com/nikhilgarg28/proverb/commit/5cf62d1d5011905bcfc191e3926e213bebd91e8e). I checked the remote main revision again during the review. The [81-PR register](pull-requests.md) lists the individual heads, scope and local Git merge simulations. 59 had conflicts against this main, including inherited changes. A clean merge simulation checks tree compatibility only. I did not build every PR, run a new Lean proof build, run all workspace tests or qualify other platforms.

Linux x86-64 on an AMD EPYC 9V74 with a four-CPU quota, Rust 1.100.1, GCC 14.2 and Proverb LLVM 19.1.7. Runtime measurements were pinned to CPU 0. Other builds and tests overlapped some timings on the shared host. These runs identify expensive stages and reproducible invalidation patterns. They cannot establish a general speed ranking against Rust, Go or C.

**322 tests passed, 0 failed and 0 ignored** across proverb-core and proverb-testkit in release mode, including litmus marks, native execution and thread determinism. Both driver builds completed. The default binary produced all 12 AOT samples in each of the six timed workloads, then the stock script attempted the unavailable --jitter option and exited with an error. The default mixed run stopped on the reuse assertion described above. The feature-enabled binary completed both modes, including the mixed verification runs. I used a separate checkout, made no changes to tracked files during the audit and posted no GitHub comments.

Run the following from the repository root with an appropriate LLVM 19 setup. Use distinct Cargo target directories so that the second build preserves the default binary. I varied the session workload with `--unchanged`, `--edit-signature` and `--edit-predicates`, and used 1,000 functions for `--fresh` and the mixed replay test.

```bash
base="$PWD/target/audit-default"
fast="$PWD/target/audit-jitter"
export PROVERB_SYSROOT="$PWD/target/audit-sysroot"
(cd compiler && cargo build --locked --release -p proverb-driver --target-dir "$base")
(cd compiler && cargo build --locked --release -p proverb-driver --features jitter --target-dir "$fast")
(cd compiler && cargo test --release --locked -j 2 -p proverb-core -p proverb-testkit --no-fail-fast --target-dir "$base")
PB="$base/release/proverb"
python3 perf/session.py "$fast/release/proverb" --functions 10000 --samples 12 --jobs 2
python3 perf/session.py "$fast/release/proverb" --functions 1000 --samples 15 --jobs 2 --edit-mixed --verify-incremental
python3 perf/runtime/run.py --proverb "$PB" --rounds 5 --seconds 0.06 --compiler-revision "$(git rev-parse HEAD)" --output "$base/runtime.json"
```
