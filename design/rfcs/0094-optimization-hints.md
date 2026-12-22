# RFC 0094: Optimization hints for calls and function definitions

- **Status:** proposed
- **Issue:** issues/optimization-hints.md
- **Supersedes:** none

## Summary

```
use std::hint::likely;

#[attr(Inline { mode: Prefer })]
fn lookup(xs: &[u32; 4], i: usize) -> u32 {
    if likely(i < 4) { xs[i] } else { missing() }
}

#[attr(Cold)]
#[attr(Inline { mode: Never })]
#[attr(Optimize { goal: Size })]
fn missing() -> u32 { 0 }
```

The author expects valid indices, wants a small fallback and would prefer
to inline the lookup when profitable. The test still has to establish the
bound. An unexpected index still calls the fallback.

Accepting [chapter 94](../../spec/94-proposed-optimization-hints.md)
adds seven ordinary functions to `std::hint` and three entries to the
closed declaration attribute table. This preserves [D8](../decisions/std-items-marked-by-language-attribute.md)
and `mod.signature`. No existing decision is reversed. The examples
describe proposed source. This design change implements no hint.

## Motivation

A generator can unroll a loop or write independent accumulators. Rewriting
the loop cannot tell a compiler how often production requests miss a
lookup, whether a future access merits a prefetch or which function
boundaries matter for code size. Manual inlining also duplicates proof
work. Keep a helper's contract at the call site while allowing the
optimizer to remove the call after checking.

## Design

### The controls

```
use std::hint::{black_box, prefetch_read, prefetch_write, select, unpredictable};

#[attr(Inline { mode: Always })]
fn choose(c: bool, a: u32, b: u32) -> u32 {
    select(unpredictable(c), a, b)
}

fn sample(a: &u32, b: &mut u32, c: bool) {
    prefetch_read(&a);
    prefetch_write(&mut b);
    b = choose(black_box(c), a, b);
}
```

Choose evaluation and prediction independently.

| Expression | Evaluation | Prediction |
|---|---|---|
| `if unpredictable(c) { f() } else { g() }` | Only the chosen arm runs. | Hard to predict |
| `select(c, f(), g())` | Ordinary eager call | No preference |
| `select(unpredictable(c), a, b)` | Ordinary eager call | Hard to predict |
| `select(likely(c), a, b)` | Ordinary eager call | Usually true |

Use `unlikely(error)` to bias a condition toward false. An alternating
branch can be balanced and easy to predict. An unpredictable condition
supplies no numerical probability. A hint on a condition never permits
speculative evaluation of an observable effect in an untaken arm.

| Inline mode | Intent at a direct call |
|---|---|
| Absent | Leave the decision to the profile and optimizer. |
| `Prefer` | Raise the priority of an otherwise marginal candidate. The cost model still decides. |
| `Always` | Try even if the normal size threshold would reject the call. Recursion, missing bodies and incompatible targets can still prevent it. |
| `Never` | Ask the optimizer to preserve a boundary. Dead calls can still disappear. |

The three declaration attributes apply independently. For example,
`Cold` with `Always` describes a rare helper to inline into its callers.
Size applies to the definition. An inlined copy is optimized in its
caller's context. No inline mode promises a machine-code shape or makes
a debug build fail. No new keyword, loop directive or mandatory profile
is introduced.

### Library and proof boundary

Publish the following contracts on checked library bodies. The table
uses mathematical shorthand for equality of logical snapshots. Each
row specifies the full value result or frame needed by callers.

| Resolved std item | Proposed Lang identifier | Body and contract |
|---|---|---|
| `likely` | `hint.likely` | Return the input boolean unchanged. |
| `unlikely` | `hint.unlikely` | Return the input boolean unchanged. |
| `unpredictable` | `hint.unpredictable` | Return the input boolean unchanged. |
| `select` | `hint.select` | Return the first candidate if true, the second otherwise. |
| `black_box` | `hint.black_box` | Return the input unchanged. |
| `prefetch_read` | `hint.prefetch_read` | Empty body, ordinary shared loan. |
| `prefetch_write` | `hint.prefetch_write` | Empty body, `@(final!(x) === x)`. |

For example, the standard library definition for a prediction is

```
#[attr(Lang { item: "hint.likely" })]
pub fn likely(x: bool) -> (r: bool)
    gives(@(r === x))
{
    x
}
```

Reserve these identifiers for resolved standard library declarations.
They have checked bodies, unlike bodyless arithmetic intrinsics. Validate
unique identity, modes, bounds, signature, contract and canonical checked
body before attaching lowering information. Accept only the identity,
the conditional over the two parameters, or the empty body as appropriate,
with no extra effects. Validate at std build time. Reject a mismatched
marked definition, including an inverted conditional or a write in a
prefetch body. A user function with the same spelling has no special
meaning. No body replacement based on a string or a postcondition alone.

For a direct prediction, transport the ordinary true and false facts of
the evaluated argument through the checked boolean equality. Preserve the
snapshot at evaluation. For example, a test on an old index cannot justify
using a subsequently changed index. Keep the existing scoping rules for
named operands. No hint proves its argument true. A false prediction,
even one known statically, is valid. A black box is transparent to logical
checking even when it blocks constant propagation in generated code.

### Compiler and toolchain

1. Parse and format ordinary `#[attr(..)]` forms. Check the closed choices
   after configuration. Resolve the seven functions normally through std.
   Keep the semantic checker and interpreter able to run ordinary bodies.
2. Carry validated preferences keyed by definition and call identity into
   erasure as optional code generation information. Keep reference bodies
   available. Capture direct calls before ordinary inlining, dead-call
   elimination or constant folding can erase a prefetch or benchmark
   barrier. Preserve argument order, moves, checks, aborts and the
   distinction between a place and a temporary. Never reevaluate an
   address expression to emit a hint.
3. Drop metadata safely on paths that cannot carry it, including a raw
   core export without optional metadata. Never accept unvalidated
   metadata as authority to skip execution. Preserve behavior through
   eligible indirect calls, generic dictionaries and direct specializations.
4. Keep `check` independent of CPU support. Key generated artifacts by
   relevant preferences, target, profile, backend and lowering version.
   A changed preference invalidates affected code generation, including
   consumers of the changed inline decision. Track imported body hashes
   when actually inlining across modules. Never force source checking of
   a dependency body just to satisfy Always.
5. Use existing IR and object emission for inspection. In an optimization
   report distinguish a request, a backend mapping and an observed
   outcome. Emitting `inlinehint` alone cannot establish that a call
   disappeared. An unsupported preference is an optional remark, never
   a source error. No new CLI switch is required.

### Backend plan

| Request | LLVM release mapping | Portable fallback |
|---|---|---|
| likely / unlikely | `llvm.expect.i1` or branch weights on the consuming branch | Original boolean |
| unpredictable | `!unpredictable` on a consuming conditional branch or select | Original boolean |
| select | LLVM `select` where legal, otherwise equivalent control flow | Ordinary conditional on evaluated arguments |
| prefetch_read / write | `llvm.prefetch` on the actual storage address, read/write 0/1, locality 3, data cache 1 | Evaluate the place, omit the request |
| black_box | Target-supported opaque value barrier, preserving the exact input | Identity with barrier support reported as unavailable |
| Cold | `cold` | Ordinary definition |
| Inline Prefer / Always / Never | `inlinehint` / `alwaysinline` / `noinline` | Normal compilation |
| Optimize Size | `optsize` | Profile default |

Preserve a direct condition hint until the consuming operation is known.
For `select(unpredictable(c), a, b)`, attach metadata to the choice
between the already evaluated candidates. Plain `select` adds no metadata.
For `if unpredictable(c)`, annotate the branch while preserving conditional
execution. Carry hints per use so other uses of `c` remain unaffected.
When nested predictions disagree, prefer the outermost direct wrapper.
If the consumer disappears or no safe mapping exists, drop the preference.

Prefer measured branch profiles over conflicting predictions. Never use
`llvm.assume`, unreachable edges or alias promises for these requests.
A select may become a branch. Skip prefetch for zero-sized, split or
unaddressable places rather than manufacturing a physical address.
A write request does not generate a store.

For C11, guard compiler extensions such as `__builtin_expect`,
`__builtin_prefetch` and function attributes by compiler support. Use
already evaluated operands. Avoid C linkage changes from adding plain
`inline` or hard diagnostics from an impossible forced inline. Keep
published headers unchanged. Cranelift can use cold blocks and native
selection when available. Development builds may omit preferences.
Use conservative fallbacks on any unsupported target.

A benchmarking tool relying on black_box must confirm a barrier at the
actual optimized site or mark the measurement unsupported. Type support
alone cannot show whether the call survived indirect dispatch or metadata loss. An
identity fallback cannot substantiate a benchmark. A supported barrier
must consume the input and obscure the result from optimization without
reading padding or fabricating a value. Verify this on optimized output.
A memory clobber alone need not obscure an SSA constant. This is a
best-effort benchmark aid with no timing or security guarantee.

## Rules

| Rule | Examples |
|---|---|
| `hint.function` | `litmus/optimization-hints/function.accept.prvb`, `litmus/optimization-hints/function.reject.prvb` |
| `hint.condition` | `litmus/optimization-hints/condition.accept.prvb`, `litmus/optimization-hints/condition.reject.prvb`, `litmus/optimization-hints/pointer.reject.prvb`, `litmus/optimization-hints/composition.accept.prvb`, `litmus/optimization-hints/composition.reject.prvb` |
| `hint.value` | `litmus/optimization-hints/value.accept.prvb`, `litmus/optimization-hints/value.reject.prvb`, `litmus/optimization-hints/composition.accept.prvb`, `litmus/optimization-hints/composition.reject.prvb` |
| `hint.prefetch` | `litmus/optimization-hints/prefetch.accept.prvb`, `litmus/optimization-hints/prefetch.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | See chapter 94 for exact modes and bounds. Attributes stay out of function type equality, trait matching and ABI. |
| Contracts, logic and proofs | Preserve ordinary contracts and branch facts. Never discharge an obligation from a prediction. |
| Ownership and permissions | Copy bounds avoid dropping or duplicating linear candidates. Prefetch borrows a valid place with the written mode. |
| Erasure and runtime behavior | Ordinary bodies define behavior even with all backend preferences disabled. Preserve evaluation of both selection arguments. |
| Modules, compilation and caching | Signature-only checking remains sufficient. Track any extra optimizer dependencies separately. |
| C interoperability | No exported prototype, layout or calling convention changes. |
| Diagnostics | Use planned P0132 at resolution to reject malformed or repeated hint attributes at the offending token and identify the first conflicting occurrence. Reuse ordinary call and proof diagnostics. |
| Trust model and Lean model | No new axiom, trusted declaration or core reduction. Model direct condition propagation and test scalar behavior before optimizing. Backend correctness remains a compiler obligation. |

## Alternatives

A combined selection-and-prediction function cannot annotate a lazy
branch or express eager selection without a prediction. Two independent
functions also compose with existing likelihood preferences.

Pure source rewriting cannot communicate workload distributions. A hard
inlining requirement would depend on the backend and the availability of
other bodies. A generic user-controlled lowering attribute could bypass
checked effects. Restricting the mechanism to seven validated std items
keeps its audit surface small. Loop controls, Hot, explicit code alignment,
streaming stores and exact instruction requirements remain independent
future decisions.

## Prior art

[C++ likelihood attributes](https://eel.is/c++draft/dcl.attr.likelihood)
attach preferences to statements or labels. Boolean identities fit
Proverb's existing call syntax. [Rust code generation attributes](https://doc.rust-lang.org/reference/attributes/codegen.html)
distinguish three inline choices and cold functions.
[Rust hints](https://doc.rust-lang.org/std/hint/) include unpredictable
selection and a best-effort benchmark barrier. [LLVM's language reference](https://llvm.org/docs/LangRef.html)
defines the backend attributes, metadata and intrinsics used above.

## Unresolved questions

The [decision issue](../../issues/optimization-hints.md) asks whether to
adopt this advisory set as a unit. Recommend yes. No further semantic
choice is delegated to an implementation. Keep the proposal open
until the owner decides. After acceptance, use separate build changes in this order.

1. Exercise condition transport, eager selection and loan restoration in
   the reference model. Add negative cases for altered std bodies and
   stale facts. Drop one validation check deliberately and confirm its
   negative test fails.
2. Test parsing, formatting, conflicting modes, default method overrides,
   same-named user functions, renamed imports and signature-only clients.
   Verify hint-only edits invalidate relevant artifacts.
3. Compare Lean, C, Cranelift and LLVM at development and release settings,
   with preferences enabled and disabled. Include a wrongly predicted
   branch, a skipped abort in an untaken `if` arm,
   an abort in the unselected argument of `select`, a side effect computing a
   prefetch index and a zero-sized place. Require equal observable results.
4. Inspect preoptimization IR for all mappings, then optimized artifacts
   for representative supported targets. Test a recursive Always call,
   a missing external body and a benchmark that folds away when its
   barrier is removed. Record compile cost and runtime measurements
   separately. Timing alone cannot establish correct lowering.
