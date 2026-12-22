# RFC 0094: Optimization hints on declarations and branches

- **Status:** proposed
- **Issue:** issues/optimization-hints.md
- **Supersedes:** none

## Summary

```
#[hint(inline(prefer))]
fn lookup(xs: &[u32; 4], i: usize) -> u32 {
    #[hint(likely)]
    if i < 4 { xs[i] } else { missing() }
}

#[hint(cold)]
#[hint(inline(never))]
#[hint(optimize(size))]
fn missing() -> u32 { 0 }
```

The bound follows from the test. The prediction changes neither the
proof nor the fallback. Removing every valid directive leaves the same
program behavior.

Accepting [chapter 94](../../spec/94-proposed-optimization-hints.md)
authorizes one new directive and three ordinary functions in `std::hint`.
This extends the closed directive list in `syntax.attr` consistently with
[D8](../decisions/std-items-marked-by-language-attribute.md). User metadata
inside `attr` gains no new placement or optimizer authority. No existing
decision is reversed. This PR proposes design and paper examples only.

## Motivation

A generator can expand a loop by hand. It cannot express which production
inputs are rare through an equivalent rewrite. A caller can also benefit
from knowing a helper's inline preference while checking the call against
the same contract. Carry these preferences through the existing compiler
stages with the construct each describes.

## Design

### Placement and meaning

```
fn classify(x: Option<u32>) -> u32 {
    #[hint(unpredictable)]
    match x {
        #[hint(likely)]
        Some(n) if n > 0 => n,
        Some(_) => 1,
        #[hint(unlikely)]
        None => 0,
    }
}
```

The first arm is expected to win often across all calls. This gives no separate
probability for seeing Some or for passing its guard. Even a skewed
distribution can be hard to predict. Preserve source order.

| Target | Exact payload choices | What they describe |
|---|---|---|
| Runtime function or method declaration with a body | `cold`, `inline(prefer)`, `inline(always)`, `inline(never)`, `optimize(size)` | Call frequency, inline policy and code size |
| `if`, `if let`, `while`, `while let` | `likely`, `unlikely`, `unpredictable` | The whole test whenever reached |
| `match` | `unpredictable` | Difficulty predicting dispatch |
| Match arm | `likely`, `unlikely` | Relative frequency of taking this arm |

Write one `#[hint(payload)]` per preference. Check syntax and placement
even under inactive cfg_attr. Count duplicates after configuration. Permit one per category on a function and one per branch
or arm. The nested arm and enclosing match are distinct targets.
Use lowercase literal tokens. Reject other placements, duplicate modes
and unknown spellings. The directive never wraps a boolean expression.
Extend `syntax.expr.if` to allow a directive between else and a nested
if. A directive between else and a bare block stays invalid.
The [placement rules](../../spec/94-proposed-optimization-hints.md#placement)
also cover tail expressions, nested tests and unsupported targets.

Inline prefer biases the normal cost model. Always requests inlining
above the usual size threshold when legal and available. Never requests
an out-of-line boundary. Explicit inline policy wins over incidental
size and cold preferences. Recursion, an unavailable body or target
constraints may prevent inlining. A dead call can still disappear.
No backend must diagnose a missed preference.

### Conditional evaluation

```
fn choose(c: bool, x: u32, y: u32) -> u32 {
    let a = x.wrapping_add(1);
    let b = y.wrapping_add(2);
    #[hint(unpredictable)]
    if c { a } else { b }
}
```

Compute both candidates first when eager evaluation matters. Moving the
expressions inside the arms preserves conditional evaluation instead.
There is no separate select operation. The optimizer may choose a branch,
conditional move or select when it preserves effects and failure behavior.
An unpredictable test implies no numerical probability or timing guarantee.

### One pipeline

```
syntax → typed declarations and expressions → checked Core
       → erased runtime IR → shared preparation → backend
```

Every stage receives one self-contained program. No parallel metadata
stream or later join by source location is required. The following Rust
shapes illustrate ownership and leave concrete storage open.

```rust
struct FnDecl {
    sig: FnSig,
    codegen: CodegenAttrs,
}

struct CodegenAttrs {
    inline: Inline,             // Default, Prefer, Always, Never
    cold: bool,
    size: bool,
    lowering: Option<Lowering>, // validated std operations only
}

enum Prediction { Default, Likely, Unlikely, Unpredictable }
enum ArmWeight { Default, Likely, Unlikely }
```

1. **Syntax and resolution.** Parse the closed hint grammar on eligible
   targets. Retain spans for diagnostics. Resolve payloads as directive
   choices. Format them on the target in source order. Keep imports and
   user-defined attribute lookup independent.
2. **Typed IR.** Store function preferences on the declaration via
   `FnAttrs`. Attach predictions to typed tests and dispatch nodes and
   weights to arms. The checker sees the original condition, including
   its named facts and short-circuit evaluation.
3. **Core.** Wrap the signature in the function declaration carried by
   `Program.fns`. Leave `FnSig` and `Program.bodies` free of function
   preferences. Carry branch decorations on the corresponding control
   nodes and alternatives. They introduce no term or primitive. Check
   and interpret the semantic projection. The Lean reader and Core
   serializer must tolerate absent decorations and preserve or explicitly
   project them at interchange boundaries. Omitted fields mean default.
4. **Erasure.** Copy declaration preferences onto the runtime function
   header for each concrete instance, shared implementation and imported
   declaration. Follow the selected implementation for overrides.
   Generated glue, adapters and thunks start with defaults. Preserve
   predictions on runtime `If` and dispatches on `Case`, `CasePlace`,
   `CaseMove` and `CaseShared`, with weights on their corresponding
   alternatives. Ordinary calls retain their existing callee IDs.
5. **Shared preparation.** Carry these fields through verification,
   localization, unit packing and unpacking. A direct call consults
   its imported callee declaration. Backends consume preferences before
   optimizations erase the relevant calls or branches. Ignore missing
   preferences, including on indirect calls without a known target.

### Transforming control flow

For a loop annotate the continuation decision at each test, never an
unconditional backedge. Inverting a test swaps likely and unlikely.
For a boolean match lowered to `If`, map weights by true and false
variant, independently of source order. Retain dispatch unpredictability
separately from any arm weights where both are supported. If a backend
can only express one, prefer explicit arm ordering over unpredictability.

A compound test such as `a && b` may expand into multiple branches.
A guarded or overlapping pattern may also expand into a decision tree.
Transfer a weight only where the generated edge represents the source
outcome. Drop ambiguous preferences. Never bias every component test,
duplicate a guard, speculate a checked access or reorder first-match
semantics. Preserve actual profile data over conflicting estimates.

### Compilation units and caching

Keep semantic signature equality and proof dependencies independent of
preferences. Include relevant callee declaration preferences in the
caller unit's code generation fingerprint. A change from prefer to never
can invalidate an optimized caller even with an unchanged function body.
Refresh imported declaration data as well as the callee's own artifact.
An arm-only change affects its containing implementation and any consumer
of that implementation. When inlining across units, track the consumed
body revision as an additional codegen dependency. Signature-only
checking under `mod.signature` never requires that body. No hint changes
linkage, visibility, type compatibility or a symbol's ABI.

### Library operations and backend mapping

```
use std::hint::{black_box, prefetch_read, prefetch_write};

fn sample(x: &u32, y: &mut u32) {
    prefetch_read(&x);
    prefetch_write(&mut y);
    y = black_box(x);
}
```

Use the existing std-only Lang mechanism with three new identifiers `hint.black_box`,
`hint.prefetch_read` and `hint.prefetch_write`. Check ordinary reference
bodies and public contracts as specified in chapter 94. Validate resolved
std identity, modes, bounds, contract, signature and canonical body before
enabling replacements. Require identity for black_box and empty bodies
for prefetch. Reject a marked body with extra effects. Never trust a
serialized lowering tag alone. Revalidate it against the definition or
use the ordinary call. No user directive can request a replacement.

| Request | LLVM mapping | Fallback |
|---|---|---|
| likely, unlikely, arm ranks | Relative branch weights on corresponding branch or switch successors, including a slot for the default | Ordinary control flow |
| unpredictable | `!unpredictable` on a compatible branch, switch or select | No prediction |
| inline modes | `inlinehint`, `alwaysinline`, `noinline` | Profile defaults |
| cold, optimize(size) | `cold`, `optsize` | Ordinary definition |
| read/write prefetch | `llvm.prefetch` on actual storage, read/write 0/1, locality 3, data cache 1 | Evaluate the place once and omit the request |
| black_box | Target-supported opaque value barrier | Identity with barrier support reported as unavailable |

Never use `llvm.assume` or unreachable edges for a preference. Skip
prefetch for split, zero-sized or unaddressable places while preserving
all argument checks. A write request generates no store. Guard C11
extensions by compiler support and avoid changes to C inline linkage
or published headers. Cranelift can use cold blocks where available.
Unsupported profiles may ignore preferences. A benchmark relying on
black_box must verify the barrier at the actual site or flag the result
as unsupported. A memory clobber alone need not obscure a constant.

## Rules

| Rule | Examples |
|---|---|
| `hint.function` | `litmus-packages/optimization-hints/inline.accept.json`, `litmus-packages/optimization-hints/inline.reject.json`, `litmus-packages/optimization-hints/unknown.reject.json` |
| `hint.condition` | `litmus-packages/optimization-hints/nested.accept.json`, `litmus-packages/optimization-hints/bounds.accept.json`, `litmus-packages/optimization-hints/bounds.reject.json`, `litmus-packages/optimization-hints/loop.accept.json`, `litmus-packages/optimization-hints/operand.reject.json`, `litmus-packages/optimization-hints/conflict.reject.json`, `litmus-packages/optimization-hints/function.reject.json` |
| `hint.match` | `litmus-packages/optimization-hints/arms.accept.json`, `litmus-packages/optimization-hints/arms.reject.json`, `litmus-packages/optimization-hints/whole.reject.json` |
| `hint.value` | `litmus/optimization-hints/value.accept.prvb`, `litmus/optimization-hints/value.reject.prvb` |
| `hint.prefetch` | `litmus/optimization-hints/prefetch.accept.prvb`, `litmus/optimization-hints/prefetch.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Preferences accompany declarations and stay outside semantic signature equality. |
| Contracts, logic and proofs | Original tests supply all facts. Prediction discharges no obligation. |
| Ownership and permissions | Branches preserve moves and loans. Prefetch requires a valid written mode. |
| Erasure and runtime behavior | Removing directives preserves evaluation, aborts and results. |
| Modules, compilation and caching | Reuse proofs and refresh affected caller machine code as described above. |
| C interoperability | No new layout, prototype or calling convention. |
| Diagnostics | Planned P0132 points to invalid placement or payload and labels the first occurrence of a duplicate. |
| Trust model and Lean model | No new assumption or kernel operation. Check decorated and undecorated programs against the same semantic projection. |

## Alternatives

Boolean wrapper calls complicate fact propagation and cannot directly
mark a match arm. A cold-path call leaves predecessor choice ambiguous.
Adding branch placement to extensible `attr` would require defining the
scope of user metadata there. A separate metadata table would need to
stay synchronized with every remapped identity. Loop scheduling, streaming
stores and mandatory instruction selection remain outside this RFC.

## Prior art

[C++ likelihood attributes](https://eel.is/c++draft/dcl.attr.likelihood)
can mark statements and labels. [Rust function preferences](https://doc.rust-lang.org/reference/attributes/codegen.html)
distinguish three inline modes and cold functions. The
[LLVM language reference](https://llvm.org/docs/LangRef.html) describes
the separate frequency and unpredictability metadata.

## Unresolved questions

The [decision issue](../../issues/optimization-hints.md) asks whether
to adopt the full placement table and advisory rules. Recommend yes.
After acceptance, implement in separate build changes.

1. Update the reference model and serialization tests. Strip decorations
   and compare semantic checking and execution. Reject forged lowering
   identities even when their function names match.
2. Update grammar, formatter and planned diagnostics. Exercise directive
   placement, duplicate categories, nested branches, guards and wrong
   predictions. Check the nested else-if spelling and both sides of the placement table.
3. Round-trip units and toggle only the inline mode. Confirm affected
   callers regenerate while proof results remain reusable. Test imported
   declarations, overrides, specialization and missing bodies.
4. Compare C, Cranelift and LLVM against Lean with hints enabled and
   disabled. Check IR for inverted branches, boolean matches, default
   switch edges and ambiguous decision trees. Verify an untaken abort
   stays untaken. Inspect benchmark barriers and measure compile costs.

These are planned implementation checks. Design fixtures do not establish
compiler support or performance.
