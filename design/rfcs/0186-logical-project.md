# RFC 0186: One checked view for a logical value

- **Status:** proposed
- **Issue:** issues/logical-project.md
- **Supersedes:** none

## Summary

A library defines `Project::projection` and proves it injective. Allow
one implicit call when ordinary logical arguments or receiver operations
need the target. The existing snapshot ownership and coherence rules
continue to apply. No other conversion follows the inserted call.

## Motivation

A bounded list has data and a certificate. Counting the elements should
take `bounded.len()`. An ordinary generic identity function should
still return the bounded list. Callers can separately request a bound
about `bounded.projection()`. The two guarantees serve different purposes.

## Design

```proverb-loose
use std::logical::{List, Project};

logic fn count<X: Project<Target = List<Nat>>>(x: X) -> Nat {
    x.len()
}

logic fn at(xs: List<Nat>, i: Nat, h: @(i < xs.len())) -> Nat {
    xs[i]
}

logic fn read<X: Project<Target = List<Nat>>>(x: X, i: Nat, h: @(i < x.len())) -> Nat {
    at(x, i, h)
}

logic fn recover<X: Project>(a: X, b: X, h: @(a.projection() === b.projection())) -> @(a === b) {
    X::injective(a, b, h)
}
```

[The proposed rules](../../spec/186-proposed-logical-project.md) identify
the trait by library identity. In `count` the bound supplies one target
for receiver lookup. In `read` the first argument of `at` requires a list.
The bound on the index refers to that very list in both signatures. There is no speculative selection based on a missing type.
A library can supply alternative views with ordinary named functions.
The implication from equal inputs to equal views follows by congruence.
The reverse direction is checked once in each implementation, using
strict equality even when `==` ignores part of a value.

A projection need not be onto. A bounded list accepts only certain
lengths. A reversed list is an injective view too. It is the library's
responsibility to choose the intended ordering and document extra laws.
No per-call proof of the implementation law is inserted. A client that
needs it calls the named theorem. The examples do not depend on any
new automatic equality proof.

## Rules

| Rule | Examples |
|---|---|
| `logic.project` | `litmus/logical-project/law.accept.prvb`, `litmus/logical-project/lost-tag.reject.prvb` |
| `logic.project.use` | `litmus/logical-project/one.accept.prvb`, `litmus/logical-project/two.reject.prvb`, `litmus/logical-project/index.accept.prvb`, `litmus/logical-project/index.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Keep `gen.impl.coherence`, `mod.method.outside` and `mod.method.clash`. No search for a chain of conversions. |
| Contracts, logic and proofs | The inserted call is the standard member and counts for `logic.fn.total`. It preserves opacity and never discharges a bound on indexing. |
| Ownership and permissions | No new implementation on a closed snapshot (`types.logical.snapshot.closed`). Only logical code can insert the call. |
| Erasure and runtime behavior | The method and evidence erase. Runtime indexing and borrowing are unaffected. |
| Modules, compilation and caching | Index implementations by the trait and source head. Track the chosen implementation, member signature and associated target. Invalidate a missing selection when a relevant head is added. Record the choice in typed output and replay it on edits. |
| C interoperability | No ABI change. |
| Diagnostics | Keep the ordinary error on failure and show the inserted view if it introduced an obligation. |
| Trust model and Lean model | Ordinary calls, trait dictionaries and equality. No new axiom or kernel rule. |

## Alternatives

Restricting the operation to compiler-owned wrappers avoids a library
interface but excludes sorted and bounded user types. An unrestricted
conversion trait can discard facts and offers many targets. A chain
would make a cycle such as `A → B → A` relevant to termination.
Requiring an inverse rules out genuine refinements. Explicit-only views
work today at the cost of repeating the same call at each operation.

## Prior art

[Lean coercions](https://lean-lang.org/doc/reference/latest/Coercions/)
include dependent coercions and chains. [Rust's Deref](https://doc.rust-lang.org/std/ops/trait.Deref.html)
influences method lookup. This proposal uses a single logical edge,
without implicit borrowing or transitive closure.

## Unresolved questions

[The decision issue](../../issues/logical-project.md) asks whether to
enable one implicit view. Keep snapshot-specific integration in the
slice RFC. Test a shadow trait, direct method precedence, unchanged
identity calls, a two-edge failure, a cycle, changed target invalidation
and rejected evidence before enabling the rule. The implicit examples
are proposed outcomes.
