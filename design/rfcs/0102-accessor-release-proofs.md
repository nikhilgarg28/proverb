# RFC 0102: Explicit proofs at accessor release

- **Status:** accepted
- **Issue:** issues/accessor-release-evidence.md
- **Supersedes:** none

## Summary

An accessor may attach a proof closure to a returned place. It binds
the snapshots that will be left by the borrower. This lets a library
prove a release guarantee from its own definitions. D36 still keeps
library lemmas out of search.

## Motivation

Returning `s[i]` leaves the borrower free to write any value. The
author of the accessor must prove what happens to the entire slice.
A proof about the entry value cannot establish that guarantee.

## Design

```
logic fn refl<X: Logical + Copy>(x: X) -> @(x === x) { _ }

fn pass<T>(s: &mut T) -> (r: &mut T)
    gives(@(snap!(final!(s)) === snap!(final!(r))))
{
    s # (|x: Snap<T>| refl(x))
}
```

The closure is applied to the arbitrary snapshot used to restore the
loan. Substituting a saved entry snapshot for `x` in `refl(x)` fails.
Each mutable result contributes one binder in result order. Shared
components contribute none. The closure binds its own names, leaving
result and guarantee names scoped to the signature as before.

For element indexing, the release contract of `IndexMut` requires
validity and equality at every other formerly valid index. A single
call suffices. The separate method taking a second index is removed.
Overlapping ranges require a different contract.

## Rules

| Rule | Examples |
|---|---|
| `fn.contract.release` | `litmus/fn-accessor/release-proof.accept.prvb`, `litmus/fn-accessor/release-proof.reject.prvb` |
| `ops.index` | `litmus/ops-index/index-mut-frame.accept.prvb`, `litmus/ops-index/index-mut-frame.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A generic caller can use the two preservation guarantees with the element indexing bound alone. |
| Contracts, logic and proofs | A typed proof closure in a return entry receives future snapshots. |
| Ownership and permissions | All borrows, holds and restorations follow the existing accessor rules. |
| Erasure and runtime behavior | The proof is erased. No closure is allocated. |
| Modules, compilation and caching | Library proofs are ordinary explicit dependencies. |
| C interoperability | No ABI change. |
| Diagnostics | An entry-only proof of a future equality fails at the return. |
| Trust model and Lean model | The filled term is checked by the existing return rule. No axiom or trusted declaration is added. |

## Alternatives

Calling std from search would make the compiler depend on particular
library declarations. Maintaining read lemmas in Core duplicates proofs
expressible in std. A separate preservation trait forces algorithms to
choose a different method before the write.

## Prior art

The [Rust IndexMut trait](https://doc.rust-lang.org/std/ops/trait.IndexMut.html)
returns a place. Proverb also checks restoration of its parent.

## Unresolved questions

None for element indexing or the proof binder. Verification covers a
stale proof, crossed mutable results, the slice write laws and parity
with Rust. Range indexing remains outside the element contract.
