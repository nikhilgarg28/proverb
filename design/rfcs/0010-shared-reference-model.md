# RFC 0010: Shared reference models

- **Status:** accepted
- **Issue:** issues/shared-ref-model.md
- **Supersedes:** none

## Summary

Give a shared reference the logical model of its referent when the reference
is made. This makes the specified contract of `Ref::get` meaningful.

## Motivation

A caller that lends `n` and reads it with `r.get()` can prove the result
equals `n` in logic. A generic helper can describe its result using the
model of its `Ref<k, T>` argument.

## Design

```proverb
let n = 42u32;
using r = n.lend();
let value = r.get();
prove(value === n);
```

A `Ref<k, T>` holds a model of type `ModelOf<T>` fixed at its creation.
The model comes from the exact held place. Copying the reference preserves
it, even when copies pass through generic functions or aggregates. Read
guarantees that the model of the returned place or Copy value agrees with
that model. A first-class projection takes the model of its subplace.

The reference's snapshot retains its own representation and source
visibility. Its model is available in logic without opening the referent.
The matching capability is still required to read storage. An equality
between models provides no equality of addresses or keys and cannot
produce a capability.

## Rules

| Rule | Examples |
|---|---|
| `life.shared-model` | `litmus/life-lend/captured-model.accept.prvb`, `litmus/life-lend/captured-model.reject.prvb` |
| `life.alive-explicit` | `litmus/life-lend/captured-model.accept.prvb`, `litmus/life-lend/captured-model.reject.prvb` |
| `life.rules` | `litmus/life-lend/captured-model.accept.prvb`, `litmus/life-lend/captured-model.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `ModelOf<Ref<k, T>>` is `ModelOf<T>`. |
| Contracts, logic and proofs | The existing `gives(@(x === self))` states equality of models. |
| Ownership and permissions | Logical capture does not access the storage or create a capability. Every physical read requires `&Alive(k)`. |
| Erasure and runtime behavior | Capturing a model adds no runtime storage, copying of the referent, or search. |
| Modules, compilation and caching | Checked signatures retain the model and the declaration identity. |
| C interoperability | No new C representation or interface. |
| Diagnostics | Incompatible claims about results use the normal proof obligation. |
| Trust model and Lean model | The existing Lend held, Project and Read rules must agree on the exact held place and its model. Checked library wrappers may use those contracts. |

## Alternatives

Keep the structural pointer model and require a separate logical observation
of the referent. That gives callers a separate vocabulary for identity and
contents, but changes the intended `get` contract and needs a new contract
operation. The captured model implements the existing equality directly.

## Prior art

The existing Proverb model mechanism allows a type to present the logical
value that its interface describes. This RFC uses that distinction between
snapshot and model for shared references.

## Unresolved questions

The [first-class projection interface](https://github.com/nikhilgarg28/proverb/blob/d95b373/issues/shared-ref-projection-api.md)
is independent. The examples in this design PR are specification cases.
Implementation needs a model and compiler that check the captured value and
the mismatched loan, and a runtime check that the capture erases.
