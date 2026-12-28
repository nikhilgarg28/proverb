# RFC 0177: Cloning a Copy value preserves its snapshot

- **Status:** proposed
- **Issue:** issues/clone-copy-contract.md
- **Supersedes:** none

## Summary

The [owner chose](../decisions/clone-preserves-copy-snapshots.md) snapshot
equality for Copy clones. This proposal puts the conditional proof on
the existing method and exposes a logical proposition for membership in
the Copy class. It requires no new trait. Acceptance authorizes a checked
logical rule in Lean and Core and an update to the standard library.
There is no change to the guard syntax or evidence rules of RFC 0173.

## Motivation

A reading has a value and a tag. Its model retains only the value.
Under today's contract this body passes even for a Copy reading.

```proverb
fn clone(&self) -> (r: Self) gives(@(r === self)) {
    Reading { value: self.value, tag: 0 }
}
```

A caller that could copy the entire reading can lose the tag by calling
`clone`. The following client should check for any type with both bounds.

```proverb
fn copy_clone<T: Clone + Copy>(x: &T) -> (r: T)
    gives(@(snap!(r) === snap!(x)))
{
    x.clone()
}
```

With the pre-change compiler, `proverb elab` admitted the resetting
implementation using the old signature and rejected this client with
P0312. It also rejected a separate trait guarded by `Self: Copy` with
P0225. The proposed examples below are specification tests awaiting
implementation.

## Design

Import `std::marker::is_copy` in `std/clone.prvb`.

```proverb
pub trait Clone: Model {
    fn clone(&self) -> (r: Self)
        gives(@(r === self), @(is_copy<Self>() ==> snap!(r) === snap!(self)));
}
```

The two results describe the same call. A client with only a Clone
bound gets the implication along with the model equality. A Copy bound
supplies its premise. A known move-only implementation can prove the
implication by exclusion. A generic implementation with an unresolved
premise must still prove the implication. Checking it only for the
instantiations in the current program would let a downstream caller
break the guarantee.

Use ordinary proof checking for implication, with class evidence checked
by the kernel. A positive certificate names the type and a derivation of
its Copy judgment. A negative certificate must show a structural reason
no legal substitution can yield Copy. For example, a move-only nominal
head suffices, as does a required component known to be move-only.
Failure of search, ambiguity, cycles and resource limits yield neither
certificate. Respect type equalities and normalization of associated
types. An abstract projection can later resolve to a Copy type.

Allow no conversion of a logical premise to permission to duplicate a
runtime value. An implication proof may reason about snapshots under
its premise. Runtime operations in the implementation must type check
with the original bounds. The predicate describes the language class,
independently of the machine model's `foundation::typed::copyable`.
Snapshot equality compares logical snapshots. It says nothing about
padding bytes or where the result is stored.

The [proposed rules](../../spec/177-proposed-clone-copy-snapshots.md)
apply to both ordinary proof results and implicit ones, following
[RFC 0135](0135-contracts-as-parameters.md). Keep [full signature
restatement](../decisions/impls-restate-full-trait-signatures.md).
The library and downstream implementations must add the implication
even when its premise is impossible. Update `clone_from` to carry the
same fact about the destination after the call. Check old callers
that bind proof results explicitly for the extra result.

A generic Copy wrapper storing a `T` directly illustrates why logical
decomposition matters. When proving the wrapper's implication, its
premise implies the field's class proposition by RFC 0162. Applying
the implication returned by the field clone now establishes equality
of the field snapshots. Through `Ptr<T>` that inference would be invalid.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/gen-trait/clone-class-bound.accept.prvb`, `litmus/gen-trait/clone-wrapper.accept.prvb`, `litmus/gen-trait/clone-class-open.reject.prvb`, `litmus/gen-trait/clone-class-negative.reject.prvb` |
| `mod.std.builtin` | `litmus/gen-trait/clone-class-bound.accept.prvb`, `litmus/gen-trait/clone-class-open.reject.prvb` |
| `gen.std` | `litmus/gen-trait/clone-copy-bound.accept.prvb`, `litmus/gen-trait/clone-model-alone.reject.prvb`, `litmus/gen-trait/clone-tag.accept.prvb`, `litmus/gen-trait/clone-tag.reject.prvb` |
| `logic.class.copy` | `litmus/gen-trait/clone-wrapper.accept.prvb`, `litmus/gen-trait/clone-pointee.reject.prvb`, `litmus/gen-trait/clone-proof-only.reject.prvb`, `litmus/gen-trait/clone-class-bound.accept.prvb`, `litmus/gen-trait/clone-class-open.reject.prvb`, `litmus/gen-trait/clone-class-negative.reject.prvb`, `litmus/gen-trait/clone-move-only.accept.prvb` |
| `gen.std.clone.copy` | `litmus/gen-trait/clone-wrapper.accept.prvb`, `litmus/gen-trait/clone-tag.accept.prvb`, `litmus/gen-trait/clone-tag.reject.prvb`, `litmus/gen-trait/clone-move-only.accept.prvb`, `litmus/gen-trait/clone-copy-bound.accept.prvb`, `litmus/gen-trait/clone-model-alone.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Resolve the public built-in by identity. No automatic Clone implementation or implication between bounds. |
| Contracts, logic and proofs | Model identity remains unconditional. The second proof is an ordinary implication. A model can forget the tag even when it has exact equivalence. |
| Ownership and permissions | All existing move and borrow checks still apply. A shared Ref clone retains its handle and lifetime. Reading still needs Alive. |
| Erasure and runtime behavior | Erase both proofs. Dispatch, calling convention and number of calls remain unchanged. |
| Modules, compilation and caching | Invalidate dependent facts when class declarations, field requirements or associated equalities change. Recheck imported implementations against the new signature and reject stale proof artifacts. |
| C interoperability | No new runtime data or C operation. |
| Diagnostics | Report a failed snapshot proof at the return with the active Copy premise. A missing result on an old implementation is a signature mismatch. |
| Trust model and Lean model | Check class certificates and substitution stability in Lean before Core. Add no axiom, trusted function or unchecked frontend answer. |

## Alternatives

* Keeping model equality alone admits the tag counterexample. Requiring
  snapshot equality everywhere would constrain representation choices
  for owning containers.
* RFC 0173 currently reduces class requirements of ordinary implementations
  when checking coverage. It could reuse that machinery to handle a
  direct `Self: Copy` guard by restricting a generic head to exactly its
  Copy cases. For example, this would let the owner of a trait require
  a second implementation for `Wrap<T>` whenever `T: Copy`. The extra
  implementation still needs
  evidence connecting its law to the result of this particular call.
  [Explicit use](../decisions/explicit-whenever-use.md) also leaves
  `T: Clone + Copy` without that trait. A stronger second method would
  leave the original method unconstrained.
* New guarded result syntax could confine class reasoning to results.
  It would need a counterpart for explicit proof results and rules
  for their arity and use. The proposed implication has a fixed arity.
* Special treatment for Clone would require a compiler-recognized method
  and a hidden proof contract. The logical predicate is usable by
  ordinary generic wrappers too.

## Prior art

[Rust's Clone documentation](https://doc.rust-lang.org/std/clone/trait.Clone.html#how-can-i-implement-clone)
describes copying as the expected behavior of a Copy clone. Here the
postcondition is checked for each implementation and available in proofs.

## Unresolved questions

The [decision issue](../../issues/clone-copy-contract.md) asks how to
express the chosen guarantee. Recommend the logical predicate above.
After acceptance, first check the class rules and their behavior under
substitution in Lean, including adversarial Core inputs. Then implement
resolution and proof checking, migrate std and the examples together,
and run the paired programs, stored-library checks at both widths and
public clients across backends. Include a rejected use of a forged class
fact and an incremental edit that changes a move-only type to Copy.
No implementation or trust change is part of this proposal.
