# The basics in `foundation`

- **Kind:** decision
- **Status:** open
- **Blocks:** layer 1 of RFC 0082 (typed memory in `foundation`), and through it Corps, the Heap, `Box` and `Vec`
- **Rules:** `mod.foundation.basics`

## Question

Review the narrowed foundation move in RFC 0085. The
[typed claim work](typed-claim-interpretation.md) tracks the replacement
for the encoding proposal. The December 19 storage choices below are historical.

## Decided in the thread (2026-12-19)

- `foundation` is its own built-in crate, loaded before `std` (01:00Z, card).
- The basics move into `foundation`, and `std` re-exports them, as Rust's
  `core` and `std` do (02:25Z, card).
- Ghost records hold `Dyn` (02:27Z, card), one universe above the types it
  holds (02:42Z, card), with large types second-class (04:07Z, card).
  Superseded at 06:51Z (Q3).
- **Q3, decided 06:51Z.** The owner asked for full universe polymorphism
  or a trusted lemma instead. Ghost records hold `Val`, a small type, with
  the trusted lemma `Val::of_inj` restricted to storable types. The Heap
  keeps one stake type, so `Grant`, `Box` and `Vec` stay ordinary.

## Earlier questions (storage direction superseded)

- **Q1. Which basics move.** Decided 2026-12-19 19:24Z (owner, card):
  move the minimum now and more as needed: the marker classes, the logical
  basics with `Model`, `PartialEquiv`, `Equiv` and the tuple equivalence
  impls, `Option`, the permission types, `Ptr`, `size_of` and `align_of`.
  At 19:38Z (card) also `PartialEq` and `Eq` with their impls, because
  `Option`'s model equivalence needs `T: PartialEq`. The orders, operator
  traits, lifetimes and primitive inherent methods stay in `std`.
- **Q2. Spelling.** Recommended: `Val`, `Val::of(v)`, `Val::decode(d, v)`
  with the law `Val::decode_of`, the proved lemma `Val::of_inj`, and the classes `Plain` and `Store`. Alternatives: `Code`
  or `Univ` for `Val`, `Storable` for `Store`. `lean/Proverb/Dyn.lean`
  already has an interpreter type `Val`, and `GenericRunLitmus.lean` a
  trait `Val`; both are internal to the Lean tree and can be renamed.
  Blocks only naming.
- **Q4. How code meets `Store`.** Recommended (owner's direction,
  15:23Z: user code should almost never touch it): every runtime type is
  storable by construction. A runtime type's ghost fields are checked once
  at its declaration, and every runtime type parameter carries an implicit
  `Store(T)`, so generic code over `Box<T>` and `Vec<T>` writes nothing.
  Every model is plain, so ghost sets over models need nothing, and the
  one leftover case, a ghost set of snapshots over a parameter, gets its
  requirement inferred. Only Corp authors and `foundation`'s internals
  see the classes (owner, 15:30Z: regular authors should not think about
  `Plain`). Alternatives: a written bound, as `T: Copy`
  is; or `Store` implied on every type parameter, logical ones included,
  which would force `T: Plain` on logic code over sets. Blocks the build
  of the Heap's signatures.
- **Q5. Trait values.** A trait value type is a runtime type, so under Q4
  it must be storable. The first draft excluded it conservatively.
  Recommended: storable. A runtime trait value hides a runtime type, and
  the closed runtime types of a program can be enumerated by codes, so
  the model interprets a trait value as a pair of a code and a value of
  at most κ₁ elements, which is still at most κ₁. This needs the kernel's
  hypothesis on runtime parameters to say "a runtime type" (a closure fact
  per runtime type former), not only `Store`. Checked by the Lean spike
  `spikes/typed-storage/PreviousEncoding.lean` (PR 324): a trait value is a code
  with an encoding, and the encoding stays injective at every code,
  trait values nested at any depth included. Alternative: keep
  trait values unstorable, so a `Box<dyn ..>` cannot be on the heap.
  Blocks `Box<dyn ..>`.

## Log

### 2026-12-19
Written for the owner's decisions on the thread's cards (01:00Z to
04:07Z): the basics move into `foundation`, and ghost records hold `Dyn`,
one universe up, with large types second-class. RFC 0085 drafted.

Adversarial review in a fresh session (21 findings): Q3 added, the move
list closed under its dependencies, sizes defined structurally, runtime
types never large, `Dyn` placed in the kernel prelude, the litmus
examples corrected and extended.

Owner, 06:51Z: universe polymorphism or a trusted lemma instead of `Dyn`
one universe up. RFC 0085 rewritten to the trusted encoding: `Val`,
`Val::of_inj`, the classes `Plain` and `Store`, and the model that
justifies the lemma. Q3 decided, Q4 and Q5 added.

Second adversarial review (19 findings): storability became a kernel
predicate with trusted closure facts, since the kernel cannot run a
structural check on computed types; the classes are decided on normalized
types through a per-declaration summary; records hold snapshots plus
`copyable` and the Shares held, never permissions; Corp stakes must be
storable; the move list takes the primitive implementations of moved
traits; litmus corrected and extended.

Owner, 15:04Z, asked that `Val` not be user visible: `Val`, `Val::of` and
`Val::of_inj` are `pub(crate)` in `foundation`, `std` re-exports only
`Store` and `Plain`, no diagnostic names `Val`, and the litmus examples
reach `Val` through `Grant`'s snapshot.

Owner, 15:23Z: user code should almost never touch `Store` or `Plain`.
Q4 now recommends storability by construction (declaration check plus an
implicit hypothesis on runtime type parameters); Q5 recommends storable
trait values, to be checked in Lean.

Owner, 15:30Z: regular authors should not think about `Plain` either.
Every model is plain (`Model::M: Plain`), and a ghost set of snapshots over
a parameter gets an inferred requirement instead of a written bound.

Lean spike for Q5 (PR 324): storable trait values have a model.

Owner, 22:15Z (card): typed loads need a value read back from a `Val`, which
`choose` gives only as a proof-relevant witness. Decided: swap the trusted
`Val::of_inj` for `Val::decode(d, v)` and its law `Val::decode_of`;
injectivity is proved from them. Built in both kernels on PR 329.

### 2026-12-21

The owner directed the build to remove the proposed encoding and its
classes. PR 324 archives the old model and tests typed claims. PR 329
replaces the prelude changes with a typed write theorem. The discarded
proposal and its conditional examples are preserved in commit 99940ecd5.

Independent review found a missing dependency on `unreachable`, an
ambiguous move of whole modules and an implicit package cycle. The draft
now names the language items and the public edges and reserves the alias.
One implementation discrepancy remains for Q1 review. Commit 6e68d804d
in #336 moves logical arithmetic traits such as `Sum` and `Difference`
and also `Widen`. The proposed boundary keeps them in `std` pending an
explicit extension of Q1. The runtime operator traits stay in `std` in
either case. Resolve this before accepting the RFC or landing the stack.
