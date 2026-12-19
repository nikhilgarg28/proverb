# The basics in `foundation`, and one value type for memory

- **Kind:** decision
- **Status:** open
- **Blocks:** layer 1 of RFC 0082 (typed memory in `foundation`), and through it Corps, the Heap, `Box` and `Vec`
- **Rules:** `mod.foundation.basics`, `logic.val`, `logic.store`

## Question

Accept [RFC 0085](../design/rfcs/0085-foundation-basics.md): the basics that
`foundation` needs move from `std` into it, and `std` re-exports them;
memory's ghost records hold `Val`, one small logical type, with one trusted
lemma that its encoding is injective at each storable type.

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

## Open

- **Q1. Which basics move.** Recommended: the owner's list (the marker
  classes, `Option`, the logical basics), plus what that list's own
  declarations need: `Model` and `False`; the comparison traits, which
  `Option`'s implementations use; references (`foundation::lifetime`),
  which every `&self` needs; `Asset`; `Ptr`, `size_of` and `align_of`,
  which RFC 0082's `via` and typed memory need; and the implementations and
  language items that come with them (RFC 0085's table). RFC 0082 already
  places `Charter` and `Share` in `foundation`. Alternative: move only the
  owner's list, and implement the comparison traits for `Option` in `std`,
  which owns those traits, so the orphan rule allows it. That leaves
  `foundation` unable to compare two `Option`s or take `&self`, so its own
  code could not be written. Blocks the move.
- **Q2. Spelling.** Recommended: `Val`, `Val::of(v)`, the lemma
  `Val::of_inj`, and the classes `Plain` and `Store`. Alternatives: `Code`
  or `Univ` for `Val`, `Storable` for `Store`. `lean/Proverb/Dyn.lean`
  already has an interpreter type `Val`, and `GenericRunLitmus.lean` a
  trait `Val`; both are internal to the Lean tree and can be renamed.
  Blocks only naming.
- **Q4. How code meets `Store`.** Recommended: written as a bound where
  it is needed, as `T: Copy` is (`Grant<T: Store, ..>`, `Box<T: Store>`,
  and code generic over them). Alternative: implied on every type
  parameter, as Rust's `Sized` is, with an opt-out. The implied form makes
  `Option<Set<T>>` need `T: Plain` everywhere a set is used, because
  `Store` does not hold for functions over type parameters. Blocks the
  build of the Heap's signatures.
- **Q5. Trait values.** A trait value type is neither plain nor storable
  for now, so a `Box<dyn ..>`-like value cannot be stored. The exclusion
  is conservative. The kernel's trait-value type is opaque, with no
  eliminator (`core.any.kernel`), so it may well be modeled as small or
  plain, but that needs checking against how its methods see the hidden
  value. Recommended: leave it out of phase 1 and decide with RFC 0082's
  later phases. Blocks nothing in phase 1.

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
