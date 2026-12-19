# The basics in `foundation`, and large logical types

- **Kind:** decision
- **Status:** open
- **Blocks:** layer 1 of RFC 0082 (typed memory in `foundation`), and through it Corps, the Heap, `Box` and `Vec`
- **Rules:** `mod.foundation.basics`, `logic.large`, `logic.dyn`, `logic.large.generic`

## Question

Accept [RFC 0085](../design/rfcs/0085-foundation-basics.md): the basics that
`foundation` needs move from `std` into it, and `std` re-exports them;
logical types are small or large, with `Dyn`, a type paired with a value,
the one built-in large type; large types are never generic arguments.

## Decided in the thread (2026-12-19)

- `foundation` is its own built-in crate, loaded before `std` (01:00Z, card).
- The basics move into `foundation`, and `std` re-exports them, as Rust's
  `core` and `std` do (02:25Z, card).
- Ghost records hold `Dyn` (02:27Z, card), one universe above the types it
  holds (02:42Z, card), with large types second-class (04:07Z, card).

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
- **Q2. Spelling of `Dyn`'s operations.** Recommended: `Dyn::of(v)` and
  the lemma `Dyn::of_inj`. Alternative: `Dyn::new` and `Dyn::new_inj`.
  Blocks only naming.

- **Q3. How the Heap keeps its stakes small.** RFC 0082's `Corp` has one
  stake type. The Heap's stake must record each cell's value of any type,
  so it holds `Dyn`, which makes it large. Then `Share<HeapStake, ..>`,
  `Grant`, `Box` and `Vec` cannot be declared. Recommended: a Corp's Shares
  come in one charter per value type (`CellStake<T>`), so every charter and
  `Grant` stay small, and a retype is an exchange between two charters.
  This is spiked in the Lean model first, then RFC 0082's `corp.trait` is
  amended. Its cost beyond the Lean spike: associated types take no type
  parameters (`gen.assoc`), so the stake family is spelled as a trait
  generic over the value type (`impl<T> CorpAt<T> for Heap { type Stake =
  CellStake<T>; }`), and a Corp's books quantify over every value type, a
  proposition over types that the logic must allow. Alternatives: a trusted injective encoding into one small value
  type, which needs no universe work but trusts one lemma; or rethinking
  whether ghost records hold permissions at all, as Iris keeps them out of
  the heap. Blocks RFC 0082's Heap and every step after it. Asked on a card
  2026-12-19.

## Log

### 2026-12-19
Written for the owner's decisions on the thread's cards (01:00Z to
04:07Z): the basics move into `foundation`, and ghost records hold `Dyn`,
one universe up, with large types second-class. RFC 0085 drafted.

Adversarial review in a fresh session (21 findings): Q3 added, the move
list closed under its dependencies, sizes defined structurally, runtime
types never large, `Dyn` placed in the kernel prelude, the litmus
examples corrected and extended.
