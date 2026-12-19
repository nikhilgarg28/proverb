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

- **Q1. Which basics move.** Recommended: those the owner named (marker
  classes, `Option`, the logical basics), plus the comparison traits, which
  `Option`'s implementations need, and
  `Charter`, `Asset` and `Share`, which RFC 0082's Corps are built on.
  Alternative: move only what was named, and implement the comparison
  traits for `Option` in `std`, which owns the traits, so
  `mod.coherence.orphan` allows it. Then `foundation` cannot compare two
  `Option`s, and a later need there would move the traits after all.
  Blocks the move.
- **Q2. Spelling of `Dyn`'s operations.** Recommended: `Dyn::of(v)` and
  the lemma `Dyn::of_inj`. Alternative: `Dyn::new` and `Dyn::new_inj`.
  Blocks only naming.

## Log

### 2026-12-19
Written for the owner's decisions on the thread's cards (01:00Z to
04:07Z): the basics move into `foundation`, and ghost records hold `Dyn`,
one universe up, with large types second-class. RFC 0085 drafted.
