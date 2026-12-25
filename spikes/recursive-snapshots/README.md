# Can Lean's kernel hold the snapshot of a type that contains itself?

**Question.** [RFC 0108](../../design/rfcs/0108-recursive-types-in-proofs.md)
wants `struct Node { value: u32, next: Option<Box<Node>> }` to have a
snapshot. Which form of a box's snapshot lets Lean 4 admit it as an inductive
type?

**Tried** with Lean 4.36.0, `lean <file>`:

- `Nominal.lean` is admitted. Each runtime struct has one inductive type over
  its type parameters and their layouts. A pointer's type has no parameter,
  and a layout is computed from the fields first. A list, a two-child tree, a
  tree through a vector, a generic list and a scope that refers to its parent
  all work, generic lemmas about `Box<T>` apply to `Box<Node>` with no
  conversion, and a recursive sum has its equation with no axioms.
- `Refused.lean` has eight recursive types that Lean refuses, each with its
  reason: today's nested pairs, a pointer or a layout stated by the snapshot
  type, an index that a part has a proof about, a proof field about two
  elements, an array as it is written today, a function from the element, and
  a proof about the length of a list of elements.

**Answer.** Yes, if snapshots become named inductive types, and pointers and
layouts stop mentioning the snapshot type of what they are about.

The structs copy the fields of `std::boxed` and `std::vec` in PR #463 by
hand. `Spent` and `Receipt` leave out permissions they hold, which do not
mention the element. The Rust kernel has not been tried.

## Why a layout cannot be read from a snapshot

A union and an enum with the same variants have the same snapshot type today,
so their sizes are provably equal. They are not equal at run time:

```proverb
use foundation::mem::layout_size;
use std::mem::size_of;

union U { A, B(u32) }
enum E { A, B(u32) }

fn main() -> u32 {
    let same: @(layout_size<U>() === layout_size<E>()) = _;
    let u = size_of<U>();
    let e = size_of<E>();
    if u == e { 1 } else { let bad: @(u === e) = _; 2 }
}
```

The compiler of PR #463 at f3a52f892 accepts this, and the program returns 2:
it proves `u === e` in the branch where they were compared and differ.
