# Can types that contain each other have snapshots, and logic fns call each other?

**Question.** [RFC 0127](../../design/rfcs/0127-types-that-contain-each-other.md)
wants `Expr` and `Stmt` to contain each other through `Box` and `Vec`, in the
form that [RFC 0108](../../design/rfcs/0108-recursive-types-in-proofs.md)
gives snapshots. Does Lean's kernel admit that? Can logic fns that call each
other be reduced to recursion on fuel, as one measured logic fn is today? What
does a large group cost?

**Tried** with Lean 4.36.0, `lean <file>`:

- `Group.lean` is admitted: a group of two enums with all the fields of `Box`
  and `Vec`, and a generic group. Two measured functions `f` and `g` are
  written as one recursion on fuel that gives a pair. Both have the equation
  that `unfold!` needs. The proof uses function extensionality
  (`Quot.sound`), which today's single equation avoids by congruence.
  `even` and `odd` made this way compute. The sizes of a group need no axiom.
- `Refused.lean` has four groups that Lean refuses: different parameters,
  changed arguments, a member left of an arrow in the other, and a proof field
  about the other member.
- `kernel_time.py` writes a group of `n` enums, each with a `Box`, an
  `Option<Box<_>>` and a `Vec` of others. Lean's kernel alone, on a busy
  machine with 4 cores, one run each:

| Types written | Types in the block | Constructors in the block | Kernel |
|---|---|---|---|
| 1 | 13 | 18 | 17 ms |
| 5 | 37 | 54 | 174 ms |
| 10 | 74 | 108 | 780 ms |

**Answer.** Yes to both, with nothing new to trust. The cost is in the block:
each type that is held through `Box` and `Vec` adds the snapshot types inside
them, and Lean's time grows with about the square of the block's size.
The Rust kernel makes a recursor's type only when it is asked for, and was not
timed. It allows 64 added types in a block today (`MAX_AUX`), which ten such
types pass.
