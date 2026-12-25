# Can types that contain each other have snapshots, and logic fns call each other?

**Question.** [RFC 0127](../../design/rfcs/0127-types-that-contain-each-other.md)
wants `Expr` and `Statement` to contain each other through `Box` and `Vec`, in the
form that [RFC 0108](../../design/rfcs/0108-recursive-types-in-proofs.md)
gives snapshots. Does Lean's kernel admit that? Can logic fns that call each
other be reduced to recursion on fuel, as one measured logic fn is today? What
does a large group cost?

**Tried** with Lean 4.36.0, `lean <file>`:

- `Group.lean` is admitted: a group of two enums with all the fields of `Box`
  and `Vec`, and a generic group. Two measured functions `f` and `g` are
  written as one recursion on fuel that gives a pair. Both have the equation
  that `unfold!` needs, from what the compiler proves of each body by congruence.
  No axiom is used. `even` and `odd` made this way compute. The sizes of a group
  need no axiom.
- `Refused.lean` has four groups that Lean refuses: different parameters,
  changed arguments, a member left of an arrow in the other, and a proof field
  about the other member.
- `kernel_time.py` writes a group of `n` enums, each held by others in a `Box`,
  an `Option<Box<_>>` and a `Vec`. Lean's kernel alone, one run each:

| Types written | Types in the block | Constructors in the block | Kernel |
|---|---|---|---|
| 1 | 13 | 18 | 22 ms |
| 3 | 39 | 54 | 181 ms |
| 5 | 65 | 90 | 696 ms |
| 7 | 91 | 126 | 1,336 ms |

- `rust-kernel-time.patch` adds a test to the Rust kernel and raises its limit on
  copies (`MAX_AUX`, 64). The Rust kernel takes one declared type, so the test uses
  one enum held in `n` different containers, each with two fields. Release build:

| Types in the block | Admission | One size, by the recursor |
|---|---|---|
| 75 | 0.4 ms | 1.4 ms |
| 261 | 1.5 ms | 5.0 ms |
| 781 | 6.4 ms | 20.5 ms |

**Answer.** Yes to both, with no assumption added. A type that others hold in all
three containers brings 13 types to the block: itself, 4 for `Box`, 1 for `Option`
and 7 for `Vec`. The Rust kernel admits a block for 60 such types in a few
milliseconds. A term that uses the recursor costs far more, so a `match` must
not use it. Lean's kernel is too slow for large groups.

All times are from a machine with 4 cores that was also running tests.
