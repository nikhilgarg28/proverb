# One Core translation for assignment to plain places

- **Kind:** decision
- **Status:** open
- **Blocks:** unique Core output for a source assignment to an initialized plain local or field
- **Rules:** `core.check.replace`, `core.check.assign`, `core.syntax.none`, `core.syntax.statements`, `elab.table`, `mach.assign`

## Question

Take an initialized, writable, plain `u32` field `pair.x` with no
dependencies, outstanding loan or accessor. The right operand has
already been evaluated. Which program should elaboration produce?

- [Chapter 14](../spec/14-elaboration.md#table-of-translations) says
  an initialized place uses `t := replace(&mut pair.x, 9)` followed by
  cleanup of `t`. This is legal even if the old value is plain.
- [Chapter 13](../spec/13-core.md) says, in `core.check.replace`,
  to use `:=` on the local or field path itself for a plain old value.
  But `core.check.assign` needs it moved out and `core.syntax.none`
  forbids assigning to an initialized place. A Copy field cannot be
  moved just to satisfy that premise.
- [The earlier audit](consistency-audit.md) found the missing
  `clear p` statement in CORE-7. [RFC 0114](../design/rfcs/0114-core-ends-no-opened-drop-type.md)
  confirms the omission. In [Lean](../lean/Proverb/CoreSpec/Rules.lean)
  a clearable writable place with discardable content becomes moved
  out. The [compiler](../compiler/crates/elab/src/from_typed.rs) uses
  this before initializing an ordinary open plain field. A part of a
  yielded place can instead use replacement to keep its parent whole.

This matters even when the two programs have identical observable
effects. The first writes the old value to a temporary by exchange.
The second makes the destination vacant before writing into it. They
are different Core outputs, even after renaming temporaries.

## Options

1. Specify the existing clear statement, its non-runtime effect, the
   places and obligations it allows, and the exact domain of
   `clear p; p := r` in the translation table. A held path that must
   stay whole needs a separate clause. Also account for an already
   open record whose remaining fields were saved before assignment.
2. Require replacement at every whole initialized plain place, updating
   the special case in chapter 13 and the affected lowerings. Still
   specify how to empty the shell of a partially moved record.
3. Define both legal forms and a canonicalization step before comparing
   Core programs. That step would need to justify when interleaving,
   variant knowledge, temporary names and the lifetime of a hole are
   immaterial.

All of these keep the [in-place operation](../design/decisions/core-in-place-replace.md)
and the accepted [install-before-drop order](../design/decisions/assignment-installs-then-drops.md).
[RFC 0082](../design/rfcs/0082-machine-model.md) supersedes the older
ordering in [RFC 0067](../design/rfcs/0067-replace-in-place.md).
This question is independent of [source index evaluation](indexed-assignment-evaluation-order.md).

## Log

### 2026-12-29, PRs #933 and #951

Revisited CORE-7 while composing the two chapters. The earlier finding
concerned an absent statement. The two prescriptions for the same
initialized field additionally affect uniqueness of generated code.
The question concerns lowering, not the result of executing Core
`replace`. No example or accepted rule changed.

[The two schemes](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/ReplaceForm.lean)
give different plans exactly on initialized plain local and field paths
after ordinary place admission. The [vacancy proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/ReplaceEmpty.lean)
inverts both assignment constructors, including logical initialization.
It shows that a direct write to the whole field of an already opened
pair cannot supply the empty destination premise.
