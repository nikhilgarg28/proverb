# Does every constant of a checked program have a value?

**Question.** In [RFC 0138](../../design/rfcs/0138-constants.md) a generic
implementation is checked once, with its parameters unknown. The program can then
use its constants at types that the source never writes, such as
`<Unit::Next::Next as Tr>::N`. Is the check of `const.eval.order`, made where each
implementation is declared, enough to give every such constant a value? If it is
not, `N` could be one more than itself, and anything could be proved.

**Tried** with Lean 4.36.0, `lean Values.lean`. The model has types with arguments,
one implementation for each constructor, associated types that the trait bounds
by itself, and constants that name constants of other types. It has no axioms of
its own.

**Answer.** Yes, if the check follows the associated types to the end.

- `all_good`: if every implementation passes its check, every constant of every
  type can be worked out.
- `has_values`: so there are values that satisfy all the definitions at once,
  whatever the unknown types are. What is proved from the definitions is true
  of these values.
- `near_passes` and `far_has_no_values`: it is not enough to check an
  implementation and the types that it gives itself. Three implementations pass
  that check and still make `E<Unit>::N` one more than itself. The whole check
  refuses them (`far_is_refused`).
- `int_passes` and `cipher_works`: an implementation that names itself as its
  associated type passes, and so does a constant that uses a wrapper of its own
  type. A check on declarations alone, without their arguments, would refuse
  both.

**Not in the model:**

- An operation that fails. A constant with parameters is proved not to fail, and
  that proof may use logic fns. The second half of `const.eval.order` is about
  these, and is the rule that logic fns have today.
- Bounds in a `where` clause. An implementation is taken to apply to every
  argument.
- Const arguments, and an array length in a type.
