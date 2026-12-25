# When does every constant of a program have a value?

**Question.** In [RFC 0138](../../design/rfcs/0138-constants.md) a program can use a
constant at types that the source never writes, such as
`<Unit::Next::Next as Tr>::N`. If the rule `const.eval.order` accepted a constant
that is one more than itself, anything could be proved. Is it enough to look at
each implementation where it is declared, or must the arguments that the
program gives be followed?

**Tried** with Lean 4.36.0, `lean Values.lean`. The model has types with arguments,
one implementation for each constructor, associated types, and constants that
name constants of other types.

**Answer.** The arguments must be followed, and that is enough.

- `needed_have_values`: if everything that a program needs works out, there are
  values that satisfy all of its definitions at once. A proof about one constant, such as
  that it fits its type, may use the facts of the constants that it names, and
  the facts are then all true.
- `near_passes` and `far_has_no_values`: three implementations pass every check that
  leaves their parameters unknown, also of the types that they give, and
  still make `E<Unit>::N` one more than itself. The rule refuses the program that
  needs it (`far_is_refused`).
- `int_works` and `cipher_works`: an implementation that gives itself as its
  associated type is fine, and so is a constant that uses a wrapper of its own
  type. A check on declarations alone, without their arguments, would refuse
  both.

**Not in the model:** how the compiler finds what a program needs. The model takes
that set as given, with the condition that it holds whatever its members name. A size
of a type, a logic fn and a proof stand in it as one more constant each. Const arguments
and bounds are left out.
