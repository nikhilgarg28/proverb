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

## Constants of traits in the core

**Question.** [RFC 0210](../../design/rfcs/0210-constants-in-the-core.md) hands a trait's constants to
generic code with the evidence for a bound. When can each of them be worked out? `lean Implementations.lean`.

**Answer.** When no initializer reads through an associated type, and no implementation is built from itself
through what its trait requires.

- `all_work`: then every constant of every evidence can be worked out.
- `loop_fails`: three implementations without any associated type, where one is built from itself to meet a
  supertrait. Every bound is small enough, and each constant is fine where it is declared, but at one type `K` is `!K`.

The model takes evidence to be a finite tree, as `core.check.impl.founded.limit` asks, and leaves out the evidence that comes with an
associated type, since `const.impl.projected` keeps initializers from reading it.

## Constants as arguments of types, and groups of logic fns

**Question.** [RFC 0213](../../design/rfcs/0213-lengths-from-constants.md) accepts `[u8; C::BLOCK]` if the core follows
what a program names and finds no circle. `Values.lean` leaves out two cases: an argument that is itself a constant, and
logic fns that call themselves. Does the argument still hold? `lean Groups.lean`.

**Answer.** Yes, for both.

- `needed_have_values`: things come in groups, and a group has a solution of its own, as the kernel has checked for logic
  fns that call each other. If the walk finds no circle between groups, there are values that satisfy every definition at once.
- `have_values_with_arguments`: the walk reads `Buf<C::BLOCK>` with the compiler's table of values. If the kernel works
  out each entry from the definitions and the entries below it, then every definition holds with each argument at the value that its
  constant really has. So a wrong entry can't make two types the same.

The model needs every constant in an argument to be in the table (`known`). An instance whose constant is not there has to be refused.

## What the models leave out

**Not in the model:** how the compiler finds what a program needs. The model takes
that set as given, with the condition that it holds whatever its members name. A size
of a type, a logic fn and a proof stand in it as one more constant each. Bounds
are left out.
