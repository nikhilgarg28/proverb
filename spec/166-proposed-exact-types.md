# 166. Proposed: exact types (RFC 0166)

These rules are from [RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md),
which the owner accepted on 2026-12-26. None is implemented yet. Once they are built, the `mach.*` rules move
to chapter 82 and the `core.*` rules to chapter 13.

r[mach.type]
The *exact type* of a type `T` of values that run is a logical value that says which type
`T` is, with all its arguments, those that only proofs use included. The record of a
stored value holds the exact type of the type it was stored with
([mach.model](82-proposed-machine-model.md)), and `foundation::typed::copyable<T>()` is a
function of `T`'s. The exact type is erased. No program and no proof can write it.

The exact types of two types are equal when both are the same built-in form or the same
declaration, with equal arguments:

| Argument | Equal when |
|---|---|
| A type, of values that run or of the logic ([core.type.logical]) | The exact types are equal |
| A value, a length among them | The values are equal (`===`). In a tuple type they can be functions, as below |
| The proposition of a proof type `@P` | The propositions are equal (`===`) |
| A proof | Always |

What tells two built-in forms apart is part of the form or an argument:

| Form | Part of the form | Arguments |
|---|---|---|
| A primitive type | Its kind and width, `usize` and `isize` apart from the others | None |
| `Ptr T`, `static T`, `[T]`, `str`, `!` | Which it is | `T` |
| `[T; n]` | | `T` and `n` |
| A tuple type | How many parts, and which earlier parts each part names | The parts |
| `fn(..) -> R needs(..) gives(..)` | Whether it is `extern`, the mode of each parameter and entry, and which are entries | Their types |
| `Any<\|S: I, ..\| T>` | Its shape, the constant of [core.any.kernel](25-core-trait-values.md) | What that rule abstracts |
| A type of the logic | Its form after the steps of [core.type.logical] | Its parts |

A part of a tuple type names an earlier part if it mentions its value other than in a proof
that is an argument of a declaration. A part that is a proof itself is never named. A value
among the arguments inside a part, or a proposition there, counts as a function of the
parts before it that are named. Everything else counts as it is, so
`(v: Void, u32)` and `(v: Void, u64)` differ although `Void` has no value. What a part
names goes by the type before anything is put in for a logical parameter:
`(n: Nat, Right<Nat, {f(n)}>)` still names `n` where `f` is `|x| 3`. It is not one
argument with `(Nat, Right<Nat, 3>)`, though a value of either can be used as the other.

A closure's type has as arguments all type parameters, for types of values that run, of
the function that it is in. Of that function's types and values of the logic it has only
those that the closure's body, captures or parameters mention, or a bound of a parameter
that it has.

No two other types have exact types that are provably equal.

A type parameter, an associated type of one and a type that a trait value hides each have
an exact type that is not known. An associated type that a bound fixes has the exact type
of what it is fixed to. A type made of these has one computed from theirs, and putting
types in for the parameters gives the exact type of the result.

r[mach.type.records]
A type *names records* if a value among its arguments, at any depth, is of a type that is
not ordinary ([logic.level](05-logic.md#levels-of-types)), or if a part of a tuple type in it
names an earlier part of such a type. A part also counts as one that does if it has in it
an associated type of a type parameter at the value of an earlier part, because it isn't
known yet what the part names. A value whose type is not known to be ordinary counts,
such as `x: S` for a parameter `S` that takes types of any level. A type that is an
argument does not count by itself, whatever its level, and neither do the fields of a
type:

| Type | Names records |
|---|---|
| `Holding<HeapStake, Heap, x>` | Yes, `x` holds them |
| `Option<Holding<HeapStake, Heap, x>>` | Yes |
| `HeapStake`, and `Tag<HeapStake>` for `struct Tag<S: Charter> { .. }` | No |
| `(HeapStake, u32)` | No |
| `(s: HeapStake, @(s === x))` | Yes, the second part names `s` |
| `(k: S::Key, S::Inside<{k}>)` for a parameter `S: Scope` | Yes, and not once `S` is known |
| `Grant<T, a, f>`, whose only field is a `Holding` as above | No, `a` and `f` are ordinary |
| `(u32, @(x === y))` for two stakes `x` and `y` | No, the argument is a proposition |

A type that names records has no exact type. Every other type has one.

r[mach.type.arg]
None of these types names records:

- a type given for a type parameter of a function, a logic fn, a trait or an
  implementation, whichever levels the parameter takes,
- the type that an implementation gives for an associated type,
- the type of a static, and a type that a trait value hides.

Otherwise the program is rejected with P0336 at that type; at a closure the error names
the value that holds records. Two places take such a type:

- a type parameter of a struct, enum, union or declared proposition, so
  `Option<Holding<HeapStake, Heap, x>>` is a type,
- `Self` of a trait that gives no member a default body, so `Fungible` is implemented for
  every `Holding<S, K, x>`.

They do not if the declaration uses the parameter, or the trait uses `Self`, where such a
type is rejected. What counts as a use is as in
[logic.level.param](05-logic.md#levels-of-types): all of the declaration but the bodies of
functions, and declarations that use each other are decided together. So `Grant<T, a, f>`
takes no `T` that names records, because it mentions `rec_of<T>`. Inside a declaration, a
parameter that may name records counts as one that does.

The type of a value among the arguments of a type in one of the first three places is a
place where only an ordinary type is taken, in the sense of
[logic.level.param](05-logic.md#levels-of-types). So in
`fn keep<A: Logical + Copy, v: A>(r: Right<A, v>) -> Box<Right<A, v>, Malloc>` the parameter
`A` takes ordinary types. Without such a use in its signature the function takes any `A`, and
storing `r` in its body is rejected.

r[core.type.logical]
A type of the logic that is part of a type of values that run (an argument of a
declaration, a part of a tuple, an element of an array, a parameter or the result of a
function pointer, a part of a trait value type) keeps the form that the type checker has:
a built-in type of the logic, `Snap T`, `ModelOf T`, `N<T..>(t..)`, a function type, a
tuple, `@P`, a type parameter or an associated type. The core computes from the form which
type it is to proofs. Two of them are equal when their forms have equal parts after these
steps, which are the type checker's:

| Form | Is |
|---|---|
| `Snap A` and `ModelOf A`, where `A` is a built-in type of the logic, a function type, `@P`, `bool`, `Snap T`, `ModelOf T`, a struct or enum declared `Logical`, or a type parameter or associated type whose bounds give `Logical` | `A` |
| `Snap usize`, `Snap isize` | `Snap` of the integer type of the target's width |
| `ModelOf T` for an integer type or `char` | `Nat` or `Int` |
| `ModelOf (Ptr T)` | `Ptr T` |
| `ModelOf` of a tuple type, of `[T; n]` or of `[T]` | The tuple type of the parts' models, `List<ModelOf T>` |
| `ModelOf S<..>`, for a type that implements `Model` | The `M` of that implementation |

Every other `Snap T` and `ModelOf T` is a form of its own: `Snap` of a tuple, of a runtime
struct or enum or of a type parameter, `ModelOf` of a runtime struct or enum, of a float,
of `str`, of a function pointer. So on a 64-bit target `ModelOf<Wrap<usize>>` and
`ModelOf<Wrap<u64>>` are one type to proofs and two arguments, and so are `(Nat, Nat)` and
`Snap<(Nat, Nat)>`. The evidence for a bound on such an argument is checked against its
form. The type of a logical value itself, as in `v: ModelOf<T>`, is compared as the type it
is to proofs.

r[core.type.exact]
The core defines one inductive type for exact types, of `Type 1`: a name, one exact type
applied to another, and a value of any type of `Type 0`, given as a function of the named
parts of the tuple types around it (of `()` where there are none). It computes the exact
type of a type from the type. The name of a declaration is its full path, with the crate,
and no two declarations have one name. As parts of another type, two types are equal to
the core only if their exact types are, where they have one, and otherwise if they agree
in what [mach.type] compares.

A type parameter that [mach.type.arg] keeps from naming records brings the exact types of
`a`, of `Snap a`, of `ModelOf a` and of `a` as an argument of a type of the logic, as in
`List<a>`, as logical variables, next to those of [core.check.trait](13-core.md), and so
does an associated type of one. For an associated type with logical parameters each is a
function of them. All are functions of the type that holds the named parts of the tuple
types around a use. For a parameter that takes types of the logic the four are one. A use
puts in the exact types of its argument `T`, of `Snap T`, of `ModelOf T` and of `T` as an
argument of a type of the logic, the last three in the form of [core.type.logical], and is
rejected if `T` names records. A declaration takes only those that it mentions.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text until the build
PR that changes each.

| Rule | Revision |
|---|---|
| `core.syntax.types` | `A`, the types of the logic, also has the form `ModelOf T`. A function pointer type says which of its last parameters and results are entries of its contract. |
| `core.check.trait` | A type parameter also brings the variables of `core.type.exact`. |
| `core.check.evidence` | Evidence for a bound on a type of the logic is checked against its form (`core.type.logical`). |
