# 166. Proposed: exact types (RFC 0166)

These rules are from [RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md),
which is proposed. None is implemented yet. Once they are built, the `mach.*` rules move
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
| A value, a length among them | The values are equal (`===`) |
| The proposition of a proof type `@P` | The propositions are equal (`===`) |
| A proof | Always |

No two other types have exact types that are provably equal. The arguments of a built-in
form are its parts: of a tuple type its parts, of an array type the element type and the
length, of a function pointer type the parameters with their modes and the result, of a
trait value type its bounds, binders and body. Each part of a tuple after an earlier one
counts as a function of the earlier one's value, whether or not it names it. A closure's
type has as arguments the type parameters and logical values that its body, its captures
and its parameters mention, and no others of the function that it is in.

A type parameter, an associated type of one and a type that a trait value hides each have
an exact type that is not known. An associated type that a bound fixes has the exact type
of what it is fixed to. A type made of these has one computed from theirs.

r[mach.type.records]
A type *names records* if a value among its arguments, at any depth, is of a type that is
not ordinary ([logic.level](159-proposed-type-levels.md)), or a tuple type in it has a
part of such a type before its last. A value whose type is not known to be ordinary counts,
such as `x: S` for a parameter `S` that takes types of any level. A type that is an
argument does not count by itself, whatever its level, and neither do the fields of a
type:

| Type | Names records |
|---|---|
| `Holding<HeapStake, Heap, x>` | Yes, `x` holds them |
| `Option<Holding<HeapStake, Heap, x>>` | Yes |
| `HeapStake`, and `Tag<HeapStake>` for `struct Tag<S: Charter> { .. }` | No |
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
the captured variable. Two places take such a type:

- a type parameter of a struct, enum, union or declared proposition, so
  `Option<Holding<HeapStake, Heap, x>>` is a type,
- `Self` of a trait that gives no member a default body, so `Fungible` is implemented for
  every `Holding<S, K, x>`.

They do not if the declaration uses the parameter, or the trait uses `Self`, where such a
type is rejected. What counts as a use is as in
[logic.level.param](159-proposed-type-levels.md): all of the declaration but the bodies of
functions, and declarations that use each other are decided together. So `Grant<T, a, f>`
takes no `T` that names records, because it mentions `rec_of<T>`. Inside a declaration, a
parameter that may name records counts as one that does.

r[core.type.logical]
A type of the logic that is part of a type of values that run (an argument of a
declaration, a part of a tuple, an element of an array, a parameter or the result of a
function pointer, a part of a trait value type) keeps the form that the type checker has:
`Snap T`, `ModelOf T`, `N<T..>(t..)`, a function type, a tuple, `@P`, a type parameter or
an associated type. The core computes from the form which type it is to proofs. Two of them
are equal when their forms have equal parts after these steps, which are the type
checker's ([types.logical](02-types.md)):

| Form | Is |
|---|---|
| `Snap A` and `ModelOf A`, for a type `A` of the logic | `A` |
| `Snap usize`, `Snap isize` | `Snap` of the integer type of the target's width |
| `ModelOf T`, for a primitive type, a pointer, a tuple, an array or a slice | Its structural model type, made of the models of its parts |
| `ModelOf S<..>`, for a type that implements `Model` | The `M` of that implementation |

`ModelOf S<..>` of any other struct or enum is a form of its own. So on a 64-bit target
`ModelOf<Wrap<usize>>` and `ModelOf<Wrap<u64>>` are one type to proofs and two arguments,
and the evidence for a bound on such an argument is checked against its form. The type of a
logical value itself, as in `v: ModelOf<T>`, is compared as the type it is to proofs.

r[core.type.exact]
The core defines one inductive type for exact types, of `Type 1`: a name, one exact type
applied to another, a value of any type of `Type 0`, and a function from the values of any
type of `Type 0` to exact types. It computes the exact type of a type from the type. The
name of a declaration is its full path, with the crate, and no two declarations have one
name.

A type parameter that [mach.type.arg] keeps from naming records brings the exact types of
`a`, of `Snap a` and of `ModelOf a` as logical variables, next to those of
[core.check.trait](13-core.md), and so does an associated type of one. For a parameter that
takes types of the logic the three are one. A use puts in the exact types of its argument
`T`, of `Snap T` and of `ModelOf T`, each in the form of [core.type.logical], and is
rejected if `T` names records. A declaration takes only those that it mentions.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text until the build
PR that changes each.

| Rule | Revision |
|---|---|
| `core.syntax.types` | `A`, the types of the logic, also has the form `ModelOf T`. |
| `core.check.trait` | A type parameter also brings the variables of `core.type.exact`. |
| `core.check.evidence` | Evidence for a bound on a type of the logic is checked against its form (`core.type.logical`). |
