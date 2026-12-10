# 53. Proposed: amendments to trait values (RFC 0053)

**Every revision in this chapter is proposed by
[RFC 0053](../design/rfcs/0053-trait-values-amendment.md). None is accepted
and none is implemented.** If the RFC is accepted, each revision replaces
the text of its rule in [chapter 23](23-trait-values.md), and this chapter
is removed. Until then chapter 23 is the accepted text.

## Revisions to chapter 23

**`gen.any.layout`** becomes:

> The body holds no bound type name inline, after each associated type that
> the bound fixes by an equality is replaced by its definition. "Holds
> inline" is the relation of the finite-types rule (`types.decl.finite`,
> RFC 0045): a type holds itself inline; a tuple, an array and a slice hold
> their parts inline; a struct, enum or union `S<A..>` holds inline the
> arguments for the parameters that the declaration `S` holds inline, which
> are computed to a fixed point over the declarations; `Ptr<T>`, function
> types and logical fields hold nothing inline; an associated type holds
> every part of its arguments inline. A trait value type holds inline what
> its body holds inline. The size, alignment and drop of a type depend only
> on the types it holds inline; a change to the language that made them
> depend on anything else would have to revise this rule. Proofs,
> permissions and logical values never count. A hidden type is sized. A
> trait value type whose body does not meet this is rejected.

**`gen.any.layout.marker`** is removed.

**`gen.any.prebuilt`** is renamed `gen.any.closed`, the class `Prebuilt` is
renamed `Closed` wherever chapter 23 writes it, and the rule becomes:

> An *open name* is a type variable, a const parameter or a logical
> variable, other than a parameter whose bound includes `Closed` and a
> logical result that its function declares `Closed`. So a `using` key, a
> type or logical value introduced by a destructure, a parameter of a
> closure, a named logical result of a call, a name bound by a pattern or
> by matching a proof, a parameter of an enclosing function, implementation
> or trait, and the `Self` of a trait are open names. `Self` in an
> implementation stands for the implementing type. A named constant is not
> a variable.
>
> A type or a logical term *mentions* a name that occurs in it after type
> aliases are expanded and each associated type whose definition is known
> is replaced by it; no rewrite is applied first. A logical variable bound
> to a term mentions what the term mentions. A closure type mentions what
> its captures' types and its body mention. A type or logical value is
> *closed* when it mentions no open name.
>
> `Closed` is the class of closed types and closed values. The bound of a
> type parameter, a const parameter or a logical parameter may include it,
> and it is checked where the declaration is instantiated: the argument is
> closed. A function may declare a named logical result `Closed`; each
> value it returns for that result is then closed, and a trusted declaration
> that says so is trusted for it. The own parameters of a trait's method
> are not bounded `Closed`.
>
> Each type witness `C` given to a constructor is exactly a type introduced
> by a destructure, or mentions no open name that is a type variable or a
> const parameter. `Pair<T>` for a destructured `T` is not a witness, and
> neither is a `move` closure that captures a value of such a type.

**`gen.any.construct`** gains, after "each type witness must satisfy its
bound where the constructor is written":

> A witness that is exactly a type introduced by a destructure satisfies a
> trait of the bound only when that trait is a trait of the bound it was
> destructured with, or a supertrait of one.

**`gen.any.keys`** becomes:

> Every open logical name (`gen.any.prebuilt`) that a type witness mentions
> must be mentioned by the trait value type being constructed, for example
> through an associated-type equality such as `Needs = Alive(k)`. When a
> type witness is exactly a type introduced by a destructure, the open
> names it stands for are instead those of the trait value type it came
> from, so hiding it again is allowed while the names it may carry stay
> visible. The witness of a logical binder is exactly a logical value
> introduced by a destructure, which likewise stands for the open names of
> the trait value type it came from, or a closed logical value.

**`gen.any.held`**: the sentence "`gen.any.layout`, `gen.any.prebuilt` and
`gen.any.compile` do not apply: it has no runtime representation" becomes:

> `gen.any.layout` and `gen.any.compile` do not apply: it has no runtime
> representation. `gen.any.prebuilt` applies: what a logical trait value
> may hide is what a trait value may hide.

**`gen.any.compile`** becomes:

> A trait value is represented by the erased value of its body and, for
> each type binder and each trait of its bound, the address of the witness's
> member table for that trait. From a member table the tables of the
> trait's supertraits and of the bounds on its associated types are
> reachable, and from the trait value the type record of each witness is
> reachable. The layout is otherwise implementation-defined. A destructure
> is compiled once: in its scope a hidden type is compiled as a type
> parameter of a shared body is
> ([elab.dictionary](17-generic-declarations.md)), with its tables and record
> read from the trait value. Drop glue for a trait value passes them to the
> drop glue of its body. Every table and record a trait value refers to is
> a static. A generic declaration is compiled once for each list of
> arguments of its parameters whose bound includes `Closed`, in every
> build profile; those arguments are closed. Code whose type arguments
> mention a type introduced by a destructure is shared in those arguments,
> in every build profile.
