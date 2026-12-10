# 53. Proposed: amendments to trait values (RFC 0053)

**Every revision in this chapter is proposed by
[RFC 0053](../design/rfcs/0053-trait-values-amendment.md). None is accepted
and none is implemented.** If the RFC is accepted, each revision replaces
the text of its rule in [chapter 23](23-trait-values.md), and this chapter
is removed. Until then chapter 23 is the accepted text.

## Revisions to chapter 23

**`gen.any.layout`** becomes:

> The body holds no bound type name inline. A type holds itself inline; a
> tuple and an array hold their parts inline; a struct, enum or union
> `S<A..>` holds inline the arguments for the parameters that the
> declaration `S` holds inline, which are computed to a fixed point over
> the declarations as the finite-types rule does; `Ptr<T>`, function types
> and logical fields hold nothing inline; an associated type holds every
> part of its arguments inline. Proofs, permissions and logical values never
> count. A hidden type is sized. A trait value type whose body does not meet
> this is rejected.

**`gen.any.layout.marker`** is removed.

**`gen.any.prebuilt`** becomes:

> A *local name* is a `using` key; a type or logical value introduced by a
> destructure; or a type parameter or logical parameter of an enclosing
> declaration whose bound does not include `Prebuilt`. A name bound to a
> logical term mentions what the term mentions. A type or logical value is
> *closed* when it mentions no local name. `Prebuilt` is the class of closed
> types and closed logical values. A bound on a type parameter or on a
> logical parameter may include it, and it is checked where a generic
> declaration is instantiated: the argument is closed.
>
> Each type witness `C` given to a constructor is one of: exactly a type
> introduced by a destructure; or a type that mentions no type introduced by
> a destructure and no type parameter except parameters whose bound includes
> `Prebuilt`. `Pair<T>` for a destructured `T` is not a witness, and neither
> is a `move` closure that captures a value of such a type. `Keep<k>` for a
> `using` key `k` is not `Prebuilt`.

**`gen.any.keys`** becomes:

> Every local name (`gen.any.prebuilt`) that a witness mentions must be
> mentioned by the trait value type being constructed, for example through
> an associated-type equality such as `Needs = Alive(k)`. When a type
> witness is exactly a type introduced by a destructure, the local names it
> stands for are instead those of the trait value type it came from, so
> hiding it again is allowed while the names it may carry stay visible. The
> witness of a logical binder is exactly a logical value introduced by a
> destructure, which likewise stands for the local names of the trait value
> type it came from, or a closed logical value.

**`gen.any.compile`** becomes:

> A trait value is represented by the erased value of its body and, for
> each type binder and each trait of its bound, the address of the witness's
> member table for that trait; the witness's type record is reachable from
> the trait value. The layout is otherwise implementation-defined. A
> destructure is compiled once: in its scope a hidden type is compiled as a
> type parameter of a shared body is
> ([elab.dictionary](17-generic-declarations.md)), with its tables and record
> read from the trait value. Every table a trait value refers to is a
> static. An instance of a generic declaration that has a type parameter
> whose bound includes `Prebuilt` is specialized in every build profile. An
> instance reached with a type introduced by a destructure among its type
> arguments is shared in every build profile.

**`gen.any.held`**: its list of rules that do not apply to a logical trait
value loses nothing; `gen.any.layout`, `gen.any.prebuilt`'s restriction on
type witnesses and `gen.any.compile` still do not apply, and `gen.any.keys`
still does.
