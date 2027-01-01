# 229. Proposed: following a type as Rust does (RFC 0229)

**Every rule in this chapter is from
[RFC 0229](../design/rfcs/0229-deref-as-in-rust.md). which the
owner accepted on 2027-01-01. They are being built.** Until they are, chapter 148 holds, and after that too where this chapter doesn't change it.

It goes with [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192), by which a name of type `&T` is a reference. The rules and the examples here assume that.

r[ops.deref.star]
`*x` is the place that `x` leads to. The type of `x` is a reference or implements `Deref`. It takes the place of `x.*` in
`ops.deref` of chapter 148, whose other sentences stay: which of `deref` and `deref_mut` is called, that nothing is moved out, what is
held, and that indices and the right side of an assignment are evaluated first. For a reference, no call is made.

r[ops.deref.written]
`*` is a prefix operator of the same row as `-`, `!`, `&` and `&mut`. It binds less tightly than a dot, a call, an
index and `?`, so `*n.next` is `*(n.next)`, and a part of what `n` leads to is `(*n).next` or `n.next`. `**x` is two steps. `.*` isn't a
token. Where a program writes `x.*`, the error names the prefix form.

r[ops.deref.auto]
`x.f`, `x.m(..)`, `x[i]` and `x[a..b]` look at the type of `x`, then at the type it leads to, and so on, and take
the first that fits:

- a type that has the field `f`, visible here;
- a type `U` for which there is a method `m`, visible here and with bounds that hold, whose receiver has the type `U`, or else `&U`, or else `&mut U`. For each of these three, a method of the type itself comes before one of a trait;
- a type that is an array or a slice or implements `Index` for any type of index.

So for `r: &Point`, a method of `Point` that takes `&self` comes before one that `&Point` has by an implementation of its own, as in Rust. Each step is as `*` would be. If a
type isn't known yet, it is an error.

r[ops.deref.coerce]
Where a value of type `&U` or `&mut U` is wanted and a reference to a `T` other than `U` is given, the reference is followed until it leads
to a `U`: `&*x`, `&**x` and so on, or the same with `&mut`. Where a `&U` is wanted, a `&mut T` is followed too, and the result is shared. This is so for an argument, the value of a `let` with a type, the right side of an assignment, a field, an
element and a result. So `cur = &cur.next;` works for a `cur: &Node` whose `next` is a `Box<Node>`.

The outermost constructor of `U` has to be known at that point. For an argument, it is known from the parameter's type, the written type arguments, then the type that the call's result
is wanted with, then the arguments to the left, in this order. If `U` is a type parameter that none of these has determined, it becomes `T`, and nothing is
followed. If `U` is known only in part, as `Box<_>`, the first type on the way that fits is taken. If `T` isn't known, nothing is followed. If no number of steps leads to a `U`, the error is the one for the value as it was written.

An operand is followed only as [ops.deref.operand] says, and a value that isn't a reference never. Two references of one type compare by [refs.value](https://github.com/nikhilgarg28/proverb/pull/1192). In `let p: &Point = &make();`, where `make` returns a box, the box lasts to the end of the block ([refs.value](https://github.com/nikhilgarg28/proverb/pull/1192)), so `p` may lead into it.

r[ops.deref.operand]
An operand of type `&N`, where `N` is a built-in number type or `bool`, is the value that it leads to if the operator is arithmetic, a shift, `&`, `|`, `^`, or a unary `-` or `!` that `N` has, and if the other operand, where there is one, is then a built-in number or `bool` too. Otherwise the operator's trait decides with the types as written, so `m * r` for a matrix `m` finds its `Mul<&u32>`. So `r + 1` is `*r + 1`, and `r + s` is `*r + *s`. One reference is followed
and no other type, as in Rust, where the number types implement these operators for `&N`. A `&mut N` isn't followed. The right side of `+=` and its like is such an operand, and the left side isn't: `*r += 1`. The result is a value, and what the operator needs, such as that nothing overflows, is asked of the value.

r[ops.deref.limit]
`ops.deref.auto` and `ops.deref.coerce` stop with an error when they meet a type a second time, or after 128 steps.

r[ops.deref.trait.shows]
In `Deref`, `shows` has a default that says nothing. An implementation that leaves it out is accepted, and nothing is known of
the value that a step yields except its type.

An implementation may write `deref` and `deref_mut` without `needs` and `gives`. Then the method has the trait's contract, with `shows` opened one layer as [gen.trait.contract.restate](41-proposed-range-loops.md) allows. So a caller
at a known type has the opened fact after each step, written or not. If `shows` was left out, that fact is trivial, and the implementation's own proof may open the default for it.

Behind a bound `D: Deref`, the default stays closed. So generic code can't prove `D::shows(p, v)` for a `D` it doesn't know.
The rest of `ops.deref.trait` stays.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `ops.deref`, `ops.deref.std` (chapter 148) | `*x` for `x.*`. A reference is followed too where [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192) makes it a type. |
| `gen.trait.contract` (chapter 7) | An implementation of `Deref` or `DerefMut` may leave out the contract (`ops.deref.trait.shows`). |
| `logic.unfold.defaults` (chapter 22), `gen.trait.default.contract` (chapter 7) | The default of `shows` may be opened in the implementation that inherits it, and nowhere else. |
| `ops.index` (chapter 92) | Its words "as the postfix `r.*`", which chapter 148 put there, go back to the prefix. |
| The row on `.` and `Deref` in `DECISIONS.md` | Arguments follow too. Of the operands, only a reference to a number does, in arithmetic. |
| `ops.deref.trait` (chapter 148) | `shows` has a default. |
| `ops.deref.explicit` (chapter 148) | Goes, for `ops.deref.coerce`. |
| `ops.deref.dot`, `ops.deref.index` (chapter 148) | Any number of steps, by `ops.deref.auto`. Everything else stays, such as the place of a method with a written receiver. |
| `ops.deref.logic` (chapter 148) | No change: no step is written in logic. |
| `ops.precedence`, `syntax.expr`, `syntax.lex.tokens` (chapter 148) | The prefix comes back, and `.*` goes. |

These decided examples would change their outcome:

- `litmus-packages/deref/argument-unfollowed.reject.json`
- `litmus-packages/deref/dot-two-steps.reject.json`
- `litmus-packages/deref/index-two-steps.reject.json`
- `litmus-packages/deref/step-builtin.reject.json`
- `litmus-packages/deref/written-prefix.reject.json`
- `litmus-packages/deref/written.accept.json`
- `litmus-packages/constants/text-unmarked.reject.json`

`litmus-packages/deref/written-star.reject.json` has no form with a prefix, and goes. The message that is expected changes in `argument-by-value` and `operand` of the same folder, and in `text-compared-handle` of
`litmus-packages/constants`. Every other example that writes `.*` keeps its outcome and is written with `*`. This list was made by reading. There may be others.
