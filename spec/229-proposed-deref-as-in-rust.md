# 229. Proposed: following a type as Rust does (RFC 0229)

**Every rule in this chapter is proposed by
[RFC 0229](../design/rfcs/0229-deref-as-in-rust.md), a draft. None binds until the
owner accepts it.** Until then chapter 148 holds.

r[ops.deref.star]
`*x` is the place that `x` leads to. The type of `x` is a reference or implements `Deref`. It takes the place of `x.*` in
`ops.deref` of chapter 148, whose other sentences stay: which of `deref` and `deref_mut` is called, that nothing is moved out, what is
held, and that indices and the right side of an assignment are evaluated first.

r[ops.deref.written]
`*` is a prefix operator of the same row as `-`, `!`, `&` and `&mut`. It binds less tightly than a dot, a call, an
index and `?`, so `*n.next` is `*(n.next)`, and a part of what `n` leads to is `(*n).next` or `n.next`. `**x` is two steps. `.*` isn't a
token. Where a program writes `x.*`, the error names the prefix form.

r[ops.deref.auto]
`x.f`, `x.m(..)`, `x[i]` and `x[a..b]` look at the type of `x`, then at the type it leads to, and so on, and take
the first type that has the member, or can be indexed so. A field or a method counts if it is visible here, and a method if
its bounds hold. Each step is as `*` would be. The search ends with an error if no type is left, if it meets a type a second time, or if a
type isn't known yet.

r[ops.deref.coerce]
Where a value of type `&U` or `&mut U` is wanted and a reference to a `T` other than `U` is given, the reference is followed until it leads
to a `U`: `&*x`, `&**x` and so on, or the same with `&mut`. This is so for an argument, the value of a `let` with a type, a field, an
element and a result. It needs the type constructor of `U` to be known there. If `U` is a type parameter that nothing has determined yet, it becomes `T`, and nothing is
followed. If no number of steps leads to a `U`, the error is the one for the value as it was written.

An operand and a value that isn't a reference are never followed.

r[ops.deref.trait.shows]
In `Deref`, `shows` has a default that says nothing. An implementation that leaves it out is accepted, and nothing is known of
the value that a step yields except its type. What `shows` says is known after each step, written or not.
The rest of `ops.deref.trait` stays.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `ops.deref`, `ops.deref.std` (chapter 148) | `*x` for `x.*`. A reference is followed too where [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192) makes it a type. |
| `ops.deref.trait` (chapter 148) | `shows` has a default. |
| `ops.deref.explicit` (chapter 148) | Goes, for `ops.deref.coerce`. |
| `ops.deref.dot`, `ops.deref.index` (chapter 148) | Any number of steps, by `ops.deref.auto`. Everything else stays, such as the place of a method with a written receiver. |
| `ops.deref.logic` (chapter 148) | No change: no step is written in logic. |
| `ops.precedence`, `syntax.expr`, `syntax.lex.tokens` (chapter 148) | The prefix comes back, and `.*` goes. |

These decided examples of RFC 0148 would change their outcome:

- `litmus-packages/deref/argument-unfollowed.reject.json`
- `litmus-packages/deref/dot-two-steps.reject.json`
- `litmus-packages/deref/index-two-steps.reject.json`
- `litmus-packages/deref/written-prefix.reject.json`
- `litmus-packages/deref/written.accept.json`

Every other example that writes `.*` keeps its outcome and is written with `*`.
