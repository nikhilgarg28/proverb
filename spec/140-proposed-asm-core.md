# 140. Proposed: asm code in the core (RFC 0140)

**Every rule in this chapter is proposed by [RFC 0140](../design/rfcs/0140-asm-code-in-the-core.md)
and binds only when the owner accepts it.** [Chapter 121](121-proposed-asm-code.md) says what asm
code means in source. This chapter says what the core of [chapter 13](13-core.md) writes for it and
what its checker requires. The revisions at the end say what changes in chapters 13 and 14.

## Statements

r[core.asm.syntax]

```
s ::= asm A [x, ..] new [y, ..]; s            asm code for the architecture A starts
    | end asm [z, ..]; s                      asm code ends; the registers z.. hold nothing after it
    | labels { L gone [w, ..] [x -> v, ..](y: A, ..) = s; .. } in s
                                              the labels that share a branch point
    | branch r as h { s }; s                  r calls an instruction that may jump
    | goto r { s }                            r calls an instruction that always jumps
```

A local whose type is the type of a register or flag of `A` stands for that register or flag. `x..`
and `y..` are the block's *registers*.

## Blocks

r[core.asm.block]
At `asm A [x..] new [y..]; s`, the locals `x..` and `y..` are different registers or flags of `A`,
and no two stand for the same one. Each `x`, an *input*, is a register, not a flag, and is whole.
Each `y` becomes whole at a fresh logical variable, about which nothing is known. All else is as
before the statement.

At `end asm [z..]; s`, each `z` is a register or flag of the block and becomes moved-out. Every flag
of the block is among them. The other registers keep their contents, and all logical names and facts
stay in scope.

Blocks do not nest. Each path that starts a block ends it: control does not leave a block by
`return`, by a jump to a join point or loop outside it, or by `abort`.

r[core.asm.code]
Between the two statements, a call is of an instruction of `A`, or of a function whose parameters and
results are all erased. Outside a block no instruction is called. Each runtime argument of an
instruction is a register of the block, a copy of what one holds, or a constant. Every other statement in
a block is one that runs nothing: `let`, `step`, `take`, `put`, `hold` of a place, `release` of
such a hold made in the block, `select` of a place, `clear`, and `var` and `end` of a local that is
not one of the block's registers. A copy that an instruction takes of a register takes no part in
[core.check.apart](13-core.md): the instruction reads it before it writes.

## Labels

r[core.asm.labels]
`labels { L1 gone [w..] [x -> v, ..](y: A, ..) = s1; .. } in s` stands in asm code, at the *branch
point* of its labels ([asm.label.facts](121-proposed-asm-code.md)). It declares each `L` as a join
point as `join` does, with `x..` as its listed places and `y..` as its parameters, except:

- `s` and each of the bodies `s1, ..` may `jump` to each of the labels.
- Each body is checked at the state of the `labels` statement, changed only by its own lists: a
  listed place is whole at its variable, a local `w` is moved-out, and every other place and
  every fact is as at the statement.
- At a `jump`, each listed place is whole, each `w` may hold anything, and every other place holds what
  it held at the `labels` statement. A place that a path writes and the label does not list is an
  error at the jump.

The labels of a block have different names, and a label is in scope only in its block. In a block,
`jump` goes to a label.

r[core.asm.jump]
In `branch r as h { s1 }; s2`, `r` calls an instruction that jumps and whose result is `bool`. What
the call gives is known in `s1` and in `s2`. Its result is `true` in `s1`, the way into the label,
and `false` in `s2`, and `h` proves that. In `goto r { s1 }`, `r` calls an instruction that jumps and
whose result is `!`. In both, `s1` calls no instruction, contains no `labels`, and ends in a `jump` to a
label.

r[core.asm.exact]
Erasure turns a block into one statement of the runtime program: the instructions in the order of the
source, each label before the first instruction of its body, what is loaded into each input before
them, and what is stored from each register that is not in `end asm`'s list after them. A
body is followed by the label that follows it in the source, or ends in a jump. If the erased block
would contain anything else, the compiler refuses the program.

## Revisions

r[core.asm.select]
`core.check.select` and `core.syntax.statements` in chapter 13 and `elab` in chapter 14 change as
follows. The form by place names the payload and the equation, as the form by value does:

```
G(p) = t        p : union        L |- t' : @(t === V(..))
----------------------------------------------------------
select p as V using t' as h; s
    makes  p@V  usable in s, with the payload's logical names y..
    and    h: @(t === V(y..))
```

`p@V`'s fields have the contents `y..`. This is what `case p of { V => s }` gives on the place of an
enum. `h` and `y..` describe the content `t`: a write to `p` leaves them true of the
old content and says nothing of the new one.

A source `match` by `&` or `&mut` on a union elaborates to this form for its one live arm, so the arm
knows `p === V(..)` as an arm on an enum does.
