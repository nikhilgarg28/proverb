# 140. Proposed: asm code in the core (RFC 0140)

**Every rule in this chapter is from [RFC 0140](../design/rfcs/0140-asm-code-in-the-core.md), which
the owner accepted on 2026-12-25. It is not implemented on main yet.** [Chapter 121](121-proposed-asm-code.md) says what asm
code means in source. This chapter says what the core of [chapter 13](13-core.md) writes for it and
what its checker requires. The revisions at the end say what changes in chapters 13 and 14.

## Statements

r[core.asm.syntax]

```
s ::= asm A [x, ..] new [y, ..]; s            asm code for the architecture A starts
    | end asm [z, ..]; s                      asm code ends; the registers z.. hold nothing after it
    | labels { L@n gone [w, ..] [x -> v, ..](y: A, ..) = s; .. } in s
                                              the labels that share a branch point; L is the
                                              n-th label of the block in the source
    | branch r as h { s }; s                  r calls an instruction that may jump
    | goto r { s }                            r calls an instruction that always jumps
```

A local whose type is the type of a register or flag of `A` stands for that register or flag. `x..`
and `y..` are the block's *registers*.

## Blocks

r[core.asm.block]
At `asm A [x..] new [y..]; s`, the locals `x..` and `y..` are different registers or flags of `A`,
and no two stand for the same one. Each is an owned local. Each `x`, an *input*, is a register, not a
flag, and is whole. Each `y` is moved-out before the statement and whole after it, at a fresh logical
variable about which nothing is known. All else is as before the statement.

At `end asm [z..]; s`, each `z` is a register or flag of the block that no hold is on, and it is
moved-out after it, whatever it held. Every flag of the block is among them. The other registers keep their
contents, and all logical names and facts stay in scope.

Blocks do not nest. Control leaves a block only at an `end asm`: not by `return`, not by a jump to a
join point or loop outside it, and not by `abort`. A block that no path leaves is allowed.

r[core.asm.code]
Between the two statements, a call is of an instruction of `A` or of an erased function
([fn.erase](80-proposed-permissions-as-structs.md)). Outside a block no instruction is called. An instruction that jumps is
called only by `branch` and `goto`, and those call no other.

Each runtime argument of an instruction is a register of the block, a copy of what one holds, or a
constant. A borrow of a register that a `hold` names is not one: an alias of a register in source is
written as the register itself. The copies an instruction takes of registers take no part in
[core.check.apart](13-core.md): the instruction reads them before it writes. Variables, memory and
the parts of a register that `asm.operand` allows in source have no form here yet, and neither have
tables of labels (`asm.label.table`). A program that uses them is refused.

Every other statement in a block runs nothing: `let`, `step`, `take`, `put`, `unpack`, `pack`,
`destruct`, `absurd`, `clear`, `select` of a place, `hold` of a place, `release` of such a hold made in
the block, an assignment of a pure term to a logical place, and `var` and `end` of a local that is not
one of the block's registers. `case`, `join`, `loop`, `enter`, `open` of a trait value, `select` of a
value, and every other assignment, also one that
moves an erased value, are errors.

## Labels

r[core.asm.labels]
`labels { L1 gone [w..] [x -> v, ..](y: A, ..) = s1; .. } in s` stands in asm code, at the *branch
point* of its labels ([asm.label.facts](121-proposed-asm-code.md)). It declares each `L` as a join
point as `join` does, with `x..` as its listed places and `y..` as its parameters, except:

- `s` and each of the bodies `s1, ..` may `jump` to each of the labels.
- Each body is checked at the state of the `labels` statement, changed only by its own lists: a
  listed place is whole at its variable, a local `w` is moved-out, and every other place and
  every fact is as at the statement.
- At a `jump`, each listed place is whole, and every other place but the `w..` holds what it held at the
  `labels` statement. A place that a path writes and the label does not list is an error at the jump.
- Each `w` is an owned, plain local that no hold is on, which may hold anything at the jumps, or a
  local that every jump to the label has moved-out. So nothing owned is lost at a label.
- The same holds are in force at every jump as at the statement.

A payload `p@V` that `select` made usable before the statement stays usable in a body only if the body's
label lists no place that `p` may be part of.

A label's name is not that of another label in scope. A label is in scope only in its block, and in
a block `jump` goes only to a label.

r[core.asm.jump]
In `branch r as h { s1 }; s2`, `r` calls an instruction that jumps and whose result is `bool`. What
the call gives is known in `s1` and in `s2`. Its result is `true` in `s1`, the way into the label,
and `false` in `s2`, and `h` proves that. In `goto r { s1 }`, `r` calls an instruction that jumps and
whose result is `!`. In both, `s1` contains no call, no `labels` and no `end asm`, and it
ends in a `jump` to a label.

r[core.asm.exact]
Erasure turns a block into one statement of the runtime program: the instructions in the order of the
source, each label before the first instruction of its body, what is loaded into each input before
them, and what is stored from each register that an instruction takes by `&mut` and that is not in
`end asm`'s list after them. The labels stand in the order of their numbers `n`, which are 1, 2 and so on. A body is followed by the label that follows it in the source,
or ends in a jump. The compiler refuses the program if a block would come out in another form: with
anything else inside, with more than one `end asm` or one that is not last, with a jump that goes to no label, or with a body
that would run on into another label than its own path says. The padding of `asm.label.align` is not built.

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

`h` and `y..`, which are `h.0`, `h.1` and so on, are new names. The fields of `p@V` have the contents
`y..`. This is what `case p of { V => s }` gives on the place of an enum.

`p@V` is usable until `p`, or a place that `p` may be part of, is written or moved from, or a join point,
loop or label lists it. After a write inside `p@V`, `p` holds `V(y..)` with that part replaced, and `p@V` ends too:
another `select` makes it usable again. `h` speaks of the content `t` that `p` had at the statement. It stays true, and says nothing
of a later content.

A source `match` by `&` or `&mut` on a union elaborates to this form for its one live arm, so the arm
knows `p === V(..)` as an arm on an enum does.
