# Labels of asm code in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, on a decision card, 2026-12-25
- **Blocks:** labels and jumps in the build of RFCs 0121 and 0130
- **Rules:** `asm.jump`, `asm.label`, `asm.label.facts`, `core.check.join`, `core.check.loop`

## Question

Nothing changes in source code with this question. RFC 0121 fixes what a label and a jump mean there.
It does not say how the core writes them, and so what the core checker has to know.

The core has two forms where paths meet. `join J[places](facts) = body in rest` is a point that `rest`
can jump to, and `loop` is one that its own body can go back to. Each lists the places that may have
changed and the facts that hold there. Every other place and fact stays as it was where the form
starts. Neither form fits labels by itself, since labels may jump to each other in any order:

```
    test(rdi, rdi);
    je('done);
'even:
    dec(&mut rdi);
    je('done);
'odd:
    dec(&mut rdi);
    jne('even);
'done:
```

| # | Question | Options | Recommended |
|---|---|---|---|
| L1 | How does the core write labels? | (a) A group of joins that may jump to each other. (b) A flat list of lines and labels, as in the source. (c) A flat list where each label states everything known there | (a) |

**A. A group of joins.** `labels { L1[places](facts) = body; L2[..](..) = body } in rest` is a `join`
with several points, where each body may jump to every point of the group. The group stands at the
*branch point* of its labels, the last point that all paths to them pass, so what is known there is
known in each body, except about the listed places. That is `asm.label.facts`, whose proof in Lean
is on main (PR 686). The compiler finds the branch points and what each path changes. The checker
trusts neither: a place that changes and is not listed is refused where a jump arrives, as it is for
`join` today. Each body also has its number in the text, so that the lowering puts the lines back in
the order of the source, and refuses the program if a line would then run on into the wrong label.

**B. A flat list.** The core reads like the source. The checker then has to find the branch points
and the changes itself, for any graph of jumps. That is new code in the part of the compiler that
has to be right, and twice, in Rust and in the Lean model.

**C. A flat list with full statements.** The checker needs no branch points, since each label names
all that is known at it. But every fact from before the block that is used after a label has to be
passed to it, by every jump, and on through each label on the way. The programs get large, and
permissions and borrows from outside the block have no such form.

A adds two rules to the checker, both close to rules it has.

## Log

- 2026-12-25: opened with the build of labels. The build goes on with (a).
- 2026-12-25, later: the owner chose "A group of joins", which is (a). `core.check.labels` and the
  forms `labels`, `branch` and `goto` still need their text in chapter 13. That is a design change
  of its own.
