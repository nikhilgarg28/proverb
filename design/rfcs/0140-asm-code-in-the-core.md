# RFC 0140: Asm code in the core

- **Status:** accepted
- **Issue:** issues/asm-in-the-core.md
- **Supersedes:** none

## Summary

RFCs 0121 and 0130 say what asm code means in source. They do not say how the core language writes it,
and so what the core checker has to know. This RFC does. It records three choices the owner made on
decision cards on 2026-12-25:

1. A block is two statements, one where it starts and one where it ends.
2. A `match` on a union by reference tells what the union holds, as a `match` on an enum does.
3. The labels of a block are join points that may jump to each other, written as one group.

The second is the only one that changes what is accepted outside asm code. It accepts more programs and
refuses none that were accepted. RFCs 0121 and 0130 stay as they are.

The rules were built first in the Lean model and then in the compiler, on branches that are not on main.
What has run is under "Unresolved questions".

## Motivation

This function is right, and main refuses it. The same function on an enum is accepted:

```
union Slot { Empty, Full(u32) }

fn read(s: &Slot) -> (v: u32)
    needs(@(matches!(s, Slot::Full(_))))
    gives(@(s === Slot::Full(v)))
{
    match s { Slot::Full(v) => v, Slot::Empty => unreachable(_) }
}
```

Asm code needs the same fact. A register is a union of `Unset` and `Set(bits)`, and an instruction reads
one in place, since no copy can be made between two instructions.

Labels need a form of their own. In this block the two labels jump to each other, which neither `join`
nor `loop` can write:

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

## Design

**A block.** `let y = asm x86_64 [rax = x] { inc(&mut rax); rax.get() };` becomes, with the proofs left
out:

```
var rax: Gpr; rax := Gpr::Set(x);
asm x86_64 [rax] new [cf, zf];
inc(&mut rax, &mut zf, ..);
end asm [cf, zf];
select rax as Set using .. as h; y := copy rax@Set; ..
```

The registers are ordinary locals of an ordinary union type, and an instruction is an ordinary call. So
borrows, contracts and facts about registers need no rule of their own. The checker adds three things:
which locals are the registers, that only instructions run in between, and that a flag never carries a
value into or out of a block.

**Labels.** The compiler finds the branch point of each label, which is the last point that all paths to
it pass, and lists what the paths change. The checker trusts neither. If a path changes a place that the
label does not list, the jump is an error. The Lean theorem for `asm.label.facts` (PR 686) says that this
is enough for what a label then knows.

**A union in place.** `select p as V using t as h; s` gives names to the payload and a proof `h` that `p`
is `V` of them. Nothing here reads a tag: `t` already proves the variant.

The precise rules are in [chapter 140](../../spec/140-proposed-asm-core.md).

## Rules

| Rule | Examples |
|---|---|
| `core.asm.syntax` | `litmus-packages/asm-code/counts-and-jumps.accept.json`, `litmus-packages/asm-code/instruction-called-outside.reject.json` |
| `core.asm.block` | `litmus-packages/asm-code/blocks-share-a-function.accept.json`, `litmus-packages/asm-code/break-out-of-a-block.reject.json` |
| `core.asm.code` | `litmus-packages/asm-code/counts-and-jumps.accept.json`, `litmus-packages/asm-code/instruction-called-outside.reject.json` |
| `core.asm.labels` | `litmus-packages/asm-code/jump-back-from-the-middle.accept.json`, `litmus-packages/asm-code/bound-lost-at-a-label.reject.json` |
| `core.asm.jump` | `litmus-packages/asm-code/jump-gives-a-fact.accept.json`, `litmus-packages/asm-code/jump-result-as-a-value.reject.json` |
| `core.asm.exact` | `litmus-packages/asm-code/counts-and-jumps.accept.json`, `litmus-packages/asm-code/code-after-a-jump.reject.json` |
| `core.asm.select` | `litmus/ops-union/union-read-in-place.accept.prvb`, `litmus/ops-union/union-written-in-place.accept.prvb`, `litmus/ops-union/union-read-in-place-then-written.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | An arm on a union by `&` or `&mut` knows what the union holds. |
| Ownership and permissions | A flag, and a register that the block's code does not read after it, is moved-out after a block. |
| Erasure and runtime behavior | A block becomes one statement of the runtime program. |
| Modules, compilation and caching | None. A block is part of its function's body. |
| C interoperability | None. |
| Diagnostics | A program that these rules refuse was refused before, in the source's terms. A refusal by the core checker alone is a bug of the compiler. |
| Trust model and Lean model | The Lean core model gains the five statements. Still trusted, as RFC 0121 lists: the contracts of the instructions, and the step from a checked block to machine code. |

## Alternatives

**One statement that contains the block.** Its extent is plain from the form. But a core statement always
ends in what comes next, so a body would need a new kind of end.

**Nothing in the core for a block.** The compiler would mark which calls form one. The checker could then
not say that nothing else runs between two instructions.

**No equation from a union in place.** `select` stays as it is, and a contract like the one of `read` has
to be proved some other way. For registers there is none, since a copy is no instruction.

**A flat list of lines and labels, as in the source.** The core checker would have to find the branch
points and what each path changes, for any graph of jumps. That is new code in the part that has to be
right, twice.

**A flat list where each label states all that is known.** No branch points, but every fact from before
the block that is used after a label has to be passed by every jump. Permissions and borrows from outside
the block have no such form.

## Prior art

Typed assembly language (Morrisett, Walker, Crary and Glew, 1999) gives each label a full type for all
registers, which is the last alternative above. LLVM's `asm goto` treats the labels of a block as
successors of one statement, as the group does. Rust's `asm!` with `label` operands does the same.

## Unresolved questions

No choice is open. [The issue](../../issues/asm-in-the-core.md) asks only whether these rules are the ones
that were meant.

The build is on the branches `claude/asm-core` and `claude/asm-labels`, with PR 717 before them. On those,
blocks and loops run from source through LLVM and C, and the three examples in `litmus/ops-union` give the
result they state. A development build refuses blocks, since Cranelift has no assembler. The examples in
`litmus-packages/asm-code` that need memory operands, variables as operands, vectors, tables of labels or
aliases of registers are not built, and the core has no form for the first four yet. They need rules of
their own.
