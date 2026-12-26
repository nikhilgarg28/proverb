# RFC 0142: Memory operands of asm code in the core

- **Status:** accepted
- **Issue:** issues/asm-memory-core.md
- **Supersedes:** none

## Summary

RFC 0121 lets an instruction read or write a place in memory, such as `add(&mut rax, y)` and
`mov_mem(&mut s, rax)`. RFC 0140 gave asm code its form in the core language, and left these operands
out. This RFC adds the first of them: places in the function's own frame. On 2026-12-25 the owner chose
how the core writes them, on a decision card: as a new kind of argument.

Nothing in it changes what a source program means. It adds one form to the core and to its checker.

## Motivation

A block that uses more values than there are registers keeps some in memory:

```
fn spill(x: u64, y: u64) -> (r: u64)
    needs(@(x < 100), @(y < 100))
    gives(@(r === x + y))
{
    asm x86_64 [rax = x] {
        let mut s: u64;
        mov_mem(&mut s, rax);        // mov qword ptr [rsp+..], rax
        mov(&mut rax, y);            // mov rax, [rsp+..]
        add(&mut rax, s);            // add rax, [rsp+..]
        rax.get()
    }
}
```

An ordinary borrow does not fit `mov_mem(&mut s, rax)`, for two reasons. `s` has no value yet, and an
ordinary `&mut` needs one. And the contract speaks of a `Mem<u64>`, which is `Unset` or `Set(v)`, while
`s` is a `u64`.

## Design

Between instructions the core now writes `mem p`, `mem &p` or `mem &mut p` where a place in memory is an
operand. The block above becomes, with the proofs left out:

```
asm x86_64 [rax] new [cf, zf, ..];
var s: u64;
mov_mem(mem &mut s, copy rax@Set);
mov(&mut rax, mem y);
add(&mut rax, mem s, ..);
end asm [cf, zf, ..];
```

- **A read** gives the instruction the content of the place. It is an error if the place may have none.
- **A write** takes a place with or without a value, and gives it one. The contract
  `final!(d) === Mem::Set(s)` then says that `s` holds what `rax` held.

The checker makes sure that the place belongs to the function and is not borrowed from elsewhere, that
its type is the parameter's, and that borrows in force allow the access. The rule is
`core.asm.mem` in [chapter 142](../../spec/142-proposed-asm-memory-operands.md).

In machine code the instruction itself reads or writes the frame. LLVM and C builds name the place in
the instruction. A Cranelift build, which is what development builds use, calls the block as a small
function. So it copies the listed places into that function's frame before the block, and copies those
that are written back after it.

The C that a C build writes cannot name the frame in the instruction, so it takes a free register for
the address of each place. A block that leaves too few free cannot be built that way today, and the C
compiler says so.

Copying agrees with working in place only if no two listed places overlap, so a block that names a pair and also one
of its fields is refused. No instruction of today takes an operand as wide as a pair.

**Not in this RFC.** These parts of RFC 0121 have no form in the core after it, and are refused as not
built: memory behind a borrow, `rdi.at(8).mem(&n)`, which needs an address and its proof; a place read
as another type; stack data written element by element before the whole has a value; statics; and
`operand!`. So is a place that overlaps another of the same block. The first is the next step, and extends the same argument with the address.

## Rules

| Rule | Examples |
|---|---|
| `core.asm.mem` | `litmus-packages/asm-code/stack-data-read-back.accept.json`, `litmus-packages/asm-code/store-to-a-field.accept.json`, `litmus-packages/asm-code/stack-data-read-too-early.reject.json`, `litmus-packages/asm-code/store-to-a-smaller-variable.reject.json` |
| `core.asm.mem.code` | `litmus-packages/asm-code/stack-data-read-back.accept.json`, `litmus-packages/asm-code/store-to-a-borrow-by-name.reject.json` |
| `core.asm.mem.exact` | `litmus-packages/asm-code/store-to-a-field.accept.json`, `litmus-packages/asm-code/spill-every-register.accept.json` |
| `asm.block.facts` | `litmus-packages/asm-code/block-passes-a-fact-on.accept.json`, `litmus-packages/asm-code/block-keeps-its-facts.reject.json` |

`core.asm.mem.exact` has no example of a refusal: no instruction of today can name two places that
overlap.

`asm.block.facts` stays as it is, and gets one more example: what a block proves about a variable that it stored leaves the block only as the
block's value.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. `foundation::arch` declares `Mem`, as RFC 0121 says. |
| Contracts, logic and proofs | What an instruction's contract says of `final!(d)` is known of the place after it. |
| Ownership and permissions | A write counts as a write of the place, and a read as a read of it, under the borrows in force. Only `Copy` types are operands, so nothing owned is lost by a write. |
| Erasure and runtime behavior | The statement of a block also lists the places it names, and which it writes. |
| Modules, compilation and caching | None. A block is part of its function's body. |
| C interoperability | None. |
| Diagnostics | Errors are given in the terms of the source before the core checker sees the program. |
| Trust model and Lean model | The Lean core model gains the argument. Trusted as before are the contracts of the instructions and the step to machine code, which now includes that the operand names the right bytes of the frame. |

## Alternatives

**A borrow made just before the call**, by a trusted function that turns `&mut s` into a `&mut Mem<u64>`.
The checker would need no new argument. But between two instructions something would then stand that is
no instruction, a place without a value cannot be borrowed, and the trusted function would claim that a
`u64` is a `Mem<u64>`, which has another size. The owner chose against it.

**Registers only.** Every value in memory would be loaded and stored by ordinary code around the block.
Code that runs out of registers could not be written, and that is common in the shipped assembly that
RFC 0121 was measured on.

**All memory at once**, with addresses. That needs an address in the core's logic for a place, and its
proof at each operand. The frame needs neither, so it comes first.

## Prior art

LLVM and GCC inline assembly have memory constraints, `m` and `=m`, which name a place in the same way:
the compiler picks the address and the program says whether it is written. Neither checks the size or
that a value was there. Rust's `asm!` has no memory operands, and passes addresses in registers.

## Unresolved questions

[The issue](../../issues/asm-memory-core.md) asks only whether these rules are what the owner meant.

The build is on the branch `claude/asm-operands`, which is not on main. The Lean model and the compiler's
checker give the same verdict on the test programs that they share. The examples of this RFC get their
stated result, and those that are accepted run in Cranelift, LLVM and C builds, except
`spill-every-register`, which a C build refuses for the reason given above.
