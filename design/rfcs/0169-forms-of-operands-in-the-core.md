# RFC 0169: Forms of operands in the core

- **Status:** accepted
- **Issue:** issues/asm-operand-forms-core.md
- **Supersedes:** none

## Summary

RFC 0121 lets the contract of an instruction speak of how an operand is written, with `operand!(s)`: a
register, a place in memory or a constant. The core has no form for that, so the compiler lets
`add(&mut rax, 4294967296)` through, and the assembler refuses it with a message of its own. This RFC gives
the core an entry `form x`, which a call fills with the form of its argument, as RFC 0149 did for the
pointer of a place.

## Motivation

```
fn five(x: u64) -> u64 {
    asm x86_64 [rax = x] {
        mul(5);                            // x86-64 has no `mul` by a constant
        rax.get()
    }
}
```

Today this passes every check, and the build then stops with `<inline asm>:2:2: invalid operand for
instruction`. RFC 0121 says that the contract of `mul` asks for `no_constant(operand!(b))`, so that the
error is at `5` and says what is wrong. `popcnt`, `mulx` and all vector instructions need such conditions,
and one of them guards more than a message: `pxor` with a place in memory that is not aligned to 16 bytes
faults when it runs.

## Design

The instruction declares its condition in source, and nothing changes for the one who calls it:

```
#[instruction("mul {b}")]
trusted "Intel SDM, MUL" fn mul(b: u64)
    needs(a: &mut Rax, d: &mut Rdx, .., @(unfold!(no_constant(operand!(b)))))
    gives(..);
```

In the core, the `needs` of `mul` gains a logical entry, `q : Operand = form b`, and the condition is
`no_constant(q)` opened. A call passes the form of its argument for `q`: `Register(1)` for `mul(rcx)`,
`Memory(a)` for a place at the address `a`, and `Constant(5)` for `mul(5)`. The core checker compares that
term with the argument, so the elaborator can't claim a form that is not there.

The functions over a form are ordinary logic fns of `foundation::arch`:

```
pub logic fn no_constant(o: Operand) -> Prop {
    match o { Operand::Constant(_) => false, _ => true }
}
pub logic fn imm32(o: Operand) -> Prop {
    match o {
        Operand::Constant(c) => c < 2147483648 || 18446744071562067968 <= c,
        _ => true,
    }
}
```

Search opens no definition by itself (`logic.unfold.open`), so a contract that only names `no_constant`
would leave every caller to open it. `unfold!` in a signature already solves that: the signature is its
expansion, here a `match` on the form. At a call the form is known, so `_` has only the arm for it to
prove. So this needs no new rule for search. The four functions `imm32`, `no_constant`, `mem_aligned` and
`adjacent`, in contracts written this way with the form as an ordinary parameter, pass the compiler of
today, and it refuses a constant for `no_constant`.

The address in a form has to be the one that the instruction uses. A development build may copy a block's
variables into a frame of its own, where `pxor` with a copy that is not aligned faults, and `ldp` reads what lies
after the copy of the first place. So a variable whose address the contract asks for is not copied, as RFC 0149
already has it for a variable whose address is taken. `add(&mut rax, y)` asks for none, and nothing changes for it.

A form goes with the operand and not with its value: `mul(rcx)` is accepted and `mul(5)` is not, also where
`rcx` holds 5. That is why the source has `operand!(s)`, and not a function of `s`.

## Rules

| Rule | Examples |
|---|---|
| `core.asm.form` | `litmus-packages/asm-code/operand-forms-that-fit.accept.json`, `litmus-packages/asm-code/constant-without-an-encoding.reject.json`, `litmus-packages/asm-code/register-with-the-value.accept.json`, `litmus-packages/asm-code/variable-is-no-constant.accept.json` |
| `core.asm.form.home` | `litmus-packages/asm-code/two-neighbours.accept.json`, `litmus-packages/asm-code/two-places-apart.reject.json` |
| `asm.operand.form.contract` | `litmus-packages/asm-code/operand-forms-that-fit.accept.json`, `litmus-packages/asm-code/form-in-a-proof.accept.json`, `litmus-packages/asm-code/constant-just-too-large.reject.json`, `litmus-packages/asm-code/constant-just-too-small.reject.json` |
| `core.asm.form.memory` | `litmus-packages/asm-code/two-neighbours.accept.json`, `litmus-packages/asm-code/two-memory-operands-of-a-move.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `foundation::arch` gains the enum `Operand` and the logic fns that `asm.operand.form` lists. |
| Contracts, logic and proofs | An instruction's contract may mention the form of an operand. Search gains nothing. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | The entry is erased. A variable whose address an instruction asks for is not copied for the block. |
| Modules, compilation and caching | None: `unfold!` in a signature has its rules (`logic.unfold.signature`). |
| C interoperability | None. |
| Diagnostics | An operand that the CPU can't encode is reported at the operand, with the condition and the form that fails it. |
| Trust model and Lean model | The Lean core gains the entry. Newly trusted: the numbers of the registers, and that a declaration states the limits of its instruction, as it already states what it computes. |

## Alternatives

**A check before the core.** The type checker could compare each operand with a list of what each
instruction allows. A condition on an address, such as the alignment for `pxor`, needs a proof, so there
would be two ways to say one kind of thing.

**One function for each form**, such as `add_const` with `needs(@(s < 2147483648))`. The core would not change.
Each instruction with two inputs would need up to nine names, where RFC 0121 has one for a register or memory
as input, and one more where the result is in memory.

**Let search open these functions.** The contracts would read a little shorter, without `unfold!`. It would be the
first place where search opens a definition that no `unfold!` names, which `logic.unfold.open` rules out.

**Leave it to the assembler.** Nothing false can be proved that way for an encoding that doesn't exist, but the
message names no source line, and a fault at run time is not caught at all.

## Prior art

Rust's `asm!` and GCC give each operand a constraint, such as `r`, `m` or `i`, and the compiler moves the value
into a form that fits, which RFC 0121 rules out: one line is one instruction. Jasmin checks each instruction
against a table of the forms it has, inside the compiler. Here the table is the contract, so a new
instruction needs no change of the compiler.

## Unresolved questions

[The issue](../../issues/asm-operand-forms-core.md) asked whether these rules are what the owner wants. Nothing here is
built, and the examples have not been run. One adversarial review, by reading and with small assembler files, found
the missing home of a variable, inputs that the first draft left without a form, and a rule that let search open
definitions. All are repaired in this text.
