# RFC 0169: Forms of operands in the core

- **Status:** draft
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

The instruction declares its condition in source, and nothing else changes for the reader:

```
#[instruction("mul {b}")]
trusted "Intel SDM, MUL" fn mul(b: u64)
    needs(a: &mut Rax, d: &mut Rdx, .., @no_constant(operand!(b)))
    gives(..);
```

In the core, the `needs` of `mul` gains a logical entry, `q : Operand = form b`, and the condition is
`no_constant(q)`. A call passes the form of its argument for `q`: `Register(1)` for `mul(rcx)`,
`Memory(a)` for a place at the address `a`, and `Constant(5)` for `mul(5)`. The core checker compares that
term with the argument, so the elaborator can't claim a form that is not there.

The functions over a form are ordinary logic fns of `foundation::arch`:

```
pub logic fn no_constant(o: Operand) -> bool {
    match o { Operand::Constant(_) => false, _ => true }
}
pub logic fn imm32(o: Operand) -> Prop {
    match o {
        Operand::Constant(c) => c < 2147483648 || 18446744071562067968 <= c,
        _ => true,
    }
}
```

`_` opens no definition by itself (`logic.hole.goal`), so without a rule every call would need a proof
written out. Here the form is known at each call, so opening these functions always ends in a plain
goal. For a register or a constant that is `true`, `false` or a comparison of two numbers. The rule covers
only the logic fns of `foundation::arch` that take an `Operand`, and only in such conditions.

A form goes with the operand and not with its value: `mul(rcx)` is accepted and `mul(5)` is not, also where
`rcx` holds 5. That is why the source has `operand!(s)`, and not a function of `s`.

## Rules

| Rule | Examples |
|---|---|
| `core.asm.form` | `litmus-packages/asm-code/operand-forms-that-fit.accept.json`, `litmus-packages/asm-code/constant-without-an-encoding.reject.json`, `litmus-packages/asm-code/register-with-the-value.accept.json` |
| `asm.operand.form.eval` | `litmus-packages/asm-code/operand-forms-that-fit.accept.json`, `litmus-packages/asm-code/form-in-a-proof.accept.json`, `litmus-packages/asm-code/constant-just-too-large.reject.json` |
| `core.asm.form.memory` | `litmus-packages/asm-code/two-memory-operands-of-a-move.reject.json`, `litmus-packages/asm-code/operand-forms-that-fit.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `foundation::arch` gains the enum `Operand` and the logic fns that `asm.operand.form` lists. |
| Contracts, logic and proofs | The conditions of an instruction on its operands are proved by `_`, by opening a closed set of functions. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. The entry is erased, and the instruction is emitted as before. |
| Modules, compilation and caching | None. |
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

**Leave it to the assembler.** Nothing false can be proved that way for an encoding that doesn't exist, but the
message names no source line, and a fault at run time is not caught at all.

## Prior art

Rust's `asm!` and GCC give each operand a constraint, such as `r`, `m` or `i`, and the compiler moves the value
into a form that fits, which RFC 0121 rules out: one line is one instruction. Jasmin checks each instruction
against a table of the forms it has, inside the compiler. Here the table is the contract, so a new
instruction needs no change of the compiler.

## Unresolved questions

[The issue](../../issues/asm-operand-forms-core.md) asks whether these rules are what the owner wants. Nothing here is
built, and the examples have not been run.
