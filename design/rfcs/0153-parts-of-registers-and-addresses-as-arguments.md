# RFC 0153: Parts of registers and addresses as arguments in the core

- **Status:** accepted
- **Issue:** issues/asm-parts-core.md
- **Supersedes:** none

## Summary

RFC 0121 lets an instruction read the low part of a register, `mov32(&mut rax, rcx.u32())`, and take an
address as a number, `lea(&mut rsi, rsi.index(rcx, 8))`. The core has no form for either (`core.asm.code`),
so both are refused today. This RFC adds two arguments, `part` and `addr`. The owner chose a new kind of
argument for them on a decision card of 2026-12-26.

## Motivation

```
fn low(x: u64) -> (r: u32)
    gives(@(r === x % 4294967296))
{
    asm x86_64 [rcx = x] {
        mov32(&mut rax, rcx.u32());        // mov eax, ecx
        rax.u32()
    }
}
```

Most code for x86-64 uses 32-bit instructions wherever a number fits, since they are shorter and clear the
upper half. `lea` is how it adds without touching the flags, which a loop with a carry relies on.

## Design

### A part of a register

`part u32 p` is the number that the register holds, modulo 2^32. That is always allowed, as in
`rcx.u32()`. A register written alone, `mov32(&mut rax, rcx)`, says that nothing is lost. Its form carries
the proof, `part u32 p # h` with `h: @(t < 2^32)`, and the parameter is then `t` itself:

```
mov32(&mut rax, rcx.u32());        // the parameter is x % 4294967296
mov32(&mut rax, rcx);              // needs x < 4294967296, and the parameter is x
```

So a number that does not fit is an error of the core too, and not only of the type checker.

### The size in the text

The contract of `mov32` says that the upper half becomes 0, and its text has to name `eax` for that to be
true. The text says so, since a `&mut Gpr` has no size of its own:

```
#[instruction("mov {d:32}, {s}")]
trusted "Intel SDM, MOV" fn mov32(d: &mut Gpr, s: u32) gives(@(final!(d) === Set(s)));
```

An input needs no mark. Its type gives the size, so `{s}` with `s: u32` is `ecx`, a constant, or four bytes
of memory.

On aarch64 the smallest name is 32 bits wide. `add w0, w0, w1` with a `u8` in `w1` would add bits that the
contract does not speak of, and the assembler would not object, so the rule says which instructions may
have a parameter that small.

### An address

`lea` computes a sum and reads no memory. Its parameter has a type of its own, so that
`mov(&mut rax, rdi.at(8))`, which would be a load without a right to the memory, is a type error:

```
#[instruction("lea {d}, {a}")]
trusted "Intel SDM, LEA" fn lea(d: &mut Gpr, a: Address) gives(@(final!(d) === Set(a.get())));
```

RFC 0121 writes `Set(a)` in its table. A struct with `get()`, as registers have, needs no rule that turns
an `Address` into a number.

The result is a number and gives no right. An operand that uses it as a base still has to prove that the
sum is the address of the place it borrows.

### Left out

Inputs read as an `i32`, an `i64`, a `bool` or a `char`, and vector and mask registers with their texts. They need the bytes of a value
(`transmute.value`), which the build does not have. A block can already give a smaller unsigned number
as its result, which needs no new form.

## Rules

| Rule | Examples |
|---|---|
| `core.asm.part` | `litmus-packages/asm-code/read-narrower.accept.json`, `litmus-packages/asm-code/read-what-fits.accept.json`, `litmus-packages/asm-code/part-into-its-own-register.accept.json`, `litmus-packages/asm-code/read-drops-by-itself.reject.json` |
| `core.asm.addr` | `litmus-packages/asm-code/address-computed.accept.json`, `litmus-packages/asm-code/address-is-no-number.reject.json`, `litmus-packages/asm-code/address-of-an-unset-register.reject.json` |
| `asm.instr.text` | `litmus-packages/asm-code/read-narrower.accept.json`, `litmus-packages/asm-code/upper-half-is-cleared.accept.json`, `litmus-packages/asm-code/bytes-above-are-unknown.reject.json` |
| `core.asm.part.code` | `litmus-packages/asm-code/read-narrower.accept.json`, `litmus-packages/asm-code/read-drops-by-itself.reject.json` |
| `asm.mem.address.number` | `litmus-packages/asm-code/address-computed.accept.json`, `litmus-packages/asm-code/address-is-no-number.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `foundation::arch` gains the struct `Address`. |
| Contracts, logic and proofs | A register alone, for a smaller type, needs a proof that its number fits. |
| Ownership and permissions | None. Both arguments only read registers. |
| Erasure and runtime behavior | Each is part of the one instruction and emits nothing itself. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | A number that may not fit is reported at the register, with the read that would cut it off, `rcx.u32()`, as the help. |
| Trust model and Lean model | The Lean core gains both arguments. Newly trusted: that a backend writes the register's name at the size asked for. |

## Alternatives

**Only whole registers.** `mov32` would take a `u64` and say `% 2^32` in its contract. The core would not
change, and RFC 0121's signatures for small instructions would, and an operand in memory or a constant for
the same parameter would have the wrong size.

**A conversion before the instruction.** The core would compute the number in its own statement, and each
backend would have to promise that this adds no instruction, which `core.asm.exact` promises for the block.

**One type per part**, such as `Eax`. Two names for one register would need a rule that says they overlap.

## Prior art

Rust's `asm!` names a part in the text, `{x:e}` for `eax`, and warns if a value is smaller than the register
that the text names. GCC has `%k0` in the same place. Neither knows what the instruction then does with the
upper half. Jasmin gives each instruction a size and truncates its inputs by rule, as `part` does.

## Unresolved questions

[The issue](../../issues/asm-parts-core.md) asks whether these rules are what the owner meant. Nothing here
is built, and the examples have not been run. One adversarial review, by reading and with small assembler
files, found nothing false that the two arguments could prove. It found the case of aarch64 above, two
kinds of input that the first draft refused without saying so, and an example that did not test its rule.
All are repaired in this text.
