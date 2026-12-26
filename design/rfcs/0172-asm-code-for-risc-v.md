# RFC 0172: Asm code for RISC-V

- **Status:** draft
- **Issue:** issues/asm-riscv.md
- **Supersedes:** none

## Summary

Asm code can be written for 64-bit RISC-V, as `asm riscv64 [..] { .. }`. Blocks, inputs, contracts, labels and jumps
are those of RFC 0121. This RFC says only what differs: the names of the registers, the shape of an address, and
what the first version leaves out.

## Motivation

RFC 0121 names two architectures. RISC-V is the third that Linux distributions build for with 64 bits and that a
systems language is expected to cover. Its base instruction set is small, so most of it fits in one table.

## Design

```
use foundation::arch::riscv64::{add, addi, bnez, ld, subi};

fn sum(xs: &[u64]) -> u64 needs(@(0 < xs.len())) {
    asm riscv64 [a0 = 0, a1 = xs.ptr(), a2 = xs.len() as u64] {
        let mut i: Nat = 0;                 // logical, so no code
        'next: needs(
            @(matches!(a0, Set(_))),
            @(a1 === Set((xs.ptr().addr() + 8 * i) % 18446744073709551616)),
            @(matches!(a2, Set(_))),
            @(a2.get() + i === xs.len()),
            @(i < xs.len()),
        );
        ld(&mut a3, a1.mem(&xs[i]));
        add(&mut a0, a0, a3);
        addi(&mut a1, a1, 8);
        subi(&mut a2, a2, 1);
        i = i + 1;
        bnez(a2, 'next);
        a0.get()
    }
}
```

**Registers.** They have the names of the calling convention: `a0` to `a7`, `t0` to `t6`, `s0` to `s11`, and `ra`.
Hand-written code uses these, and assemblers print them. A register has one name, so `x10` and `fp` are none.
`zero` has no name either: an instruction for which it matters is a function of its own, such as `li`, `mv`,
`neg` or `bnez`. The platform reserves `sp`, `gp` and `tp`.

**No flags.** A conditional jump compares two registers itself, so its contract speaks of numbers and not of flags:

```
#[instruction("bltu {a}, {b}, {to}")]
trusted "RISC-V ISA, BLTU" fn bltu(a: u64, b: u64, to: Label) -> (taken: bool)
    needs(@(unfold!(only_register(operand!(a)))), @(unfold!(only_register(operand!(b)))))
    gives(@(taken ==> a < b), @(!taken ==> b <= a));
```

**Values of 4 bytes.** `addw` and the others that end in `w` read the lower half of their inputs, and write their
result with its sign in the upper half. The contract says that with a logic fn, `sext32`:

```
addw(&mut a0, a1.u32(), a2.u32());
prove!(a0.get() === sext32((a1.u32() + a2.u32()) % 4294967296));
```

`a0.u32()` is then the sum, as on the other architectures. `a0.get()` is not, where the sum has its highest bit set.
On x86-64 and aarch64 the upper half would be 0, so a version for RISC-V that uses `a0` as an index has to clear it
first, and a proof that forgets it is refused.

**Constants.** An instruction has room for a signed number of 12 bits, and its sign fills the bits above. So as a `u64`
a constant is below 2048, or one of the 2048 highest numbers, which a mask such as `andi(&mut a0, a0, !7)` needs.
`subi(&mut a2, a2, 1)` is the `addi` of the negative constant, a function of its own as `mv` is. `lui` writes the
bits above. `li` is one instruction, for a constant of 12 bits. The assembler's `li` for a larger constant is several
instructions, and is not declared.

**Addresses.** A register and a constant from -2048 to 2047. There is no index: `add` or `sh3add` makes the address first.

**Long jumps.** A conditional jump reaches 4 KiB. For one that goes further, assemblers write the opposite jump over an
unconditional one, without a word. That would be two instructions for one line (`asm.exact`), so the compiler counts
4 bytes for each instruction between, and refuses what could be too far.

**What every CPU has.** The instructions of `rv64gc` ask for no `Has`: it is what 64-bit Linux distributions are built
for. Of these, `foundation::arch::riscv64` first has the integer ones, multiplication and division included. The
instructions of `Zba`, `Zbb` and `Zbs` ask for `Has(Zba)` and so on.

**Left out.** Vectors (`V`), whose length depends on the CPU: RFC 0121 leaves out SVE on aarch64 for the same reason.
Floats, which have registers of their own. The address of a static, which takes two instructions of
which the second refers to the place of the first: it comes in as an input. Tables of labels, which need that
address. Atomic instructions, which come with `foundation::atomic` (RFC 0134).

## Rules

| Rule | Examples |
|---|---|
| `asm.arch` | `litmus-packages/asm-code/riscv-version-left-out.accept.json`, `litmus-packages/asm-code/riscv-in-another-build.reject.json` |

The rules `asm.reg`, `asm.reg.read`, `asm.mem.address`, `asm.label.table` and `asm.exact` get a paragraph for riscv64
and are otherwise as they were. A package case has no way to choose a target, so these paragraphs have no examples, as
those of RFC 0121 for aarch64. The build tests them with programs that it checks for that target and runs in an
emulator. The error for an unknown architecture lists the three:
`litmus-packages/asm-code/arch-unknown.reject.json`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | None beyond the contracts of the new instructions. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | The C backend writes such blocks. The LLVM and Cranelift backends make x86-64 code only, as today. |
| Modules, compilation and caching | One more module in `foundation::arch`. |
| C interoperability | None. |
| Diagnostics | Messages that list the architectures name three. |
| Trust model and Lean model | The declarations of `foundation::arch::riscv64` join `trusted.instructions`. Each is run in an emulator with random operands and compared with its contract. |

## Alternatives

**Numbers as names, `x10`.** It would match aarch64. But code written for RISC-V uses the names of the calling
convention nearly everywhere, and a programmer would have to translate each.

**Both.** Then a register has two names, and `asm.reg` says that it has one.

**`zero` as an operand.** `add(&mut a0, zero, a1)` is `mv`. It would let one function do what several do, but `zero` is
no place: what is written to it is lost. The constant 0 can't stand for it either, since an instruction that takes a
register there takes no constant.

**The assembler's `li` for every constant.** It is convenient, but one line would be up to eight instructions.

## Prior art

Rust, C and Zig take RISC-V assembly as text with either kind of name. Jasmin supports RISC-V with 32 bits, with the
names of the calling convention.

## Unresolved questions

None.
