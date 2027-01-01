# 153. Proposed: parts of registers and addresses as arguments (RFC 0153)

**Every rule in this chapter is from
[RFC 0153](../design/rfcs/0153-parts-of-registers-and-addresses-as-arguments.md), which the owner
accepted on 2026-12-26. It is not implemented on main yet.**
[Chapter 121](121-proposed-asm-code.md) says what `rcx.u32()` and the address of `lea` mean in source, and
[chapter 140](140-proposed-asm-core.md) how the core writes asm code. This chapter adds the two arguments
that the core lacks for them, and says how the text of an instruction names a part of a register.

## The arguments

r[core.asm.part]

```
a ::= .. | part U p | part U p # h        the lowest bits of a register, for an instruction
```

In asm code an argument of an instruction, one that jumps included, may have one of these forms. A call
of anything else has none.

- `p` is what a general register of the block holds, a `u64` `t`, and may be read at the call as for a copy
  of it.
- `U` is an unsigned integer type of `b` bits, at most 64, and the parameter is by value and has the type `U`.
- Where `b` is 64 there is no `h`, and the parameter is `t`.
- Where `b` is less, the parameter is `t` with `h : @(t < 2^b)`, and `t mod 2^b` without `h`.

The instruction reads the register before it writes, so the argument takes no part in
[core.check.apart](13-core.md), like the copy of a register. The register keeps what it holds.

`r.u32()`, `r.u16()`, `r.u8()` and `r.usize()` as an input elaborate to the form without a proof, and so
does a register alone for a `usize`. A register alone, as the input of a parameter of a smaller unsigned
type, elaborates to the form with a proof ([asm.operand](121-proposed-asm-code.md)).

r[core.asm.addr]

```
a ::= .. | addr t        an address as a number, for an instruction
```

`t` is a sum as in [core.asm.mem.at](149-proposed-asm-borrowed-memory.md), with the same conditions on its
registers, its scale and its constant. The form stands where `part` may stand, and the parameter is by
value and of the type `Address` that `foundation::arch` declares, which is known by its declaration and
not by its name:

```
pub struct Address { sum: u64 }                 // the field is private

impl Address { pub logic fn get(self: ModelOf<Self>) -> Nat { self.sum } }
```

The parameter is `Address { sum: t mod 2^64 }`. The argument names no place, needs no borrow and gives no
right to memory, and the instruction accesses none through it. It takes no part in `core.check.apart`. No
other argument of an instruction makes an `Address`.

## Revisions

r[asm.instr.text]
This is how the text of an instruction names general registers and addresses.

- `{d}`, for a parameter that is a general register or an `&mut` of one, names the whole register.
  `{d:32}`, `{d:16}` and `{d:8}` name its lowest 32, 16 and 8 bits as the architecture writes them: `eax`,
  `ax` and `al` on x86-64. On aarch64 `{d:32}` is `w0`, and the other two are errors in the declaration.
- `{s}`, for an input of an integer type `T`, names a register at the size of `T`. A size after the name is an error.
- On aarch64 a register for a `T` of 8 or 16 bits is named `w0` too, and its bits above those of `T` may
  hold anything. Only an instruction that ignores those bits, such as `strb` or `uxtb`, has such a
  parameter.
- On riscv64 a register for a `T` of any size is named as a whole, and the same holds for its bits above
  those of `T`. `{d:32}`, `{d:16}` and `{d:8}` are errors in the declaration.
- `{a}`, for an `Address`, is the address in brackets as the architecture writes it, without a size. On riscv64
  it is the register and the constant of the address with a comma between, as `addi` takes them: `sp, 8`.

A place in memory is written as `core.asm.mem.exact` says, and constants and labels as before. On riscv64
a constant is written as a signed number of the width of its type: 4294967295 of a `u32` is `-1`. The text
for vector and mask registers is not given here, and an instruction on them can't be declared yet.

The text and the contract are trusted together: a text with `{d:32}` belongs to a contract that says what
the instruction does with the bits above.

r[core.asm.part.code]
In `core.asm.code`, a runtime argument of an instruction may also be a `part` or an `addr`. What that rule
and `core.asm.mem.code` say of the parts of a register, that they have no form, no longer holds. These have
no form in the core yet, and a program that uses one as an input is refused:

- a general register read as a signed integer, one of 64 bits included, as a `bool` or a `char`, or by
  `r.read<T>()`;
- a part of a vector or a mask register;
- an address whose base is the name of a place.

In [core.asm.exact](140-proposed-asm-core.md), `part` and `addr` emit nothing of their own. The
instruction names the register, or the address, itself. The form of an operand (`asm.operand.form`) that
is a `part` is the one of its register.

r[asm.mem.address.number]
In `asm.mem.address`, "which is this sum in its contract" becomes: whose `a.get()` in the contract is
this sum.
