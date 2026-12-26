# 153. Proposed: parts of registers and addresses as arguments (RFC 0153)

**Every rule in this chapter is proposed by
[RFC 0153](../design/rfcs/0153-parts-of-registers-and-addresses-as-arguments.md) and is not in force.**
[Chapter 121](121-proposed-asm-code.md) says what `rcx.u32()` and the address of `lea` mean in source, and
[chapter 140](140-proposed-asm-core.md) how the core writes asm code. This chapter adds the two arguments
that the core lacks for them, and says how the text of an instruction names a part of a register.

## The arguments

r[core.asm.part]

```
a ::= .. | part U p | part U p # h        the lowest bits of a register, for an instruction
```

In asm code an argument of an instruction may have one of these forms. A call of anything else has none,
and neither has a `branch` or a `goto`.

- `p` is what a general register of the block holds, a `u64` `t`, and may be read at the call as for a copy
  of it.
- `U` is an unsigned integer type of `b` bits, at most 64, and the parameter is by value and has the type `U`.
- With `h : @(t < 2^b)` the parameter is `t`. Without `h` it is `t mod 2^b`.

The instruction reads the register before it writes, so the argument takes no part in
[core.check.apart](13-core.md), like the copy of a register. The register keeps what it holds.

`r.u32()`, `r.u16()`, `r.u8()` and `r.usize()` as an input elaborate to the form without a proof. A
register alone, as the input of a parameter of a smaller unsigned type, elaborates to the form with one
([asm.operand](121-proposed-asm-code.md)).

r[core.asm.addr]

```
a ::= .. | addr t        an address as a number, for an instruction
```

`t` is a sum as in [core.asm.mem.at](149-proposed-asm-borrowed-memory.md), with the same conditions on its
registers, its scale and its constant. The form stands where `part` may stand, and the parameter is by
value and of the type `Address` that `foundation::arch` declares, which is known by its declaration and
not by its name:

```
pub struct Address { sum: u64 }        // the field is private; `a.get()` is it in logical code
```

The parameter is `Address { sum: t mod 2^64 }`. The argument names no place, needs no borrow and gives no
right to memory, and the instruction accesses none through it. It takes no part in `core.check.apart`. No
other argument of an instruction makes an `Address`.

## Revisions

r[asm.instr.text]
In the text of an instruction, `{d}` for a parameter that is a register, or an `&mut` of one, names the
whole register. For a general register `{d:32}`, `{d:16}` and `{d:8}` name its lowest 32, 16 and 8 bits, as
the architecture writes them: `eax`, `ax` and `al` on x86-64. On aarch64 `{d:32}` is `w0`, and the other two are errors. For
an input, `{s}` alone is written, and a register there is named at the size of the parameter's type `T`;
on aarch64 a `T` of 8 or 16 bits is named as `w0` too. For an `Address`, `{a}` is the address in the
brackets that the architecture writes, without a size.

The text and the contract are trusted together: a text with `{d:32}` belongs to a contract that says what
the instruction does with the bits above.

r[core.asm.part.code]
In `core.asm.code`, a runtime argument of an instruction may also be a `part` or an `addr`. This also
replaces "the parts of a register" in the list of `core.asm.mem.code`. These have no form in the core
yet, and a program that uses one is refused: a part read as a signed integer, a `bool` or a `char`, or
by `r.read<T>()`; a part of a vector register; and an address whose base is the name of a place.

In [core.asm.exact](140-proposed-asm-core.md), `part` and `addr` emit nothing of their own. The
instruction names the register, or the address, itself.

r[asm.mem.address.number]
In `asm.mem.address`, "which is this sum in its contract" becomes: whose `a.get()` in the contract is
this sum.
