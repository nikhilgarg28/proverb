# 121. Proposed: asm code (RFC 0121)

**Every rule in this chapter is proposed by [RFC 0121](../design/rfcs/0121-asm-code.md), which
awaits the owner. None is accepted or implemented.** It uses the bytes of a value from chapter 111
(RFC 0111, proposed), the labels of chapter 97 (RFC 0097, draft) and the memory rights of [chapter
82](82-proposed-machine-model.md). The revisions at the end say what changes in other chapters. The
open choices are on [asm-code](../issues/asm-code.md).

*Asm code* is the inside of an `asm` block and the body of an `asm fn`. An
*instruction* is an `asm fn` that `std::arch` declares for one machine
instruction.

## Syntax

r[syntax.asm]
`asm` is a keyword. It begins a block, and it stands before `fn`:

```
asm-block   = `asm` `{` statement* expr? part* `}`
part        = lifetime parameters? needs? block
            | lifetime `[` name `]` parameters? needs? `=` `[` target,* `]` `;`
jump        = `jump` lifetime (`[` expr `]`)? args? hints? (`using` expr)? `;`
target      = lifetime args? hints?
function    = (`trusted` string)? (`logic` | `extern` | `asm`)? `fn` ..
```

Here `parameters` and `args` are lists in parentheses, and `hints` is a list after `#`
(`syntax.expr.call`). The body of an `asm fn` may have parts too. An `asm` block is an expression
wherever a block is one, and needs no `;` as a statement. It runs, so it is an error in logical
code. An `asm fn` is declared where a function is, but not in a trait or an `impl`. `jump` is a
keyword in asm code only.

Inside an `asm` block `cpu` is the registers (`asm.cpu`), whatever else has that
name, and declaring it there is an error. Elsewhere it is an ordinary name.

## What asm code contains

r[asm.code]
The parts of asm code that run are these and no others:

- a call of an `asm fn`, as a statement or as `let () # (h) = f(..);`, which names what
  it proves (`fn.contract.explicit`);
- a move between a register and a frame place (`asm.move`);
- a declaration of stack data (`asm.stack`);
- `let a = &p;` and `let a = &mut p;` for a register `p`, which name it (`values.alias`) and emit
  nothing;
- `if`, `loop` and `while`, whose tests are conditions (`asm.cond`), with `else`,
  `break`, `continue`, blocks `{ .. }`, and labels on loops and on blocks (`asm.flow`);
- `jump`, and the parts that it goes to (`asm.label`);
- in an `asm fn`, `return;`, which goes to the end of its body;
- in an `asm` block, its value (`asm.block`).

Any other code that would run is an error that names the construct: an
operator, a call of another function, a `match`, a `for`, a `using`, a `?`, an
assignment from one ordinary place to another, a closure, an `asm` block in asm
code. So nothing is ever dropped, allocated or called by asm code.

r[asm.proof]
Logical code may stand in asm code wherever it may stand in a function's body:
logical `let`s and kept bindings, proofs and proof steps such as `prove`, and calls of
logic fns and of erased functions (`fn.erase`). It emits nothing. A register named in
logical code is the union that it is there (`logic.capture`), as a place's name is its
value. `gives` and kept bindings of a loop mean what they do in ordinary code.

## The architecture

r[asm.arch]
`std::arch` has one module for each architecture: `std::arch::x86_64`, and
`std::arch::aarch64` for little-endian targets. It declares the
registers and their types, the instructions, and the logic fns that their
contracts use. Its general registers are 8 bytes wide, as `usize` is. The module exists only in a
build whose target has that architecture. In a build for any other target an `asm` block or
an `asm fn` is an error.

In asm code and in the signature of an `asm fn`, a name that is not found otherwise
(`mod.names.lookup`) is looked up in the module of the build's architecture, and after it in
`std::arch`. So asm code needs no `use` for instructions and register types. There `Set` and `Unset`
alone are the variants of the register or the `Mem` that is written or compared. A declaration of
the program comes first, as always, so a new instruction in `std` never changes a program. A path
names an instruction that such a declaration hides. Asm code cannot call an ordinary function that
runs, so the name of a call there passes over one: a function `add` of the program hides nothing.

Code for one architecture is selected with `#[cfg(target_arch = "..")]`, as other
declarations and statements are. Without it, it is refused in other builds at the first name
that they lack.

r[asm.arch.has]
`Has(F)`, in each architecture's module, is the proposition that the CPU which runs the program has
the feature `F` and that the operating system supports it. It is the same during the whole run. An
instruction that not every CPU of its architecture has lists `@Has(F)` in its `needs`. That covers
the registers that not every CPU has, such as `xmm16` and `k1`: only an instruction that has it can
write them. There are two ways to prove it:

- the functions `has_f()` of the module test it at run time:
  `fn has_avx2() -> (r: bool) gives(@(r ==> Has(Avx2)))`;
- where `cfg(target_feature = "f")` holds, `Has(F)` is a known fact everywhere
  (`logic.hole.fact`).

With `Has(F)`, `Has(G)` is known too for each feature `G` that `F` includes.

```
use std::arch::x86_64::has_avx2;
fn sum(xs: &[u32]) -> (r: u32) {
    if has_avx2() { return sum_avx2(&xs); }    // `sum_avx2` needs(@Has(Avx2))
    sum_plain(&xs)
}
```

## Registers

r[asm.cpu]
Each architecture's module declares its registers as ordinary types:

```
#[derive(Copy)] pub union Gpr<R: General> { Unset, Set(u64) }       // rax to r15, x0 to x30
#[derive(Copy)] pub union Vector<R: Wide> { Unset, Set([u8; 64]) }  // [u8; 16] on aarch64
#[derive(Copy)] pub union Mask<R: Opmask> { Unset, Set(u64) }       // k0 to k7 of AVX-512
#[derive(Copy)] pub union Flag<R: Status> { Unset, Set(bool) }
pub struct Flags { pub carry: Flag<Carry>, pub zero: Flag<Zero>, .. }
pub struct Cpu { pub rax: Gpr<Rax>, pub rcx: Gpr<Rcx>, .., pub xmm0: Vector<Xmm0>, .., pub flags: Flags }
```

`Rax`, `Rcx` and so on are empty structs that name the registers, so each register has a type of its
own. `General`, `Wide`, `Opmask` and `Status` are the traits of those names, with a constant
`NUMBER`: the register's number in its machine code. The module's four unions, `Flags` and `Cpu` are
its *register types*.

`Set(x)` says that the register holds the bits `x`, and `Unset` that the program may not count on
what it holds. Neither exists at run time (`types.union`).

`cpu` is a place of type `Cpu`. The ordinary rules for the fields of a struct hold for it. When an
`asm` block starts nothing is known of what its registers hold, and when it ends `cpu` is gone.

A register that asm code may not use has no field: the stack pointer, the program
counter, segment and control registers, and any register that the platform
reserves, such as `x18` on aarch64. A register has one field, whatever part of it
an instruction uses: `eax` and `al` are parts of `cpu.rax`, and `ymm0` is
`cpu.xmm0`.

r[asm.cpu.only]
The compiler has to know at each point which register is meant. So a place of a register type that
exists at run time is `cpu`, a part of it, a parameter of an `asm fn`, or an alias of one of these,
and nothing else that exists at run time has a type that holds a register type, written or inferred.
Nor does a type argument of a function that runs hold one. In logical code a register type is a type
like any other.

```
let saved = cpu.rax;          // reject: this would need an instruction that nobody wrote
let mut saved: u64;
mov_mem(&mut saved, cpu.rax); // accept: a store to the stack
```

r[asm.reg.read]
These read a register `r` and emit nothing:

| Read | Is |
|---|---|
| `r.get()` | all that `r` holds: a `u64`, a `bool` for a flag, all bytes for a vector register |
| `r.read<T>()` | the `T` in its lowest bytes, lowest first |
| `r.u32()`, `r.i64()`, `r.f64()`, .. | `r.read<T>()` for the primitive type `T` of that name |
| `r.ptr(p)` | the pointer `p`, a logical value of type `Snap<Ptr<T>>` |

`T` is an integer, `bool` or `char` for a general or a mask register, and a float, or an array of
integers or floats, for a vector register, of at most the register's size. A read that runs needs
`r` to be `Set`, and one as a `bool` or a `char` a proof that the bytes are one. `r.ptr(p)` is for a
general register and needs `r === Set(p.addr())`, so it gives back a pointer that the program can
already name. Nothing else makes a pointer of a number.

The value is what `transmute` gives for the bytes (`transmute.value`). It evaluates, for an integer
type of `b` bits and the number `x` that `r` holds, to `x % 2^b`, less `2^b` where the type is
signed and that is at least `2^(b-1)`.

The reads stand

- as an input of an instruction (`asm.operand`), except `ptr`;
- where a value leaves asm code (`asm.move`, `asm.block`);
- in logical code, except `ptr`. There a read of an `Unset` register, and one as a `bool` or a
  `char` that is none, is a value that nothing is known of.

```
mov32(&mut cpu.rax, 7);             // the upper half is 0 now: cpu.rax === Set(7)
add(&mut cpu.rcx, cpu.rax);         // accept: reads all 8 bytes
mov32(&mut cpu.rdx, cpu.rcx);       // reject: nothing proves that this number fits in a u32
mov32(&mut cpu.rdx, cpu.rcx.u32()); // accept: its low half
add(&mut cpu.rcx, cpu.r9);          // reject: nothing proves that r9 is `Set`
```

r[asm.reg.facts]
What a register holds is a value of an ordinary type, so facts about it follow the ordinary rules: a
write is a new version of the place (`logic.version`), a fact about `cpu.rax` outlives a write to
`cpu.rcx`, and a join, the top of a loop and its exits keep what `elab.join`,
`logic.kept.loop` and `logic.facts.loop-exit` say. A loop that carries registers from round to
round keeps a fact about them:

```
let mut regs: @(cpu.rdi === Set(at) && cpu.rcx === Set(left)) = _;
```

For a register or a `Mem` `r`, a fact `r === Set(e)` is a known value (`logic.hole.goal`), with
which `r.get()` evaluates to `e`. A hole proves the goal `r === Set(e)` also by proving `matches!(r,
Set(_))` and `r.get() === e`.

## Moves

r[asm.move]
A *frame place* is a local variable or a by-value parameter of the function that contains the block,
stack data (`asm.stack`), or a field, or an element at a constant index, of one of these. An `asm
fn` has only its own stack data.

`r = Set(e);` puts a number into a general register `r`, which is a field of `cpu`, a name of one,
or a parameter. `e` is one of

- a constant expression of type `u64`;
- `x`, `x as u64` or `x.transmute()` for a frame place `x` of at most 8 bytes, where the conversion
  is one that proves its own value or whose proof is given as elsewhere, and any chain of these;
- `x.addr()` for a frame place `x` of type `Ptr<T>`, and `p.ptr().addr()`, the address of a place
  `p` (`asm.mem.address`), whose indices are constant. It is `addr!(p)`;
- `s.len() as u64` for a slice `s`.

In an `asm fn`, `p` and `s` are its stack data or a static, since a right to memory has no form at
run time.

`v = Vector::of(x);` puts a frame place `x` of type `f32` or `f64`, or a constant of one of these
types, into a vector register. Then `v` is `Set`, `v.read<T>()` is `x`, and nothing is known of the
bytes above it.

`x = e;` stores a read `e` of a general register, or one of at most 16 bytes of a vector register,
in a frame place `x`, under the rules for any assignment.

A move changes no other register and no flag. The compiler chooses the instructions that make it:
usually one, none where the value is there already, and more for a large constant. No other
assignment to a register is one: `cpu.rax = cpu.rcx;` is an error that names `mov`. A larger value,
and one behind a reference or an index that is not constant, goes in and out through a memory
operand of an instruction.

r[asm.stack]
`let mut s: T;` in asm code, where `T` is plain, has bytes and is not a borrow, declares stack data:
room in the frame of the function that contains the asm code. It emits nothing. `let mut s: T = e;`
also stores `e`, which is a read of a register, or a constant that the architecture stores without
another register.

Stack data is read only where it has been written, as any local. The fields of a struct, and the
elements of an array at constant indices, count one by one, and a range with constant ends counts as
its elements. An element at another index, and a range with other ends, may be written at any time,
and read when every element of the array has been written so.

## Blocks

r[asm.block]
The value of an `asm` block is what follows its last statement: nothing, a read that `asm.move`
could store, stack data, a logical value or a proof, or a tuple of these.

Asm code uses the surrounding function's locals and parameters under the
ordinary rules for borrowing and assignment: plain frame places in moves and as operands,
and any place, plain or not, lent as the right to memory (`asm.mem.right`).

Control leaves a block only at its end. A `return` or `?` in it, and a
`break` or `continue` of a loop outside it, are errors.

To the code around it, a block changes the registers and flags that it or the functions it
calls take by `&mut` or move into, the places it assigns or lends by `&mut`, and
nothing else.

r[asm.block.facts]
What is known at a block's end about its value, and about things that the block does not change, is
known outside, as for any block. Where such a fact names a register or a flag, it stands for what
that held. A fact that names a variable or memory that the block changed ends with the block. A
block passes such a fact on as a proof in its value, whose type may name variables that the block
has set by its end:

```
let low: u64;
let high: u64;
let h: @(low + high * 18446744073709551616 === a * b) = asm {
    ..
    low = cpu.rax.get();
    high = cpu.rdx.get();
    _
};
```

## `asm fn`

r[asm.fn]
An `asm fn` is called only from asm code. It is not a value, and has no address. Its
parameters are

| Parameter | Is |
|---|---|
| `&mut R`, `&R` for a register type `R` | registers |
| `&mut Mem<T>`, `&Mem<T>` | a place in memory (`asm.operand.memory`) |
| `&U`, `&mut U` for another type `U` | the right to memory, as in `asm.mem.right`, which has no form at run time |
| a logical type | a logical value |

and, for an instruction only,

| Parameter | Is |
|---|---|
| `R` for a register type `R` | registers that it reads before it writes |
| `T` for a type that a register can be read as | an input (`asm.operand`) |
| `Address` | an address (`asm.mem.address`) |

It may have type, const and logical parameters. `Gpr<D>` with a type parameter `D: General` is any
general register, chosen by each call. In the type of a parameter the name of a register union
alone, as in `&mut Gpr`, stands for this, with a type parameter of its own. An `asm fn` has no
result, unless it is a condition (`asm.cond`).

The body is asm code. It sees the registers of its signature under the names given there and no
others, so `cpu` is there only as a parameter of type `&mut Cpu` or `&Cpu` with that name. It is
checked once, against the signature. A module's spec may leave it out, as that of any function
(`mod.spec.items`). In the body, two registers taken by parameters are different if one of the two
is taken by `&mut`, and otherwise may be the same.

```
asm fn mul_add(acc: &mut Gpr, hi: &mut Gpr, t: &mut Gpr, b: &Gpr)
    needs(a: &Gpr<Rdx>, f: &mut Flags, @Has(Bmi2),
          @matches!(acc, Set(_)), @matches!(a, Set(_)), @matches!(b, Set(_)))
    gives(@matches!(final!(acc), Set(_)), @matches!(final!(hi), Set(_)))
{
    mulx(&mut hi, &mut t, b);
    add(&mut acc, t);
}
```

`t` is a scratch register: `gives` says nothing of it, so the caller cannot read it. The same holds
for the flags.

r[asm.fn.needs]
An entry of a register type, or of `&` or `&mut` of one, in the `needs` of an `asm fn` is a register
that the call does not write out. It is found by its type, as every entry is (`fn.contract.find`),
among

- the aliases of registers in scope, where the last one that names the register is used;
- the fields of `cpu` and of a `Flags`;
- the parameters of the surrounding `asm fn`.

Register types need not be `Fungible` for this: there is one register of each, so a call cannot find
a wrong one. If there is none, the error says which register the signature lacks. The register must
be free for the entry's mode, as if it were passed in parentheses. A list after `#` passes over
these entries.

```
let a = &mut cpu.rax;
mul(cpu.rcx);               // accept: reads and changes `a`, and changes rdx and the flags
let d = &cpu.rdx;
mul(cpu.rcx);               // reject: `mul` changes rdx, which `d` holds by `&`
```

r[asm.fn.expand]
A call of an `asm fn` stands for its body: the body's instructions are placed where the call is,
with the call's registers and places in place of the parameters. There is no call instruction, no
frame and no copy, so it takes no inlining hint. Its stack data is in the frame of the function that
contains the asm code.

An `asm fn` whose body calls itself is an error. One that would expand to itself through others
has no code, so a program that calls it is refused when its code is made.

A call that satisfies the signature fails in the expansion only where it could not be known at the
declaration: a place or a static too far off, or a jump too long, for the instruction (`asm.exact`),
and an address with a const parameter in it (`asm.mem.address`). The error names the call and the
instruction.

## Operands

r[asm.operand]
An input of type `T` of an instruction is written as one of

- a read of a register, such as `cpu.rcx.u32()`;
- a register alone, by any of its names. For a vector register, and where `T` is an integer as large
  as the register, it stands for `.read<T>()`. For a smaller unsigned `T` it does too, and takes a
  proof that the register's number is less than 2 to the power of the bits of `T`. For any other `T`
  it is an error;
- a frame place, or a `Mem` parameter, which has to be `Set`: `y`, `s[0]`. The instruction reads it
  in memory;
- a memory operand, `a.mem(&p)` (`asm.mem.right`);
- a constant expression of type `T`. For an unsigned `T` of `b` bits, `-n` with
  a literal `n` from 1 to `2^b` is one too, and is the number `2^b - n`.

A place in memory has the size of `T`, and its bytes are read as a `T` under the conditions of
`asm.mem.right`. In the contract the parameter is the value read. An input emits nothing by itself.

r[asm.operand.memory]
An instruction that writes to memory takes the place as a `&mut Mem<T>`. `Mem` is a union as the
registers are:

```
#[derive(Copy)] pub union Mem<T: Copy> { Unset, Set(T) }
```

The argument is `a.mem(&mut p)`, a frame place `&mut s[0]`, or a parameter of this type. It is
`Set(v)` where the place has a value whose bytes are those of `v`, and nothing is known of it where
the place, or a part, has no value. Only a frame place may be lent so without one. After the call
the program has to prove that `final!(d)` is `Set(v)`, and the place has the value whose bytes are
those of `v`, under the condition of `asm.mem.right` for a write. Without that proof a frame place
has no value, and for any other place it is an error.

For a place of type `Ptr<U>` the program names the pointer that it holds after the call, as for a
register: `a.mem(&mut p).ptr(snap!(q))` is a `&mut Mem<u64>`, and `final!(d) === Set(q.addr())` is
what has to be proved.

An `asm fn` with a body may also take a `&Mem<T>`, whose argument is `a.mem(&p)` or `&s[0]`.

An instruction with a form for a register and one for memory is two functions, `add` and `add_mem`.

r[asm.operand.form]
`operand!(s)`, for an input or a `Mem` parameter `s`, in asm code and in the signature of an `asm
fn`, says how it stands in the instruction. It is a logical value of the enum `std::arch::Operand`:

| Value | For |
|---|---|
| `Register(n)` | the register of number `n` in its class |
| `Memory(a)` | a place in memory at the address `a` |
| `Constant(c)` | a constant whose value is `c` |

Where an instruction cannot encode every operand that its types allow, or faults on some, its
`needs` says so, with a logic fn of `std::arch` over these values:

- `imm32(operand!(s))`: a constant `s` is a 32-bit number after sign extension;
- `no_constant(operand!(s))` and `no_memory(operand!(s))`;
- `aligned(operand!(s), 16)`: in memory, the address of `s` is a multiple of 16.

For a register of type `Gpr<D>` or `Vector<D>`, a proposition about `D::NUMBER` does the same:
`@(D::NUMBER < 16)`, as the older vector encodings need, or `@(B::NUMBER === A::NUMBER + 1)` for two
in a row.

They are proved as any proposition, mostly by evaluating them.
`operand!(s)` goes with the name `s`, as an address does (`asm.mem.address`), and is no function of
the value: two operands with one value have forms of their own.

```
add(&mut cpu.rax, 0x1_0000_0000);   // reject: `imm32` is false
```

r[asm.operand.order]
An instruction computes its addresses and reads its inputs before it writes. A read of a `Copy`
value ends with its expression (`values.exclusive.extent`), so an input, an address and a register
taken by value may name a register that the instruction writes: `add(&mut cpu.rax, cpu.rax)` and
`mov(&mut cpu.rdi, cpu.rdi.at(8).mem(&n))` are accepted. The base of an address that is written back
(`asm.mem.address`) is taken by `&mut`.

An `asm fn` with a body takes registers by `&` and `&mut` only, since its body may read them at any
point. Passing it one register both ways is an ordinary borrow error. The registers in the address
of a `Mem` argument are held by `&` for such a call.

The registers and places taken by `&mut` in one call, implied ones included, are
different (`values.exclusive`).

## Memory

r[asm.mem.address]
A place in memory has an address, which is fixed for as long as the variable or the loan lasts.
`addr!(p)`, in logical code, is this address, a `Nat`. It is a number that goes with a name and is
no function of the value there, so `a === b` says nothing about `addr!(a)` and `addr!(b)`. It does
not use `p`, which may be lent, moved out, or without a value.

`p` is one of these names, if it exists at run time, or a part of one:

- a local variable, a by-value parameter, stack data or a static;
- a parameter taken by `&` or `&mut` that is in memory, or an alias of a place in memory. One whose
  type is a tuple may be a tuple of places that lie apart (`values.place.tuple`), so it is no such
  name. Its components are, each for itself, and so on inwards.

A part is reached by fields, and by elements and ranges of arrays and slices. An index or a range
owes its bounds, as in `asm.mem.right`. Every other name is a value and has no address, so `addr!`
of it is an error: a result, a logical variable, a parameter of a logic fn, a register.

An alias of such a name or a part of one has the address of that place. So does a parameter that
such a place is lent for, if the signature speaks of its address or a part's: the call then passes a
pointer to the place, never a copy. To alias or to lend a tuple is to do so with each component. Any
other alias or parameter has an address of its own, a new number for each binding and each call, and
may be a copy (`values.modes.meaning`). So it is for what an accessor lends, a constant, a
temporary, a tuple of places lent for a type parameter, what a pattern finds in an enum, and what a
closure captures.

In the signature of a function or of a closure type, results and proof parameters included, `p` is a
parameter taken by `&` or `&mut`, a static, or a part of one.

`addr!(p)` evaluates to the address of its name plus the way to the part:

- `i * size_of<T>()` for the element `i`, or a range from `i`, of a slice or an array of `T`;
- the offset of a field of a struct or a tuple: what `offset_of!` evaluates to where that is defined
  (`layout.offset`), and otherwise a number that depends on nothing but the type and the field.

`linear` has these facts, and no others, about each address and offset that then stands anywhere in
the goal or a reached fact:

- for the address `x` of a name of `n` bytes, or of what is lent or aliased without a name, `0 < x`
  and `x + n + 4096 <= 2^64`. Where `linear` proves the goal `0 < n` there without any fact of this
  sentence, also `4096 <= x` and `x % a === 0`, with `a` the alignment of its type;
- for an offset `k` that is no numeral, of a field of `m` bytes in a type of `n` bytes, `k + m <= n`
  and `k % a === 0`, with `a` the alignment of the field's type.

In these facts a slice or an array of `T` has its length times `size_of<T>()` bytes and, where
`linear` proves that number above 0, the alignment of `T`. A `str` has its length in bytes.

The 4096 bytes at each end of memory let a pointer step past an end without wrapping round.

```
fn fold(xs: &[u8]) -> u64
    needs(@(addr!(xs) % 32 === 0), @(xs.len() === 32));     // the caller has an aligned buffer

let at = asm { cpu.rax = Set(xs.ptr().addr()); cpu.rax.get() };
if at % 32 == 0 && xs.len() == 32 { return fold(&xs); }     // one way to have one; `align` is another
```

An *address* is written as

- a base: a general register, or the name of a static or, on x86-64, of a frame place;
- then at most one `.index(r, k)`, which adds `r * k` for a general register `r` and a constant `k`.
  On x86-64 a static takes none;
- then at most one `.at(n)`, which adds a constant `n`, which may be negative.

A register in an address has to be `Set` and stands for its number. The sum is computed modulo 2^64.
On aarch64, `.post(n)`, `.post(r)` and `.pre(n)` on a base also write the new address back into the
base register, which is then `Set` to it. The access is at the old address for `.post`, and at the
new one for `.pre`. Such an operand takes the base by `&mut`, and only an instruction may be given
one.

An address that the instruction cannot encode, such as a scale that the architecture lacks or a
constant out of its range, is an error where it is written. In a call of an `asm fn` with a body
on aarch64, where the ranges differ between instructions, an operand's address is a base alone.

An instruction that uses an address without a right to the memory there, such as `lea`, takes it as
a parameter of type `Address`. An address in a register is a number like any other. It becomes a
`Ptr` again only by `r.ptr(p)` (`asm.reg.read`).

`p.ptr()`, for a place `p` with an address that is a slice or has bytes, is a `Ptr` to it, of the
element type for a slice or an array, with no permission. `q.addr()`, for a value `q` of type
`Ptr<T>`, is the number that the pointer is, as a `u64`. At run time both stand in asm code only
(`asm.move`), and `p.ptr().addr()` is `addr!(p)`. Whether `p` has bytes is counted as in the facts
above, and takes a proof where it depends on a parameter of the function.

r[asm.mem.right]
`a.mem(&p)` and `a.mem(&mut p)` are the memory at the address `a`, which is the place `p`: behind a
borrow, in a frame place or in a static. The address alone gives no right to it. `&p` or `&mut p` is
an ordinary borrow for the call, and it is what allows the read or the write. The operand carries
that mode, so it takes no mark of its own. An index or a range in `p` is a logical expression, whose
bounds are proved as in logical code, and `p` contains no call but `g.get` below.

A memory operand for a `T` needs two proofs, which `_` finds or `#` gives:

- `a === addr!(p)`;
- `p` has the size of `T`. For a range that is its length times the element's size, and the range
  then counts as an array.

A read takes the bytes of `p` as a `T`. A write leaves in `p` the value that has the bytes of the
`T`. A `Ptr` `q` is read as the `u64` `q.addr()`, and written as `asm.operand.memory` says. Where
the types are the same, or both are integers, there is nothing to prove. Otherwise each is under the
condition of `transmute.value`, and for a write the call's own `gives` may prove it. Every read
needs `p` to have a value. `a.mem(&p)` is an input or a `&Mem<T>`, and `a.mem(&mut p)` a `&mut
Mem<T>` (`asm.operand.memory`).

A permission to memory stands for the place it leads to: for a `Grant<T, l, f>`, `a.mem(&g)` and
`a.mem(&mut g)` are the cell that `g.get` and `g.get_mut` lend, under what these need
(`heap.grant`), with `a === l.addr()`. The one call that `p` may contain is `g.get(q)` or
`g.get_mut(q)`, for a part of the cell: `a.mem(&g.get(q).next)`. In asm code what it lends has the
address `q.loc().addr()`, also as an argument of an `asm fn`.

`l.addr()`, a logic fn of `foundation::mem`, is the address of the cell at a location `l`. It is a
function of `l`, so equal locations have equal addresses. `l.elem<T>(i).addr()` evaluates to
`l.addr() + i * size_of<T>()`, and `q.addr()` for a `Ptr` `q` is `q.loc().addr()`. The facts of
`asm.mem.address` hold for the cell of a `Grant` in scope, at the type of the `Grant`, also where
the location is written as the `q.loc()` of its `get`, and for no other location. An operand with
neither a borrow nor a permission does not exist.

```
mov(&mut cpu.rax, cpu.rdi.index(cpu.rcx, 8).mem(&xs[i]));   // mov rax, [rdi+rcx*8]
mov(&mut cpu.rax, cpu.rdi.mem());                           // reject: no right to that memory
```

## Conditions and control flow

r[asm.cond]
A *condition* is an instruction declared with a result, `-> (b: bool)`: a
conditional jump, which reads flags or a register, and whose opposite the architecture has too. It
stands only as the whole test of an `if` or a `while`, or there after one `!`. In a branch its
`gives` is known, with `true` or `false` in place of `b`. `if h: c()` names that proof.

```
cmp(cpu.rdi, cpu.rsi);
if below() { mov(&mut cpu.rax, 1); }        // jae past the mov
```

r[asm.flow]
Control flow in asm code becomes these jumps, with the code in the order it is written. What emits
nothing does not count in these forms: logical code, a name for a register, a declaration without a
value, plain braces, and an `else` with nothing else in it. A call of an `asm fn` and a move always
count, even one that emits nothing. Where several rows fit, the last one does:

| Written | Becomes |
|---|---|
| `if c { A }` | a jump past `A` if not `c`; `A` |
| `if c { A } else { B }` | a jump to `B` if not `c`; `A`; a jump past `B`; `B` |
| `if c { break; }`, and the same with `continue`, a label, `return` or `jump` | a jump there if `c` |
| `loop { A }` | `A`; a jump to its top |
| `'l: { A }` | `A`, in which `break 'l` is a jump to its end |
| `while c { A } else { B }` | a jump to `B` if not `c`; `A`; a jump to the top; `B` |
| `loop { A if c { B } }`, where no path reaches the end of `B` or starts the loop's next round | `A`; a jump to the top if not `c`; `B` |

A jump that is never reached, and one to the instruction that comes next, are left
out, until there is none. A statement that no path reaches is an error, as elsewhere
(`ops.reachable`).

A label on a block gives forward jumps to one point. The block has no value, `continue` does not
name it, and a `break` without a label is not about it. Its end is a join of the paths there, as
after an `if`: a fact found on only some of them needs a kept binding. The rules of chapter 97
on a loop's label and on `break` (`ops.loop.label`, `.distinct`, `.unused`, `.break`) hold for
it too.

r[asm.label]
After its statements an `asm` block, and the body of an `asm fn`, may have *parts*, each with a
label and a contract of its own:

```
asm {
    cpu.rax = Set(0);
    cpu.rcx = Set(n);
    jump 'test(0, n);

    'top(a: Nat, c: Nat)
        needs(@(cpu.rax === Set(a)), @(cpu.rcx === Set(c)), @(0 < c), @(a + 2 * c + 2 === 2 * n))
    {
        add(&mut cpu.rax, 2);
        jump 'test(a + 2, c);
    }

    'test(a: Nat, c: Nat)
        needs(@(cpu.rax === Set(a)), @(cpu.rcx === Set(c)), @(0 < c), @(a + 2 * c === 2 * n))
    {
        dec(&mut cpu.rcx);
        if not_equal() { jump 'top(a, c - 1); }
        cpu.rax.get()
    }
}
```

The parameters of a part are logical, so they emit nothing. Its `needs` holds propositions. The
labels of a block are distinct from each other and from those of its loops and blocks. They are in
scope in the whole block and nowhere else. A part that no jump and no table names is an error.

`jump 'l(e, ..);` goes to the part `'l`. It proves the `needs` of `'l` for these arguments, as a
call does, with `_` or a list after `#`. No path goes on after it. It may stand in an `if`, a loop
or a labelled block, which it leaves.

A block with parts ends its statements with a jump or with its value. So does the body of each part,
and all values have one type. In an `asm fn`, `return;` or the end of the body stands for the value.

r[asm.label.check]
A part is checked once, on its own, whatever jumps to it. In scope are its parameters, the names in
scope where the block starts, and the stack data that the block's statements declare outside braces.
These are known at its start, and nothing else:

- its `needs`;
- what is known where the block starts about things that the block does not change.

What the block changes counts all its statements and parts (`asm.block`), and the registers that
jumps through a table change. In an `asm fn` the parameters are such names, and what is known where
the block starts is the `needs` of the function.

A frame place, or a part of one, has a value at the start of a part if it has one at each jump
there. Every alias and every loan made inside the block has ended.

That a program ends is not proved, as for a loop.

r[asm.label.code]
The parts stand in the order written, after the code of the statements. A `jump` is one jump
instruction, and none to the part that comes next. Where a statement list or a part ends with the
block's value, the moves that take the value out stand there, and then a jump to the block's end,
unless it is the last part.

r[asm.label.table]
A part may be a *table* of parts that have code:

```
'op[i](pc: Nat) needs(@(cpu.rsi === Set(pc)), ..) = ['add(pc), 'sub(pc), 'stop(pc)];
```

`jump 'op[r](e, ..) using t;` goes to the part at the place in the table that the general register
`r` holds. `t` is a general register that the jump changes. It is not `r`, nothing is known of what
it holds afterwards, and it must be free. The jump proves that `r` is `Set`, that its number is less
than the length of the table, and, after the change of `t`, the `needs` of the table for this number
and these arguments.

The table is checked once: for each place `k` the `needs` of the part there, for the arguments
written, are proved from what is known at the start of the table (`asm.label.check`) with `k` for
`i`. A table stands for no code. A jump through it is these instructions, with the addresses of the
parts in memory that the program cannot write:

| x86-64 | aarch64 |
|---|---|
| `lea t, [table]`; `jmp [t+r*8]` | `adrp t, table`; `add t, t, :lo12:table`; `ldr t, [t, r, lsl 3]`; `br t` |

Where the target asks for it, a part in a table starts with a landing instruction, such as `endbr64`
or `bti j`.

r[asm.flow.align]
`#[align(N)]` before a `loop` or a `while` in asm code makes the address of its top a multiple of
`N`, a power of two from 2 to 128. The compiler puts instructions without effect before the top.
They run where the loop is entered and not between its rounds.

r[asm.flow.out-of-line]
`#[out_of_line]` before an `if` without `else` in asm code places its body behind the code of the
function that contains the asm code: a jump there if `c`, and at the body's end a jump back. It
takes the place of the rows of `asm.flow` for this `if`. Several such bodies stand in the order of
their `if`s, and one inside another after it. No hint (the hints RFC, PR 366) may stand in asm code,
since a hint is a preference and here every place is fixed.

## What is guaranteed

r[asm.exact]
From the first instruction of a block to its last, the machine code has the instructions that the
block and its expansions name, with their operands and in their order, the jumps and places of
`asm.flow`, `asm.flow.out-of-line`, `asm.label.code` and `asm.label.table`, the padding of
`asm.flow.align`, and the moves of `asm.move` that stand between them. The compiler adds no other,
and replaces, merges, reorders and drops none. The assembler may choose among the encodings of one
instruction that have the same operands in the same places. Where the machine has no encoding for
what is written, as for a frame place too far from the stack pointer or a jump too long, the program
is refused and the error names the instruction.

Before the first and after the last instruction the compiler places what the
surrounding code needs: moves in and out, saved registers, the frame, and state that
an instruction set asks to be reset, such as `vzeroupper`.

Whenever execution reaches a block, the block runs, once, and in the order the
program has among blocks, calls of foreign functions and aborts. This holds too
where its value is not used.

r[asm.instr]
An instruction is a trusted declaration of `std::arch` with an `#[instruction(..)]`
attribute, which gives its text for the assembler:

```
#[instruction("adc {d}, {s}")]
trusted "Intel SDM, ADC" asm fn adc(d: &mut Gpr, s: u64)
    needs(c: &mut Flag<Carry>, z: &mut Flag<Zero>, g: &mut Flag<Sign>, o: &mut Flag<Overflow>,
          p: &mut Flag<Parity>,
          @matches!(d, Set(_)), @matches!(c, Set(_)), @imm32(operand!(s)))
    gives(@matches!(final!(d), Set(_)), @matches!(final!(c), Set(_)), ..,
          @(final!(d).get() + num(final!(c).get()) * 18446744073709551616
            === d.get() + s + num(c.get())));
```

(`num(b)`, of `std::arch`, is 1 for `true` and 0 for `false`.) Its signature names every register,
flag and place in memory that the instruction reads, and every one that it writes and another
declared instruction reads. It says of each what is known afterwards: of a flag that the manual
calls undefined, nothing. It asks that each register, flag and `Mem` that it reads is `Set`. Its
contract holds for every operand that the signature allows, one register as input and as destination
included, on every CPU that has the features it needs, and rules out every fault. One function is
one operation of one width: `mov` reads and writes 8 bytes, `mov32` 4 and sets the bytes above them
to 0, `mov8` one and keeps those above, and `mov_mem` stores 8 bytes. A function's name is the
manual's mnemonic, with a suffix where one mnemonic is several functions, and with `_` where the
mnemonic is a Proverb word (`str_`). A condition, and an idiom such as `zero` for `xor r, r`, is
named for what it does.

No instruction is declared that

- changes the stack pointer, or a mode that the program relies on, such as the direction flag or the
  rounding mode;
- reads something that other instructions change and no register stands for, such as the adjust
  flag;
- jumps other than as a condition, calls, returns, or enters the operating system;
- uses thread or segment registers, or needs a privilege;
- orders memory between threads, or stores outside that order, as non-temporal stores do.

`#[instruction(..)]` outside `std::arch` is an error.

## Revised rules

Accepting the RFC changes these rules in their own chapters:

- `syntax.lex.names`: `asm` joins the keywords, and `jump` in asm code. `syntax.fn`: the productions
  of `syntax.asm`. `syntax.stmt`: `block-like` gains `asm-block`.
- `syntax.loop.label` and the `ops.loop.label` rules of chapter 97: in asm code a label may
  stand before a block too (`asm.flow`), and an `asm` block does not see the labels around it.
- `syntax.attr`: `#[instruction(..)]`, `#[align(N)]` before a loop, and `#[out_of_line]` join the
  table.
- `builtin.syntax` and `syntax.expr.builtin`: `addr!`, of one place, and `operand!`,
  of one register or operand, join the forms. `operand!` stands only in asm code and in the
  signature of an `asm fn`.
- `mod.names.lookup`, `mod.prelude` and `mod.use.glob`: in asm code and in the signature of an
  `asm fn`, the names of `std::arch` come after the prelude, and the name of a call in asm code
  passes over ordinary functions that run (`asm.arch`).
- `values.modes.call-site`: a memory operand takes no mark (`asm.mem.right`).
- `values.modes.meaning`: "Whether a pointer or a copy is passed is not observable, except where the
  signature speaks of the parameter's address: a place with a name is then passed by a pointer
  (`asm.mem.address`)."
- `values.alias.exclusive`, `values.local` and `logic.capture`: `addr!(p)` and `p.ptr()` do not use
  `p`, which may be lent, moved out or without a value.
- `values.local`, `values.open.borrowed` and `core.check.element`: a frame place without a value may
  be lent to a `&mut Mem<T>` (`asm.operand.memory`). Stack data may be filled element by element
  (`asm.stack`).
- `ops.union` and `values.drop.union`: "A value of a union type that is `Copy` drops as nothing, so
  assigning to a place of such a type needs nothing known of it."
- `values.exclusive` and `values.exclusive.extent`: what a call of an `asm fn` holds, and for
  how long, is as `asm.operand.order` says.
- `fn.contract.only`, `fn.contract.entries`, `fn.contract.find`, `fn.contract.explicit` and
  `fn.contract.explicit.named`: the entries of `asm.fn.needs`, registers and flags, join the
  permissions in the `needs` of an `asm fn`. They are found by type too, in the places that
  `asm.fn.needs` lists, and a list after `#` leaves them out.
- `fn.pointer.from`: an `asm fn` has no address.
- `logic.hole.fact`: `Has(F)` is known where the build's target has `F`. `logic.hole.goal`: the
  table gains the goal `r === Set(e)` for a register or a `Mem` (`asm.reg.facts`).
  `logic.hole.linear.facts`: the facts of addresses and offsets (`asm.mem.address`), and its limits
  rise from 32 to 96 facts and 96 atoms. `logic.hole.linear.method`: from 256 to 4096 inequalities.
- `ops.no-reinterpret`: the reads of `asm.reg.read` and the loads and stores of `asm.mem.right`
  join what may.
- `types.ptr`, `mem.model`, and `bytes.class` of chapter 111, on pointers and integers: "In asm code
  `q.addr()` is the address in a pointer, as a number. A number becomes a pointer only there, and
  only the pointer that the program names and proves it to be (`asm.reg.read`)."
- `transmute.view` of chapter 111: its reason that no proof speaks of the address of a borrow
  goes.
- `mach.value`: "No proof sees the order or the offsets" gains "but that a field is aligned for its
  type and lies within the value (`asm.mem.address`)".
- `mem.no-local-ptr`: "`p.ptr()` is a pointer without a permission (`asm.mem.address`)."
- `mod.std.trusted` and `trust.base`: the instructions of `std::arch`, its `has_f()` functions,
  and the facts that `asm.mem.address` states about every address join what is trusted.
- the optimization hints RFC: no hint stands in asm code or before an `asm fn`.
