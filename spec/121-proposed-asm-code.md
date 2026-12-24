# 121. Proposed: asm code (RFC 0121)

**Every rule in this chapter is proposed by
[RFC 0121](../design/rfcs/0121-asm-code.md), which awaits the owner. None is accepted or
implemented.** It uses the bytes of a value from chapter 111 (RFC 0111,
proposed), the labels of chapter 97 (RFC 0097, draft) and the memory rights of
[chapter 82](82-proposed-machine-model.md). The revisions at the end say what
changes in other chapters. The open choices are on
[asm-code](../issues/asm-code.md).

*Asm code* is the inside of an `asm` block and the body of an `asm fn`. An
*instruction* is an `asm fn` that `std::arch` declares for one machine
instruction.

## Syntax

r[syntax.asm]
`asm` is a keyword. It begins a block, and it stands before `fn`:

```
asm-block   = `asm` block
function    = (`trusted` string)? (`logic` | `extern` | `asm`)? `fn` ..
contract    = `..` | (name (`.` name)? `:`)? type (`if` expr)?
```

An `asm` block is an expression wherever a block is one, and needs no `;` as a
statement. It runs, so it is an error in logical code. An `asm fn` is declared where a
function is, but not in a trait or an `impl`. A dotted name in a contract is a flag
(`asm.fn.gives`).

Inside an `asm` block `cpu` stands for the registers (`asm.cpu`), whatever else has that
name, and declaring it there is an error. Elsewhere it is an ordinary name.

## What asm code contains

r[asm.code]
The parts of asm code that run are these and no others:

- a call of an `asm fn`, as a statement or as `let () # (h) = f(..);`, which names what
  it proves (`fn.contract.explicit`);
- a move between a register and an ordinary place (`asm.move`);
- a declaration of stack data (`asm.stack`);
- `let a = &p;` and `let a = &mut p;` for a register `p`, or for a read of one (`asm.reg.read`), which
  name it (`values.alias`) and emit nothing;
- `if`, `loop` and `while`, whose tests are conditions (`asm.cond`), with `else`,
  `break`, `continue`, blocks `{ .. }`, and labels on loops and on blocks (`asm.flow`);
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
logical code is what it holds there (`logic.capture`), as a place's name is its
value. `gives` and kept bindings of a loop mean what they do in ordinary code.

## The architecture

r[asm.arch]
`std::arch` has one module for each architecture: `std::arch::x86_64`, and
`std::arch::aarch64` for little-endian targets. It declares the
registers, their types and classes, the instructions, and the logic fns that their
contracts use. Its general registers are 8 bytes wide, as `usize` is. The module exists only in a
build whose target has that architecture. In a build for any other target an `asm` block or
an `asm fn` is an error.

In asm code and in the signature of an `asm fn`, a name that is not found otherwise
(`mod.names.lookup`) is looked up in the module of the build's architecture, and after it
in `std::arch`. So asm code needs no `use` for instructions and register types. A
declaration of the program comes first, as always, so a new instruction in `std` never changes
a program. A path names an instruction that such a declaration hides. Asm code cannot call an
ordinary function that runs, so the name of a call there passes over one: a function `add` of the
program hides nothing.

Code for one architecture is selected with `#[cfg(target_arch = "..")]`, as other
declarations and statements are. Without it, it is refused in other builds at the first name
that they lack.

r[asm.arch.has]
`Has(F)`, in each architecture's module, is the proposition that the CPU which
runs the program has the feature `F` and that the operating system supports it.
It is the same during the whole run. An instruction that not every CPU of its
architecture has lists `@Has(F)` in its `needs`. A register that not every CPU has, such as
`xmm16` or `k1`, asks for it wherever asm code names it. There are two ways to prove it:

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
`cpu.r` is the register `r`, for each register that the architecture's module
declares. It is one place, whatever it holds. The rules for borrowing the fields
of a struct apply to the registers (`values.exclusive.fields`, `values.alias`), with one
difference: a register that holds nothing may be lent by `&mut`, and may hold nothing
when the loan ends. `cpu` itself is not a value: it is not borrowed, passed,
bound, assigned or named in logical code as a whole.

A register that asm code may not use has no field: the stack pointer, the program
counter, segment and control registers, and any register that the platform
reserves, such as `x18` on aarch64. A register has one name, whatever part of it
an instruction uses: `eax` and `al` are parts of `cpu.rax`, and `ymm0` is
`cpu.xmm0`. Each flag is a register that holds a `bool`.

r[asm.reg.type]
Each register has a type constructor of its own. `Rax<T, N>` is the type of
`rax` when its lowest bytes are a `T` and the bytes from there up to the `N`th are 0. Nothing
is known of the bytes above the `N`th. `N` is a power of two, from the size of `T` to the
size of the register, and is the size of `T` when it is left out. `Rax` alone says nothing
about what the register holds. The size of a register is the largest that any CPU of the
architecture gives it, so 64 bytes for `xmm0`.

A *class* stands for one register of several, chosen by each call: `Gpr` for any general register,
`Xmm` for any vector register and `Mask` for any mask register on x86-64. `Flags` stands for all the
flags together, and for `f: &mut Flags`, `f.carry` is one.

Each kind of register takes its own types, which are its *register data*:

| Register | Types it may hold |
|---|---|
| general | the integers of at most 8 bytes, `bool`, `char`, `Ptr<U>` |
| vector | `f32`, `f64`, and arrays of integers or floats whose size is a power of two and at most the register's |
| mask (`k0` to `k7` of AVX-512) | the unsigned integers of at most 8 bytes |
| flag | `bool` |

These types stand in the signature of an `asm fn` and nowhere else: not as the
type of a local, a field, an argument, a result, or a parameter of another
function.

r[asm.reg.contents]
At each point of asm code a register holds nothing, or a value of one type `T` with its
`N` lowest bytes known. The last write on the way to that point decides which. The program does
not declare it.

An `asm` block starts with registers that hold nothing. The body of an `asm fn`
starts with each register of its signature as the signature says. A move into a register sets
what it holds (`asm.move`), a call does so for each register it takes by `&mut`
(`asm.fn.gives`), and so does `&mut cpu.r.read<U>()` (`asm.reg.read`). Nothing else changes it, and
each of these is a new version of the place for proofs (`logic.version`).

To read a register that holds nothing, in logical code too, is an error. It names the
register and what left it so: no write, a call, or a path.

```
asm {
    cpu.rcx = x;                    // holds a u64
    mov(&mut cpu.rax, cpu.rdx);     // reject: nothing has written rdx
}
```

r[asm.reg.read]
A register that holds a `T` with `N` bytes known *is a* `R<U, M>` when `M <= N` and

- its first `size_of<U>()` bytes are a `U`. Where `U` is `T`, an integer, a float or an array of
  integers or floats, there is nothing to prove. Otherwise the proof is the one that
  `transmute` asks for (`transmute.value`) from the unsigned integer of those bytes;
- the bytes above them are 0, up to the `M`th and to the end of the `T`. This is known where `T` is no
  larger than `U`. Otherwise it takes a proof that the unsigned integer of all these bytes is less
  than 2 to the power of the bits of `U`, and in a vector register it is an error.

So a read never drops a part of a value by itself, just as `as` does not. This one relation decides
whether a register may be given where a `R<U, M>` is asked for: as an argument, as an entry of
`needs`, and at the end of a body.

`cpu.r.read<U>()` is the register read as a `U`, which is register data of `r`. All of the `U`'s bytes
have to be known, and their proof is that of the first point, which `# (h)` after it gives. Bytes of
the `T` above them are dropped without a proof. It is a `R<U, N>` where `T` is no larger than `U`, and
a `R<U>` where it is larger. It emits nothing, and stands

- where a register is read: as an argument, in logical code, and where a value leaves asm code
  (`asm.move`, `asm.block`);
- after `&`, as an argument or in `let c = &cpu.rcx.read<u8>();`. Then `c` is the register as a `u8`
  for as long as it lasts, for a call that finds the register itself (`asm.fn.needs`), and the
  register still holds its `T`;
- after `&mut`, in the same places. The register then holds the `U`, as that `R<U, N>` or `R<U>`.

The value is the `U` with those bytes, lowest first. It is a function of the register's snapshot, so
an equation of two models, such as those of two NaNs, says nothing of it. Between unsigned integers
a wider read evaluates to the same number, and a narrower one to the number modulo 2 to the power
of its bits.

A `Ptr` is read as a `Ptr` only at its own type. For any other `U` it counts as its address, a `usize`.
Nothing else is ever read as a `Ptr`.

```
mov32(&mut cpu.rax, 7);                     // gives(d: Place<T, 8>): a u32, and zeros up to 8 bytes
add(&mut cpu.rcx, cpu.rax);                 // accept: reads a u64, which is 7
mov32(&mut cpu.rdx, cpu.rcx);               // reject: nothing proves that this u64 fits in a u32
mov32(&mut cpu.rdx, cpu.rcx.read<u32>());   // accept: its low half
mov8(&mut cpu.rax, 7);                      // gives(d: Place<T>): 1 byte
add(&mut cpu.rcx, cpu.rax);                 // reject: `add` reads 8 bytes of rax, and 1 is known
```

r[asm.reg.join]
Where paths meet, a register holds what it holds on every path:

- a `T`, where each path has a `T`, with the smallest `N` of the paths known;
- where the types differ, the unsigned integer of the size of the largest `T`, `u64` for 8 bytes, with
  that smallest `N`, or in a vector register the array of `u8` of that size;
- nothing where that size is larger than that `N`, where it holds nothing on some path, and where
  there is no path.

Its value is each path's, read as that type. Facts cross a join, the top of a loop and its exits as they
do in ordinary code (`elab.join`, `logic.facts.loop-exit`, `logic.kept.loop`), and a fact about a
register is there about the value read so.

At the top of a loop the paths are the one into the loop and each one back to the
top. After a loop they are its exits. What a register holds at a loop's top is found by joining the
path into the loop with the paths back, again and again until nothing changes. The order in which
paths are joined does not matter.

In the type of a kept binding, a register's name without a `.read` reads it at the type that it holds
where the binding is declared, as `.read` does. So the binding says the same thing in every round,
whatever type the register then holds.

## Moves

r[asm.move]
A *frame place* is a local variable or a by-value parameter of the function that contains the block,
stack data (`asm.stack`), or a field, or an element at a constant index, of one of these. An `asm
fn` has only its own stack data.

`r = e;` puts a value into a general or a vector register `r`, which is `cpu.r`, a name of one,
or a parameter. `e` is one of

- a frame place;
- a constant expression. An integer literal whose type nothing else gives is a `u64`;
- `p.ptr()`, a `Ptr` to a place `p` whose indices are constant (`asm.mem.address`), of the
  element type for a slice or an array. One thing is known of it: read as a `usize`, it is
  `addr!(p)`. `p` is a slice or has bytes, counted as in `asm.mem.address`. Where that depends on a
  parameter of the function, it takes a proof;
- `s.len()` for a slice `s`.

In an `asm fn`, `p` and `s` are its stack data or a static, since a right to memory has no form at run
time.

The value is register data of `r`, of at most 8 bytes. `r` then holds it, and to the checker its
value is `e`, as after an assignment. In a general register all bytes above it are 0 and known. In a
vector register nothing is known of them.

`x = r;` and `x = r.read<T>();` store what a register holds in a frame place `x`, under the rules
for any assignment. A register is not the source of a move into another: that is an instruction,
such as `mov`.

A move changes no other register and no flag. The compiler chooses the
instructions that make it: usually one, none where the value is there already, and
more for a large constant. A larger value, and one behind a reference or an
index that is not constant, goes in and out through a memory operand of an
instruction.

r[asm.stack]
`let mut s: T;` in asm code, where `T` is plain, has bytes and is not a borrow,
declares stack data: room in the frame of the function that contains the asm code.
It emits nothing. `let mut s: T = e;` also stores `e` as a move does: a register, or a constant that
the architecture stores without another register.

Stack data is read only where it has been written, as any local. The fields of a struct, and the
elements of an array at constant indices, count one by one, and a range with constant ends counts as
its elements. An element at another index, and a range with other ends, may be written at any time,
and read when every element of the array has been written so.

## Blocks

r[asm.block]
The value of an `asm` block is what follows its last statement: nothing, a general or vector
register, `cpu.r.read<T>()` of one, stack data, a logical value or a proof, or a tuple of these. A
register gives the value it holds, of the type and size it holds.

Asm code uses the surrounding function's locals and parameters under the
ordinary rules for borrowing and assignment: plain frame places in moves and as operands,
and any place, plain or not, lent as the right to memory (`asm.mem.right`).

Control leaves a block only at its end. A `return` or `?` in it, and a
`break` or `continue` of a loop outside it, are errors.

When a block has ended its registers hold nothing for the program. To the code
around it, a block changes the registers and flags that it or the functions it
calls take by `&mut` or move into, the places it assigns or lends by `&mut`, and
nothing else.

r[asm.block.facts]
What is known at a block's end about its value, and about things that the block does not change, is
known outside, as for any block. Where such a fact names a register or a flag, it stands for what that
held. A fact that names a variable or memory that the block changed ends with the block. A block
passes such a fact on as a proof in its value, whose type may name variables that the block has set
by its end:

```
let low: u64;
let high: u64;
let h: @(low + high * 18446744073709551616 === a * b) = asm {
    ..
    low = cpu.rax;
    high = cpu.rdx;
    _
};
```

## `asm fn`

r[asm.fn]
An `asm fn` is called only from asm code. It is not a value, and has no address. Its
parameters are

| Parameter | Is |
|---|---|
| `&mut R<..>`, `&mut R` | a register it may change |
| `&R<..>` | a register it reads and that must stay as it is during the call |
| `R<..>` | a register it reads |
| `Value<T>`, `Place<T>`, `&mut Place<T>`, `&mut Place` | an operand (`asm.operand`) |
| `Address` | an address (`asm.mem.address`) |
| `&U`, `&mut U` for another type `U` | the right to memory, as in `asm.mem.right`, which has no form at run time |
| a logical type | a logical value |

where `R` is a register's type or a class. It may have type, const and logical parameters. It
has no result, unless it is a condition (`asm.cond`). Its `needs` and `gives` hold
proofs, permissions, and entries for registers and operands (`asm.fn.needs`, `asm.fn.gives`). No
register stands twice in a signature.

The body is asm code. It sees the registers of its signature under the names
given there and no others: `cpu` is not in scope. It is checked once, against the
signature. A module's spec may leave it out, as that of any function (`mod.spec.items`). In the body,
a register that a class stands for is some register of the class, and is different from every other
register of the signature if one of the two is taken by `&mut`.

A register taken by value in an `asm fn` with a body is held as by `&`, since the body
may read it at any point. An instruction reads its inputs before it writes
(`asm.operand.order`).

r[asm.fn.needs]
An entry of type `&mut R<..>`, `&mut R`, `&R<..>` or `R<..>` in the `needs` of an `asm fn`, for one
register, one flag or `Flags`, is a register that the call does not write out. The call takes that
register under the name it has where the call stands: the last alias that names it, which is a use of
that alias, or else the field of `cpu` or the parameter of the surrounding `asm fn`. A flag is found
in a `Flags`, and a `Flags` flag by flag. There is one or none. If there is none, the error says which register the signature lacks.

The register must be as the entry says and free for the entry's mode, as if it were passed in
parentheses. A list after `#` passes over these entries.

```
let a = &mut cpu.rax;
mul(cpu.rcx);               // accept: reads and changes `a`, and changes rdx and the flags
let d = &cpu.rdx;
mul(cpu.rcx);               // reject: `mul` changes rdx, which `d` holds by `&`
```

r[asm.fn.gives]
An entry `d: R<T, N>` in `gives`, where `d` is a register that the signature takes by
`&mut`, says what that register holds after the call. `d: R` says that it holds nothing then.
Where `gives` has no such entry, the register holds what the `&mut` type says, and nothing
if that says nothing. So a scratch register is `t: &mut Gpr`. For `f: Flags<bool>` every flag is
known, and `f.carry: Carry<bool>` is about one.

For an operand `d: &mut Place`, an entry `d: Place<T, N>` is required, and for a `d: &mut Place<U>`
one is allowed whose `T` has the size of `U`. After the call a register holds a `T` with `N` bytes
known, and a place in memory has been written with a `T`.

Such an entry is not a result and binds no name: `d` stays the parameter. `d` is its value
before the call and `final!(d)` its value after, about which the caller knows what the proofs in
`gives` say.

In a body, an operand taken by `&mut` holds what was last written to it, as a register does. At the
end of the body, if a path reaches it, and at each `return`, every register and every such operand must be what
the signature says (`asm.reg.read`).

```
asm fn mul_add(acc: &mut Gpr<u64>, hi: &mut Gpr, t: &mut Gpr, b: Gpr<u64>)
    needs(a: Rdx<u64>, f: &mut Flags, @Has(Bmi2))
    gives(hi: Gpr<u64>, f.carry: Carry<bool>)
{
    mulx(&mut hi, &mut t, b);
    add(&mut acc, t);
}
```

r[asm.fn.expand]
A call of an `asm fn` stands for its body: the body's instructions are placed where the call is,
with the call's registers and operands in place of the parameters. There is no call instruction, no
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
`Value<T>` takes what an instruction can read as a `T`. `Place<T>` takes the same
but no constant. `&mut Place<T>` takes what it can read and write, and `&mut Place`
what it only writes. They are

- a register that is a `R<T>` (`asm.reg.read`), by any of its names, with `.read<T>()` after it or
  not, and `&mut` before it or not: a general register where `T` is an integer, `bool`, `char` or a `Ptr`, and a vector
  register where `T` is a float or an array;
- a frame place: `y`, `s[0]`, `&mut s[0]`. The instruction uses it in memory;
- a memory operand, `a.mem(r)` (`asm.mem.right`);
- for `Value<T>`, a constant expression of type `T`. For an unsigned `T` of `b` bits, `-n` with
  a literal `n` from 1 to `2^b` is one too, and is the number `2^b - n`.

For `&mut Place`, `T` is the type in its entry of `gives`. A place in memory, and a parameter that
is an operand itself, has the size of `T`. Its bytes are read as a `T`, or written as one, under the
conditions of `asm.mem.right`. A whole frame place, or a part of stack data, may be without a value
when it is lent to a `&mut Place`, which gives it one. An operand emits nothing by itself. In logical code its name is its value.

`T: Data<N>` is a type of `N` bytes that a general register may hold, and `T: Vector<N>` one that a
vector register may hold. For a type parameter bounded so, the call takes the type that the
first operand declared with it holds, or is read as by `.read`, if it is such a type, and otherwise
the unsigned integer of `N` bytes, or `[u8; N]`. A range of `E`s counts there as an array of as many
as fill `N` bytes. So an integer literal there is unsigned. `f<T>(..)` writes the type
out.

r[asm.operand.form]
`operand!(s)`, in asm code and in the signature of an `asm fn`, says how the register or operand
`s` stands in the instruction. It is a logical value of the enum `std::arch::Operand`:

| Value | For |
|---|---|
| `Register(n)` | the register of number `n` in its class |
| `Memory(a)` | a place in memory at the address `a` |
| `Constant(c)` | a constant whose value is `c` |

Where an instruction cannot encode every operand that its types allow, or faults on some, its
`needs` says so, with a logic fn of `std::arch` over these values:

- `imm32(operand!(s))`: a constant `s` is a 32-bit number after sign extension;
- `one_memory(operand!(d), operand!(s))`: not both are in memory;
- `aligned(operand!(s), 16)`: in memory, the address of `s` is a multiple of 16;
- `consecutive(operand!(a), operand!(b))`: `b` is the register after `a`;
- `low16(operand!(d))`: a register `d` is one of the first 16, as the older vector encodings need.

They are proved as any proposition, mostly by evaluating them. An `asm fn` with a body that hands
its own operand on asks for the same. For a parameter of type `Place<T>` it is known that
`operand!` is no `Constant`.

`operand!(s)` goes with the name `s`, as an address does (`asm.mem.address`), and is no function of
the value: two operands with one value have forms of their own.

```
add(&mut cpu.rax, 0x1_0000_0000);   // reject: `imm32` is false
```

r[asm.operand.order]
An instruction computes its addresses and reads its inputs before it writes. A
register or place that it takes by value may therefore be one that it writes:
`add(&mut cpu.rax, cpu.rax)` and `mov(&mut cpu.rdi, cpu.rdi.at(8).mem(&n))` are
accepted. A register taken by `&` may not, nor the base of an address that is written back
(`asm.mem.address`).

In a call of an `asm fn` with a body, these are held by `&` for the whole call: every register in an
address, that of an `&mut` operand and of an `Address` too, and every register and place not taken
by `&mut`. So nothing that the body uses later is changed by it before.

The registers and places taken by `&mut` in one call, implied ones included, are
different (`values.exclusive`).

## Memory

r[asm.mem.address]
A place in memory has an address, which is fixed for as long as the variable or the loan lasts.
`addr!(p)`, in logical code, is this address, a `Nat`. It is a number that goes with a name and is no
function of the value there, so `a === b` says nothing about `addr!(a)` and `addr!(b)`. It does not
use `p`, which may be lent, moved out, or without a value.

`p` is one of these names, if it exists at run time, or a part of one:

- a local variable, a by-value parameter, stack data or a static;
- a parameter taken by `&` or `&mut` that is in memory, or an alias of a place in memory. One whose
  type is a tuple may be a tuple of places that lie apart (`values.place.tuple`), so it is no such
  name. Its components are, each for itself, and so on inwards.

A part is reached by fields, and by elements and ranges of arrays and slices. An index or a range owes
its bounds, as in `asm.mem.right`. Every other name is a value and has no address, so `addr!` of
it is an error: a result, a logical variable, a parameter of a logic fn, a register.

An alias of such a name or a part of one has the address of that place. So does a parameter that such
a place is lent for, if the signature speaks of its address or a part's: the call then passes a
pointer to the place, never a copy. To alias or to lend a tuple is to do so with each component. Any other alias or parameter has an address of
its own, a new number for each binding and each call, and may be a copy (`values.modes.meaning`). So
it is for what an accessor lends, a constant, a temporary, a tuple of places lent for a type
parameter, what a pattern finds in an enum, and what a closure captures.

In the signature of a function or of a closure type, results and proof parameters included, `p` is a
parameter taken by `&` or `&mut`, a static, or a part of one.

`addr!(p)` evaluates to the address of its name plus the way to the part:

- `i * size_of<T>()` for the element `i`, or a range from `i`, of a slice or an array of `T`;
- the offset of a field of a struct or a tuple: what `offset_of!` evaluates to where that is defined
  (`layout.offset`), and otherwise a number that depends on nothing but the type and the field.

`linear` has these facts, and no others, about each address and offset that then stands anywhere in
the goal or a reached fact:

- for the address `x` of a name of `n` bytes, or of what is lent or aliased without a name, `0 < x` and
  `x + n + 4096 <= 2^64`. Where `linear` proves the goal `0 < n` there without any fact of this
  sentence, also `4096 <= x` and `x % a === 0`, with `a` the alignment of its type;
- for an offset `k` that is no numeral, of a field of `m` bytes in a type of `n` bytes, `k + m <= n` and
  `k % a === 0`, with `a` the alignment of the field's type.

In these facts a slice or an array of `T` has its length times `size_of<T>()` bytes and, where `linear`
proves that number above 0, the alignment of `T`. A `str` has its length in bytes.

The 4096 bytes at each end of memory let a pointer step past an end without wrapping round.

```
fn fold(xs: &[u8]) -> u64
    needs(@(addr!(xs) % 32 === 0), @(xs.len() === 32));     // the caller has an aligned buffer

let at = asm { cpu.rax = xs.ptr(); cpu.rax.read<usize>() };
if at % 32 == 0 && xs.len() == 32 { return fold(&xs); }     // one way to have one; `align` is another
```

An *address* is written as

- a base: a general register, read as a `usize`, or the name of a static or, on x86-64, of a frame
  place;
- then at most one `.index(r, k)`, which adds `r * k` for a general register `r`, read as a `usize`,
  and a constant `k`. On x86-64 a static takes none;
- then at most one `.at(n)`, which adds a constant `n`, which may be negative.

It is computed modulo 2^64. On aarch64, `.post(n)`, `.post(r)` and `.pre(n)` on a base also write
the new address back into the base register, which then holds a `usize`. The access is at the old
address for `.post`, and at the new one for `.pre`. Such an operand takes the base by `&mut`,
and only an instruction may be given one.

An address that the instruction cannot encode, such as a scale that the architecture lacks or a
constant out of its range, is an error where it is written. In a call of an `asm fn` with a body
on aarch64, where the ranges differ between instructions, an operand's address is a base alone.

An instruction that uses an address without a right to the memory there, such as `lea`, takes it as
a parameter of type `Address`. An address in a register is a `usize`. No arithmetic gives a `Ptr`:
only a copy of a `Ptr` is one.

r[asm.mem.right]
`a.mem(&p)` and `a.mem(&mut p)` are the memory at the address `a`, which is the place `p`: behind a
borrow, in a frame place or in a static. The address alone gives no right to it. `&p` or `&mut p` is
an ordinary borrow for the call, and it is what allows the read or the write. The operand carries
that mode, so it takes no mark of its own. An index or a range in `p` is a logical expression, whose
bounds are proved as in logical code, and `p` contains no call but `g.get` below.

A memory operand for a `T` needs two proofs, which `_` finds or `#` gives:

- `a === addr!(p)`;
- `p` has the size of `T`. For a range that is its length times the element's size, and the range then
  counts as an array.

A read takes the bytes of `p` as a `T`. A write leaves in `p` the value that has the bytes of the
`T`. Where the types are the same, or both are integers, there is nothing to prove. Otherwise each
is under the condition of `transmute.value`, and for a write the call's own `gives` may prove it.
Every read needs `p` to have a value. A `&mut Place` does not, where `asm.operand` says so. An operand that is only read may have
either mode.

A permission to memory stands for the place it leads to: for a `Grant<T, l, f>`, `a.mem(&g)` and
`a.mem(&mut g)` are the cell that `g.get` and `g.get_mut` lend, under what these need
(`heap.grant`), with `a === l.addr()`. The one call that `p` may contain is `g.get(q)` or
`g.get_mut(q)`, for a part of the cell: `a.mem(&g.get(q).next)`. In asm code what it lends has the
address `q.loc().addr()`, also as an argument of an `asm fn`.

`l.addr()`, a logic fn of `foundation::mem`, is the address of the cell at a location `l`. It is a
function of `l`, so equal locations have equal addresses. `l.elem<T>(i).addr()` evaluates to
`l.addr() + i * size_of<T>()`, and a `Ptr` `q` read as a `usize` is `q.loc().addr()`. The facts of
`asm.mem.address` hold for the cell of a `Grant` in scope, at the type of the `Grant`, also where
the location is written as the `q.loc()` of its `get`, and for no other location. An operand with neither a borrow nor a permission does not exist.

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
value, plain braces, and an `else` with nothing else in it. A call of an `asm fn` and a move always count,
even one that emits nothing. Where several rows fit, the last one does:

| Written | Becomes |
|---|---|
| `if c { A }` | a jump past `A` if not `c`; `A` |
| `if c { A } else { B }` | a jump to `B` if not `c`; `A`; a jump past `B`; `B` |
| `if c { break; }`, and the same with `continue`, a label, or `return` | a jump there if `c` |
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

r[asm.flow.align]
`#[align(N)]` before a `loop` or a `while` in asm code makes the address of its top a multiple of `N`,
a power of two from 2 to 128. The compiler puts instructions without effect before the top. They run
where the loop is entered and not between its rounds.

r[asm.flow.out-of-line]
`#[out_of_line]` before an `if` without `else` in asm code places its body behind the code of the
function that contains the asm code: a jump there if `c`, and at the body's end a jump back. It takes the
place of the rows of `asm.flow` for this `if`. Several such bodies stand in the order of their
`if`s, and one inside another after it. No hint (the hints RFC, PR 366) may stand in asm code, since
a hint is a preference and here every place is fixed.

## What is guaranteed

r[asm.exact]
From the first instruction of a block to its last, the machine code has the instructions that
the block and its expansions name, with their operands and in their order, the jumps and places
of `asm.flow` and `asm.flow.out-of-line`, the padding of `asm.flow.align`, and the moves of
`asm.move` that stand between them. The compiler adds no other, and replaces, merges, reorders
and drops none. The assembler may choose among the encodings of one instruction that have the
same operands in the same places. Where the machine has no encoding for what is written, as for
a frame place too far from the stack pointer or a jump too long, the program is refused and the
error names the instruction.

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
trusted "Intel SDM, ADC" asm fn adc(d: &mut Place<u64>, s: Value<u64>)
    needs(c: &mut Carry<bool>, z: &mut Zero, g: &mut Sign, o: &mut Overflow, p: &mut Parity,
          @one_memory(operand!(d), operand!(s)), @imm32(operand!(s)))
    gives(z: Zero<bool>, g: Sign<bool>, o: Overflow<bool>, p: Parity<bool>,
          @(final!(d) + num(final!(c)) * 18446744073709551616 === d + s + num(c)));
```

(`num(c)`, of `std::arch`, is 1 for `true` and 0 for `false`.) Its signature names every register,
flag and place in memory that the instruction reads, and every one that it writes and another
declared instruction reads. It says of each what is known afterwards: a flag that the manual calls
undefined holds nothing. Its contract holds on every CPU that has the features it needs, and rules
out every fault. One function is one operation of one width. Several may declare one instruction,
where no one contract says all that authors need: `mov8` forgets the bytes above, and `mov8_into`
keeps them. A function's name is the manual's mnemonic, with a suffix where one mnemonic is several
functions, and with `_` where the mnemonic is a Proverb word (`str_`). A condition, and an idiom
such as `zero` for `xor r, r`, is named for what it does.

No instruction is declared that

- changes the stack pointer, or a mode that the program relies on, such as the direction flag or the
  rounding mode;
- reads something that other instructions change and no register stands for, such as the adjust flag;
- jumps other than as a condition, calls, returns, or enters the operating system;
- uses thread or segment registers, or needs a privilege;
- orders memory between threads, or stores outside that order, as non-temporal stores do.

`#[instruction(..)]` outside `std::arch` is an error.

## Revised rules

Accepting the RFC changes these rules in their own chapters:

- `syntax.lex.names`: `asm` joins the keywords. `syntax.fn`: the productions of `syntax.asm`.
  `syntax.stmt`: `block-like` gains `asm-block`.
- `syntax.loop.label` and the `ops.loop.label` rules of chapter 97: in asm code a label may
  stand before a block too (`asm.flow`), and an `asm` block does not see the labels around it.
- `syntax.attr`: `#[instruction(..)]`, `#[align(N)]` before a loop, and `#[out_of_line]` join the table.
- `builtin.syntax` and `syntax.expr.builtin`: `addr!`, of one place, and `operand!`,
  of one register or operand, join the forms. `operand!` stands only in asm code and in the
  signature of an `asm fn`.
- `types.primitive`: an integer literal moved into a register, whose type nothing else gives, is
  a `u64`.
- `mod.names.lookup`, `mod.prelude` and `mod.use.glob`: in asm code and in the signature of an
  `asm fn`, the names of `std::arch` come after the prelude, and the name of a call in asm code
  passes over ordinary functions that run (`asm.arch`).
- `values.modes.call-site`: a memory operand takes no mark (`asm.mem.right`).
- `values.modes.meaning`: "Whether a pointer or a copy is passed is not observable, except where the
  signature speaks of the parameter's address: a place with a name is then passed by a pointer
  (`asm.mem.address`)."
- `values.alias.exclusive`, `values.local` and `logic.capture`: `addr!(p)` and `p.ptr()` do not use
  `p`, which may be lent, moved out or without a value.
- `values.alias`: in asm code an alias may name a register read as another type (`asm.reg.read`).
- `values.local`, `values.open.borrowed`, `values.alias.whole` and `core.check.element`: a
  register that holds nothing may be lent by `&mut` (`asm.cpu`), and so may a frame place without a
  value to a `&mut Place` (`asm.operand`). Stack data may be filled element by element
  (`asm.stack`).
- `values.exclusive` and `values.exclusive.extent`: what a call of an `asm fn` holds, and for
  how long, is as `asm.operand.order` says.
- `fn.contract.only`, `fn.contract.entries`, `fn.contract.scope`, `fn.contract.find`,
  `fn.contract.explicit` and `fn.contract.explicit.named`: the entries of `asm.fn.needs` and
  `asm.fn.gives` join them in an `asm fn`. They need not be `Fungible`: a call can find only one
  such register, so it cannot find a wrong one. They are found by register and not by type, and
  a list after `#` leaves them out.
- `fn.pointer.from`: an `asm fn` has no address.
- `logic.hole.fact`: `Has(F)` is known where the build's target has `F`.
  `logic.hole.linear.facts`: the facts of addresses and offsets (`asm.mem.address`), and its limits
  rise from 32 to 96 facts and 96 atoms. `logic.hole.linear.method`: from 256 to 4096
  inequalities.
- `ops.no-reinterpret`: the reads of `asm.reg.read` and the loads and stores of `asm.mem.right`
  join what may.
- `types.ptr`, `mem.model`, and `bytes.class` of chapter 111, on pointers and integers: "In asm
  code a register that holds a pointer may be read as its address (`asm.reg.read`). Nothing
  makes a pointer of an integer."
- `transmute.view` of chapter 111: its reason that no proof speaks of the address of a borrow
  goes.
- `mach.value`: "No proof sees the order or the offsets" gains "but that a field is aligned for its
  type and lies within the value (`asm.mem.address`)".
- `mem.no-local-ptr`: "`p.ptr()` in asm code (`asm.move`) is a pointer without a permission."
- `mod.std.trusted` and `trust.base`: the instructions of `std::arch`, its `has_f()` functions,
  and the facts that `asm.mem.address` states about every address join what is trusted.
- the optimization hints RFC: no hint stands in asm code or before an `asm fn`.
