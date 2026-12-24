# 121. Proposed: asm code (RFC 0121)

**Every rule in this chapter is proposed by
[RFC 0121](../design/rfcs/0121-asm-code.md), a draft. None is accepted or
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
asm-block   = `asm` ( `->` `(` list(name `:` type) `)` )? gives? block
function    = (`trusted` string)? (`logic` | `extern` | `asm`)? `fn` ..
```

An `asm` block is an expression wherever a block is one, and needs no `;` as a
statement. `asm logic fn`, `asm extern fn` and an `asm fn` in a trait or an
`impl` of a trait are errors. Inside an `asm` block `cpu` is not a name to
declare: it stands for the registers (`asm.cpu`). Elsewhere it is an ordinary
name.

## What asm code contains

r[asm.code]
The parts of asm code that run are these and no others:

- a call of an `asm fn`, as a statement;
- a move between a register and an ordinary place (`asm.move`);
- a declaration of stack data (`asm.stack`);
- `let a = &p;` and `let a = &mut p;` for a register `p`, which name it
  (`values.alias`) and emit nothing;
- `if`, `loop` and `while`, whose tests are conditions (`asm.cond`), with
  `break`, `continue`, labels and blocks `{ .. }`;
- in an `asm fn`, `return;`, which goes to the end of its body;
- in an `asm` block, its value (`asm.block`).

Any other code that would run is an error that names the construct: an
operator, a call of another function, a `match`, a `for`, a `using`, a `?`, an
assignment from one ordinary place to another, a closure, an `asm` block in asm
code. So nothing is ever dropped, allocated or called by asm code.

r[asm.proof]
Logical code may stand in asm code wherever it may stand in a function's body:
logical `let`s and kept bindings, proofs, `prove`, rewrites, and calls of logic
fns and of erased functions (`fn.erase`). It emits nothing. A register named in
logical code is what it holds there (`logic.capture`), as a place's name is its
value. `gives`, `else` and kept bindings of a loop mean what they do in
ordinary code.

## The architecture

r[asm.arch]
`std::arch` has one module for each architecture, such as
`std::arch::x86_64` and `std::arch::aarch64`. It declares that architecture's
registers, their types and classes, and its instructions. The module exists only
in a build whose `target_arch` is that architecture. In a build whose
architecture has no module, an `asm` block or an `asm fn` is an error.

In an `asm` block, `cpu` is the registers of the build's architecture. In asm code
and in the signature of an `asm fn`, a name that is not found otherwise
(`mod.use`) is looked up in that architecture's module. So asm code needs no
`use` for instructions and register types, and code written for another
architecture is refused at the first name that this one lacks. It is selected
with `#[cfg(target_arch = "..")]`, as other declarations and statements are.

r[asm.arch.has]
`Has(F)`, in each architecture's module, is the proposition that the CPU which
runs the program has the feature `F` and that the operating system supports it.
It is the same during the whole run. An instruction that not every CPU of its
architecture has lists `@Has(F)` in its `needs`. There are two ways to
prove it:

- the functions `has_f()` of the module test it at run time:
  `fn has_avx2() -> (r: bool) gives(@(r ==> Has(Avx2)))`;
- where `cfg(target_feature = "f")` holds, `_` proves `Has(F)`.

`Has(F)` implies `Has(G)` for each feature `G` that `F` includes.

```
fn sum(xs: &[u32]) -> (r: u32) {
    #[cfg(target_arch = "x86_64")]
    if has_avx2() { return sum_avx2(xs); }     // `sum_avx2` needs(@Has(Avx2))
    sum_plain(xs)
}
```

## Registers

r[asm.cpu]
`cpu.r` is the register `r`, for each register that the architecture's module
declares. It is one place, whatever it holds. The rules for borrowing the fields
of a struct apply to the registers (`values.exclusive.fields`,
`values.alias`). `cpu` itself is not a value: it is not borrowed, passed,
bound, assigned or named in logical code as a whole.

A register that asm code may not use has no field: the stack pointer, the program
counter, segment and control registers, and any register that the platform
reserves, such as `x18` on aarch64. A register has one name, whatever part of it
an instruction uses: `eax` and `al` are parts of `cpu.rax`, and `ymm0` is
`cpu.xmm0`. Each flag is a register that holds a `bool`.

r[asm.reg.type]
Each register has a type constructor of its own, and `Rax<T, N>` is the type of
`rax` holding a `T` in its lowest bytes with its `N` lowest bytes known: those
above the `T` are 0. `N` is a power of two, from the size of `T` to the size of
the register. Without it, it is the size of `T`. `Rax` alone says nothing about
what the register holds.

A *class* such as `Gpr` (any general register) or `Xmm` (any of `xmm0` to
`xmm15`) stands for one register of the class, chosen by each call. `Flags`
stands for all the flags together, and for `f: &mut Flags`, `f.carry` is one.

`T` is *register data* for the class: for a general register an integer of at
most its size, `bool`, `char` or `Ptr<U>`; for a vector register `f32`, `f64`, or
an array of integers or floats whose size is a power of two and at most the
register's; for a flag `bool`. A type parameter bounded by `Data<N>` is any
register data of `N` bytes.

These types stand in the signature of an `asm fn` and nowhere else: not as the
type of a local, a field, an argument, a result, or a parameter of another
function.

r[asm.reg.contents]
At each point of asm code a register is *unreadable* or holds a value of one type
`T` with its `N` lowest bytes known. The last write on the way to that point
decides which. The program does not declare it.

An `asm` block starts with every register unreadable. The body of an `asm fn`
starts with each register of its signature as the signature says, unreadable where
it says nothing. A move into a register sets what it holds (`asm.move`), and a call
does so for each register it takes by `&mut` (`asm.fn.gives`). Nothing else
changes it, and each such write is a new version of the place for proofs
(`logic.version`).

To read an unreadable register, in logical code too, is an error. It names the
register and what left it unreadable: no write, a call, or a path.

```
asm {
    cpu.rcx = x;                    // holds a u64
    mov(&mut cpu.rax, cpu.rdx);     // reject: nothing has written rdx
}
```

r[asm.reg.read]
A register that holds a `T` with `N` bytes known may be read as another type `U`
where `size_of<U>() <= N`. The value is the `U` whose bytes are the first
`size_of<U>()` of these: the bytes of the `T`, lowest first, then zeros. That these
bytes are a `U` is to be proved as for `transmute` (`transmute.value`), so it takes
nothing for integers, floats and arrays of them. Between unsigned integers a
wider read gives the same number and a narrower one the number modulo
2^(8 * `size_of<U>()`), and `_` knows both.

A `Ptr` counts here as its address, a `usize`. Nothing else is ever read as a `Ptr`.

The read happens where a parameter asks for a `U`. `cpu.r.read<U>()` writes it
out, in logical code and in the places where a register's value leaves asm code
(`asm.move`, `asm.block`). It emits nothing.

```
asm fn mov32<T: Data<4>>(d: &mut Gpr, s: Value<T>) gives(d: Gpr<T, 8>, @(final!(d) === s));
asm fn mov8_low(d: &mut Gpr, s: Value<u8>) gives(d: Gpr<u8>, @(final!(d) === s));

mov32(&mut cpu.rax, 7);
add(&mut cpu.rcx, cpu.rax);         // accept: reads a u64, which is 7
mov8_low(&mut cpu.rax, 7);
add(&mut cpu.rcx, cpu.rax);         // reject: only 1 byte of rax is known, `add` reads 8
```

r[asm.reg.join]
Where paths meet, a register holds what it holds on every path:

- a `T` with `N` bytes known where each path has a `T`, for the smallest `N`;
- where the types differ, the unsigned integer, or for a vector register the
  array of `u8`, of the smallest `N` of the paths, each path's value being read as
  that type;
- nothing, that is, it is unreadable, where some path leaves it unreadable.

At the top of a loop the paths are the one into the loop and each one back to the
top. After a loop they are its exits. What a register holds at a loop's top is the
first answer that agrees with every path back, starting from the path into the
loop. Its value there is known only from facts that hold on every path
(`logic.kept.loop`, `elab.loop.writes`).

## Moves

r[asm.move]
`cpu.r = e;` puts a value into a register. `e` is a local variable or
parameter of the surrounding function, or a field of one, of plain type; a
constant expression; `p.ptr()`, the address of a place `p` whose indices are constant
(`asm.mem.address`); or `s.len()` for a slice `s`. The value is register data of at most the size of a
general register, or for a vector register an `f32` or `f64`. The register then
holds it, with every byte above it 0.

`x = cpu.r;` and `x = cpu.r.read<T>();` store what a register holds in such a
variable or in stack data, under the rules for any assignment. The type of the
variable is the type held or read.

A move changes no other register and no flag. The compiler chooses the
instructions that make it: usually one, none where the value is there already, and
more for a large constant. A larger value, and one behind a reference or an
index that is not constant, goes in and out through a memory operand of an
instruction.

r[asm.stack]
`let mut s: T;` in asm code, where `T` is plain, has bytes and is not a borrow,
declares stack data: room in the frame of the function that contains the asm code.
It emits nothing. `let mut s: T = e;` also stores `e`, a constant or a
register, as a move does.

Stack data is read only where it has been written, as any local. The fields of a
struct, and the elements of an array at constant indices, count one by one: each is
unreadable until it is written. The whole, a range, and an element at any
other index may be used when every element has been written.

## Blocks

r[asm.block]
The value of an `asm` block is what follows its last statement: nothing, a
register or a name of one, `cpu.r.read<T>()`, stack data, or a tuple of these. A register gives the
value it holds, of the type it holds.

Asm code may use the surrounding function's locals and parameters under the
ordinary rules for borrowing and assignment: plain ones in moves and as operands,
and any place, plain or not, lent as the right to memory (`asm.mem.right`).

Control leaves a block only at its end. A `return` or `?` in it, and a
`break` or `continue` of a loop outside it, are errors.

When a block has ended its registers hold nothing for the program. To the code
around it, a block changes the registers and flags that it or the functions it
calls take by `&mut` or move into, the places it assigns or lends by `&mut`, and
nothing else.

r[asm.block.gives]
Facts found in a block end with it, as in any block. A block exports facts with a
head: `asm -> (r: u64, h: u64) gives(@(P)) { .. }`. It names the parts of the
block's value for its `gives`, which is proved at the block's end and bound by the
reader as a call's is (`fn.contract.explicit`).

Where a block is the value a function returns, the end of the block is the
function's return: what the function `gives` is proved there, from the facts of
the block.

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
| `&U`, `&mut U` for another type `U` | the right to memory, which has no form at run time |
| a logical type | a logical value |

where `R` is a register's type or a class. It may have type and const parameters. It
has no result, unless it is a condition (`asm.cond`). Its `needs` and `gives` hold
proofs, permissions, and registers, which are entries of type `&mut R<..>`,
`&R<..>` or `R<..>` for one register or for `Flags`. No register stands twice in a
signature.

The body is asm code. It sees the registers of its signature under the names
given there and no others: `cpu` is not in scope. It is checked once, against the
signature. A register that a class stands for is some register of the class,
different from every other register of the signature that is taken by `&` or
`&mut`.

A register taken by value in an `asm fn` with a body is held as by `&`, since the body
may read it at any point. An instruction reads its inputs before it writes
(`asm.operand.order`).

r[asm.fn.needs]
A register in the `needs` of an `asm fn` is not written at the call. The call takes
the register of that type: the field of `cpu` in a block, and in an `asm fn` the
register of its signature that has that type. There is one or none. If there is
none, the error says which register the signature lacks. The register must be
readable as the entry says, and free for the entry's mode, as if it were passed
in parentheses. So `mul(cpu.rcx)` reads `rax`, and writes `rax`, `rdx` and
the flags, and is refused while one of these is held by an alias.

r[asm.fn.gives]
An entry `d: R<T, N>` in `gives`, where `d` is a register that the signature takes by
`&mut`, says what that register holds after the call. It is not a result.
`d: R` says that the register is unreadable then. Where `gives` has no such entry,
the register holds what the `&mut` type says, and is unreadable if the type
says nothing. So a scratch register is `t: &mut Gpr`.

Its value then is `final!(d)`, about which the caller knows what the proofs in
`gives` say. For `f: Flags<bool>` every flag is readable, and
`f.carry: Carry<bool>` is about one.

At the end of a body, and at each `return`, every register must be readable as
the signature says, with at least as many bytes known.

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
A call of an `asm fn` stands for its body: the body's instructions are placed where
the call is, with the call's registers and operands in place of the parameters.
There is no call instruction, no frame and no copy. Its stack data is in the frame
of the function that contains the asm code. An `asm fn` that expands to itself,
directly or through others, is an error at its declaration.

A call that satisfies the signature never fails in the expansion.

## Operands

r[asm.operand]
`Value<T>` takes what an instruction can read as a `T`; `Place<T>` takes the same
but no constant; `&mut Place<T>` takes what it can also write, and `&mut Place`
what it only writes. They are

- a register, `cpu.r` or `&mut cpu.r`, readable as a `T` (`asm.reg.read`);
- a local variable of the surrounding function, or stack data, or a field
  or an element at a constant index of one: `y`, `s[0]`, `&mut s[0]`. The
  instruction uses it in memory;
- a memory operand, `a.mem(r)` (`asm.mem.right`);
- for `Value<T>`, a constant expression of type `T`.

An operand emits nothing by itself. In logical code its name is its value.

In asm code an integer literal without a suffix, whose type is left open by a
`Data<N>` parameter, is the unsigned integer of `N` bytes. In a move into a
register it is the one of a general register's size.

r[asm.operand.fits]
Where an instruction cannot encode every operand its types allow, its `needs`
says so by a proposition about the operands, such as `imm32(s)`, that a constant
`s` is a 32-bit number after sign extension, or `one_memory(d, s)`, that not
both are in memory. Such a proposition holds of an operand that is not
of the kind it speaks about, and is decided by computing where the operands are
written. An `asm fn` with a body that hands its own operand on has to ask for
the same.

```
asm fn add(d: &mut Place<u64>, s: Value<u64>)
    needs(f: &mut Flags, @one_memory(d, s), @imm32(s)) gives(..);

add(&mut cpu.rax, 0x1_0000_0000);   // reject: imm32 does not hold
```

r[asm.operand.order]
An instruction computes its addresses and reads its inputs before it writes. A
register or place that it reads by value may therefore be one that it writes:
`add(&mut cpu.rax, cpu.rax)` and `mov(&mut cpu.rdi, cpu.rdi.at(8).mem(&n))` are
accepted. A register taken by `&` may not.

In a call of an `asm fn` with a body, every register, address register and place of
an operand that is not taken by `&mut` is held by `&` for the call. So no operand
that the body reads later is changed by it before.

The registers and places taken by `&mut` in one call, implied ones included, are
different (`values.exclusive`).

## Memory

r[asm.mem.address]
`addr!(p)`, in asm code and in the signature of an `asm fn`, is the address of the
first byte of the place `p`, a `Nat`. `p` is a parameter or an alias that is a borrow,
a local variable, a constant or a static, or a part of one. It is a fact about the
place and not about its value: two places with equal values have addresses of
their own. It is the same for as long as the variable or the loan lasts.

`_` knows, for `p` of type `T`:

- `0 < addr!(p)`, `addr!(p) + size_of(p) <= 2^64` (or the target's width), and
  `addr!(p) % align_of<T>() === 0`;
- `addr!(s[i]) === addr!(s) + i * size_of<T>()` for an array or slice `s` of `T`,
  and the same for a range; and `addr!(q.f)` is `addr!(q)` plus the offset of
  `f` in a struct of fixed layout (`layout.repr`).

`p.ptr()` as the source of a move is a `Ptr` to that place, of the element type for a
slice or an array. An *address* is a register that holds a `Ptr` or a `usize`,
or the name of a constant or static, then at most one `.index(r, k)`, which adds
`r * k` for a register `r` and a scale `k` that the architecture has, and at most one
`.at(n)`, which adds a constant. It is computed modulo 2^64 (or the target's
width). On aarch64, `.post(n)` and `.pre(n)` also write the new address back to the
base register, which the operand then takes by `&mut`. An instruction that computes
an address takes one as a parameter of type `Address`; from a `Ptr` it gives a `Ptr`
to the same block.

r[asm.mem.right]
`a.mem(&p)` and `a.mem(&mut p)` are the memory at the address `a`, which is the
place `p`. The address alone gives no right to it: `&p` or `&mut p` is an ordinary
borrow, lasting for the call, and it is what allows the read or the write. It is
not evaluated at run time. An index or a range in `p` is a logical expression, whose
bounds are proved as in logical code, and `p` contains no call.

`mem` needs `@(a === addr!(p))`, which `_` finds or `#` gives. `p` has as many bytes as
the type the parameter asks for. If the types differ, the bytes are read
as that type, or written as that type into `p`, under the condition of
`transmute.value`. Every read of `p` needs `p` to have a value; a write with
`&mut Place` does not.

A permission to memory stands for the place it leads to: for a `Grant<T, l, f>`,
`a.mem(&g)` and `a.mem(&mut g)` are the cell at the location `l`, which `g.get` and
`g.get_mut` lend, under what these need (`heap.grant`). There `a` is to be the
address of `l`. An operand with neither a borrow nor a permission does not exist.

An instruction that faults on an address that is not aligned asks for a proof of it,
`@aligned(s, 16)`, which holds of an operand that is not in memory.

```
mov(&mut cpu.rax, cpu.rdi.index(cpu.rcx, 8).mem(&xs[i]));   // mov rax, [rdi+rcx*8]
mov(&mut cpu.rax, cpu.rdi.mem());                           // reject: no right to that memory
```

## Conditions and control flow

r[asm.cond]
A *condition* is an instruction declared with a result, `-> (b: bool)`: a
conditional jump, which reads flags or a register. It stands only as the whole
test of an `if` or a `while`, or there after one `!`. In each branch its contract is
known for `b` true or false, by a name with `if h: c()`, as for any test.

```
cmp(cpu.rdi, cpu.rsi);
if below() { mov(&mut cpu.rax, 1); }        // jae past the mov
```

r[asm.flow]
Control flow in asm code becomes these jumps, with the code in the order it is
written:

| Written | Becomes |
|---|---|
| `if c { A }` | a jump past `A` if not `c`; `A` |
| `if c { A } else { B }` | a jump to `B` if not `c`; `A`; a jump past `B`; `B` |
| `if c { break; }` | a jump to the loop's end if `c`; also for `continue` and labels |
| `loop { A }` | `A`; a jump to its top |
| `while c { A }` | a jump to the end if not `c`; `A`; a jump to the top |
| `loop { A if c { B } }`, where `B` never goes on to what follows it, and that is only logical code | `A`; a jump to the top if `c` is false; `B` |

A jump that is never reached, and one to the instruction that comes next, are left
out. The compiler puts no padding between the instructions.

r[asm.flow.unlikely]
`#[hint(unlikely)]` (RFC 0096) before an `if` without `else` in asm code places its
body behind the code of the outermost asm block: a jump there if `c`, and
at the body's end a jump back. It is the only hint allowed in asm code, and there it
is not a preference: it decides the placement.

## What is guaranteed

r[asm.exact]
From the first instruction of a block to its last, the machine code has the
instructions that the block and its expansions name, with their operands and in
their order, the jumps of `asm.flow`, and the moves of `asm.move` that stand
between them. The compiler adds no other, and replaces, merges, reorders and drops
none. The assembler may choose among the encodings of one instruction.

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
          @one_memory(d, s), @imm32(s))
    gives(z: Zero<bool>, g: Sign<bool>, o: Overflow<bool>, p: Parity<bool>,
          @(final!(d) + num(final!(c)) * 2^64 === d + s + num(c)));
```

Its signature names every register, flag and place in memory that the instruction
reads or writes, and says of each whether it is known afterwards: a flag that the
manual calls undefined is left unreadable. Its contract holds on every CPU that has
the features it needs, and rules out every fault. One function is one operation of
one width. Its name is the manual's mnemonic, with a suffix where one mnemonic is
several functions, and with `_` where the mnemonic is a Proverb word (`str_`).

No instruction is declared that changes the stack pointer or a mode of the CPU that
the program relies on, jumps other than as a condition, calls or returns, enters the
operating system, reads or writes thread or segment registers, needs a privilege, or
orders memory between threads. `#[instruction(..)]` outside `std::arch` is an error.

## Revised rules

- `syntax.lex.names`: `asm` joins the keywords. `syntax.item`: a function may begin with
  `asm`. `syntax.attr`: `#[instruction(..)]`, of `asm.instr`, joins the table.
- `types.ptr`: "There are no casts between pointers and integers" gains "in ordinary
  code. In asm code a register that holds a pointer may be read as its address
  (`asm.reg.read`), and nothing makes a pointer of an integer."
- `mem.no-local-ptr`: gains "`p.ptr()` in asm code (`asm.mem.address`) is a pointer
  without a permission."
- `fn.contract.entries`: a register entry of an `asm fn` need not be `Fungible`. That a
  call can find only one is why it cannot find a wrong one (`asm.fn.needs`).
- `const.eval`: an evaluation that reaches an `asm` block is an error, as one that
  reaches a foreign function is.
- `mod.std.trusted`: the instructions of `std::arch` and its `has_f()` functions join
  the trusted declarations of `std`.
